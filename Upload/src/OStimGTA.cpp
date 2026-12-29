// src/OStimGTA.cpp — OStimGTA.asi (v5.8.0.1) for Grand Theft Auto VI (1.0.2.1 / VODKA / ViceHook)
//
// Architecture:
//   - Fiber 1 (scriptMain): Config/Graph/Audio/Alignment loading, OStimThread simulation,
//     MetaPed undress/redress, FacialEngine, FreeCam, FurnitureScanner, and UiCommand dispatch.
//   - Fiber 2 (uiScriptMain): Pure 2D ViceHook overlay rendering via UiOverlay (ZERO native calls).
//   - Lazy Pose Hook (0x04DA5740): Installed only on first scene start or skeleton dump via
//     process-persistent chainable VirtualAlloc trampoline (reload-safe, coexists with Kerosene & BodyDetails).
//   - Persistent IAT Keyboard Filter: Blocks menu/FreeCam keys from reaching vodka.exe / SDL3.dll.
//
// 65% Keyboard Right-Hand Defaults (configurable in OStimGTA.ini):
//   ;  (Tap)         : Open Start Menu (idle) / Toggle Scene Menu (in-scene)
//   ;  (Hold >= 1s)  : Start 1P Solo scene immediately (when idle)
//   Right Alt + ;    : Dump live player crSkeleton JSON (OStimGTA_skeleton_dump.json)
//   End              : End active scene cleanly (in-scene)
//   '                : Toggle FreeCam FreeFly <-> Off (in-scene; Tab/O = Orbit, Z/X or [/] = FOV, Shift/Ctrl = Speed)
//   , / .            : Speed down / up (in-scene)
//   /                : Toggle Move & Position Editor (whole scene + per-actor 6-DOF, in-scene)
//   K                : Toggle Scene Search Browser (in-scene)
//   L                : Toggle AutoMode AI Director (in-scene)
//   P                : Pullout / Climax action (in-scene)
//   -                : Toggle HUD visibility (in-scene)

#define WIN32_LEAN_AND_MEAN
#define NOMINMAX
#include <windows.h>
#if !defined(OSTIM_PENGVIN)
#include <tlhelp32.h>
#endif

#include <algorithm>
#include <atomic>
#include <cctype>
#include <cwctype>
#include <cmath>
#include <cstdarg>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <ctime>
#include <memory>
#include <mutex>
#include <string>
#include <vector>

#include "main.h"
#include "nativecaller.h"
#include "natives.h"
#include "hook_stub.h"
#include "config.h"
#include "gamepad_input.h"
#include "i18n.h"
#include "oanim.h"
#include "skeleton_engine.h"
#include "cloth_pose_hook.h"
#include "smh_hooks.h"
#include "hair_bald_fix.h"
#include <unordered_map>
#include "json_mini.h"
#include "ostim_graph.h"
#include "ostim_alignment.h"
#include "ostim_sequence.h"
#include "ostim_furniture.h"
#include "ostim_thread.h"
#include "freecam.h"
#include "cinematic_cam.h"
#include "cam_perframe_hook.h"
#include "scene_lighting.h"
#include "photomode.h"
#include "saved_characters.h"
#include "vicepeds_compat.h"
#include "undress_metaped.h"
#include "physiology_engine.h"
#include "facial_engine.h"
#include "facial_expressions.h"
#include "audio_engine.h"
#include "ui_overlay.h"
#include "external_api.h"

namespace {

using namespace ostim;

// ============================================================================
//  Module State & Subsystems
// ============================================================================
static HMODULE              g_module = nullptr;
static std::atomic<bool>    g_stopping{false};
static std::atomic<bool>    g_sceneActive{false};
static std::atomic<bool>    g_freeCamActive{false};
static std::atomic<bool>    g_cineCamActive{false};
static std::atomic<bool>    g_photoFrozen{false};
static std::atomic<bool>    g_hudVisible{true};

// Atomic copies of configured keybindings for lock-free keyboardHandler / kb_filter access
struct AtomicKeyMap {
    std::atomic<DWORD> menuStart{VK_OEM_1};
    std::atomic<DWORD> endScene{VK_END};
    std::atomic<DWORD> freeCam{VK_OEM_7};
    std::atomic<DWORD> speedDown{VK_OEM_COMMA};
    std::atomic<DWORD> speedUp{VK_OEM_PERIOD};
    std::atomic<DWORD> alignMenu{VK_OEM_2};
    std::atomic<DWORD> searchMenu{'K'};
    std::atomic<DWORD> autoMode{'L'};
    std::atomic<DWORD> pullout{'P'};
    std::atomic<DWORD> toggleHud{VK_OEM_MINUS};
    std::atomic<DWORD> cinematicCam{'C'};
    std::atomic<DWORD> hideAllUi{'H'};
    std::atomic<DWORD> photoMode{'J'};
    std::atomic<DWORD> autoLight{'U'};

    void loadFrom(const OStimConfig& c) {
        menuStart.store(c.keyMenuStart, std::memory_order_relaxed);
        endScene.store(c.keyEndScene, std::memory_order_relaxed);
        freeCam.store(c.keyFreeCam, std::memory_order_relaxed);
        speedDown.store(c.keySpeedDown, std::memory_order_relaxed);
        speedUp.store(c.keySpeedUp, std::memory_order_relaxed);
        alignMenu.store(c.keyAlignMenu, std::memory_order_relaxed);
        searchMenu.store(c.keySearchMenu, std::memory_order_relaxed);
        autoMode.store(c.keyAutoMode, std::memory_order_relaxed);
        pullout.store(c.keyPullout, std::memory_order_relaxed);
        toggleHud.store(c.keyToggleHud, std::memory_order_relaxed);
        cinematicCam.store(c.keyCinematicCam, std::memory_order_relaxed);
        hideAllUi.store(c.keyHideAllUi, std::memory_order_relaxed);
        photoMode.store(c.keyPhotoMode, std::memory_order_relaxed);
        autoLight.store(c.keyAutoLight, std::memory_order_relaxed);
    }
};

static AtomicKeyMap         g_keys;

// Tap vs Hold (>= 1.0s) state for keyMenuStart (';')
static std::atomic<ULONGLONG> g_menuKeyDownTick{0};
static std::atomic<bool>      g_menuKeyHoldFired{false};

// Lightweight hotkey signals from keyboardHandler -> scriptMain
static std::atomic<bool>    g_sigToggleFreeCamOrbit{false};
static std::atomic<int>     g_sigFreeCamFovStep{0};
static std::atomic<int>     g_sigFreeCamRollStep{0};
static std::atomic<bool>    g_sigFreeCamRollReset{false};
static std::atomic<bool>    g_sigCineNextShot{false};
static std::atomic<int>     g_sigCineFovStep{0};
static std::atomic<bool>    g_sigOpenStartMenu{false};
static std::atomic<bool>    g_sigToggleAlignMenu{false};
static std::atomic<bool>    g_sigToggleSearchMenu{false};
static std::atomic<bool>    g_sigTogglePhotoStudio{false};
static std::atomic<bool>    g_needLangRefresh{false};
static bool                 g_hasLastGtaLang = false;
static uint32_t             g_lastGtaLangVal = 0u;

// Menu nav auto-repeat (own accelerated key-repeat, independent of the OS repeat delay/rate)
static std::atomic<DWORD>     g_navRepeatKey{0};
static std::atomic<DWORD>     g_navRepeatRawKey{0};
static std::atomic<ULONGLONG> g_navRepeatStartMs{0};
static std::atomic<ULONGLONG> g_navRepeatNextMs{0};

// Core engines (owned/mutated exclusively by scriptMain fiber except shutdown in DllMain)
static OStimConfig                  g_cfg;
static std::vector<vsu::UndressPreset> g_userUndressPresets;
static AppearancePresetStore        g_appearancePresets;
static SavedCharacterStore          g_savedChars;
static SceneCastPresetStore         g_castPresets;
static GraphTable                   g_graph;
static AlignmentDB                  g_alignDB;
static OAnimCache                   g_animCache;
static skel::SkeletonManager        g_skelMgr;
static OStimThread                  g_thread;
static FreeCam                      g_freeCam;
static SceneZoomCam                 g_sceneZoomCam;
static CinematicCam                 g_cineCam;
static SceneLighting                g_lighting;
static PhotoMode                    g_photoMode;
static FacialEngine                 g_facial;
static face_expr::Library           g_exprLib;
static face_expr::Director          g_exprDirector;
static_assert(face_driver::kMaxActors == skel::kMaxActors, "face and skeleton actor limits must match");
static AudioEngine                  g_audio;
static phys_rt::PhysiologyDriver    g_phys;
static ui::UiOverlay                g_ui;
static gamepad::GamepadController   g_gamepad;
static gamepad::GamepadCamAxes      g_gamepadCamAxes;
static std::atomic<bool>            g_gamepadEnabledAtomic{true};

static std::string                  g_gameDir;
static std::string                  g_dllDir;
static std::string                  g_alignPath;
static seq::Player                  g_seqPlayer;
static seq::Recorder                g_seqRecorder;
static std::vector<seq::Sequence>   g_sequences;
static seq::Sequence                g_seqDraft;
static ui::SequenceEntryView        g_seqDraftView;
static int                          g_seqPlayingIdx = -1;
static std::string                  g_seqDir;
static std::string                  g_seqRecLastScene;
static int                          g_seqRecLastClimaxTotal = 0;
static bool                         g_seqRecManualClimax    = false;
static std::shared_ptr<const std::vector<ui::SequenceEntryView>> g_seqViews;
static bool                         g_engineReady            = false;
static bool                         g_poseHookInstalled      = false;
static bool                         g_poseHookChained        = false;
static bool                         g_hairColHookOk          = false;
static bool                         g_exprHookOk             = false;
static bool                         g_exprHookChained        = false;
static bool                         g_manualUndressOverride  = false;
static bool                         g_scriptedSceneCamMode   = false;
static bool                         g_viewDirty              = true;

// Hidden player state when player is replaced or removed from an active scene
static bool                         g_playerHiddenForScene     = false;
static Vector3                      g_hiddenPlayerSavedPos{};
static float                        g_hiddenPlayerSavedHeading = 0.0f;

// World NPCs replaced or removed during an active scene (kept hidden/frozen at savedPos until scene ends)
static std::vector<Ped>             g_hiddenSceneNpcs;

// Cached immutable scene catalog & pack list (shared_ptr -> zero per-frame copies), furniture & nearby NPC probe
static std::shared_ptr<const std::vector<ui::SceneEntryView>> g_sceneCatalog;
static std::shared_ptr<const std::vector<ui::PackOptionView>> g_availablePacks;
static std::vector<FurnitureSpot>                             g_scannedFurniture;
static FurnitureSpot                   g_selectedFurniture{};
static bool                            g_hasSelectedFurniture = false;

static bool                            g_hasNearestNpc       = false;
static Ped                             g_nearestNpc{};
static float                           g_nearestNpcDist      = 0.0f;
static bool                            g_nearestNpcFemale    = true;
static int                             g_nearbyAdultNpcCount = 0;

// Status banner (shown in top-center UI overlay)
static std::string                     g_statusBanner;
static ULONGLONG                       g_statusBannerUntilMs = 0;

// ============================================================================
//  Logging & Path Utilities
// ============================================================================
static void logf(const char* fmt, ...) {
    char buf[1024];
    va_list ap;
    va_start(ap, fmt);
    std::vsnprintf(buf, sizeof(buf), fmt, ap);
    va_end(ap);
    const std::string line = std::string("[OStimGTA] ") + buf;
    logLine(line.c_str());
}

static std::string dirOfModule(HMODULE mod) {
    char path[MAX_PATH] = {};
    const DWORD n = GetModuleFileNameA(mod, path, MAX_PATH);
    if (n == 0 || n >= MAX_PATH) return {};
    std::string s(path, n);
    const size_t slash = s.find_last_of("\\/");
    if (slash != std::string::npos) s.resize(slash);
    return s;
}

// VISE hot-reload shadow-copies plugins/<name>.asi into plugins/.vise-hot/<hash>_<name>.asi.
// Strip a trailing ".vise-hot" segment so config, assets, and saves stay in plugins/.
static std::string normalizePluginDir(std::string dir) {
    while (dir.size() > 3 && (dir.back() == '\\' || dir.back() == '/')) dir.pop_back();
    const size_t slash = dir.find_last_of("\\/");
    if (slash != std::string::npos && slash + 1 < dir.size()) {
        std::string leaf = dir.substr(slash + 1);
        for (char& c : leaf) {
            if (c >= 'A' && c <= 'Z') c = static_cast<char>(c - 'A' + 'a');
        }
        if (leaf == ".vise-hot") {
            dir.resize(slash);
        }
    }
    return dir;
}

static const char* detectModLoaderHost() {
#ifdef OSTIM_PENGVIN
    return "PengVIn";
#else
    if (GetModuleHandleW(L"vise_core.dll") != nullptr) {
        return "VISE (ViceHook compat)";
    }
    HMODULE vh = GetModuleHandleW(L"ViceHook.dll");
    if (vh != nullptr && GetProcAddress(vh, "vise_compat_vicehook_init") != nullptr) {
        return "VISE (ViceHook compat)";
    }
    return "ViceHook";
#endif
}

static std::string pjoin(const std::string& a, const char* b) {
    std::string r = a;
#ifdef OSTIM_PENGVIN
    const char sep = '/';
    for (char& c : r) if (c == '\\') c = '/';
#else
    const char sep = '\\';
#endif
    if (!r.empty() && r.back() != '/' && r.back() != '\\') r.push_back(sep);
    for (const char* p = b; *p; ++p) {
        r.push_back((*p == '\\' || *p == '/') ? sep : *p);
    }
    return r;
}

static void ensureDirRecursive(const std::string& dir) {
    if (dir.empty()) return;
    size_t pos = 0;
    while ((pos = dir.find_first_of("\\/", pos + 1)) != std::string::npos) {
        const std::string sub = dir.substr(0, pos);
        if (sub.size() > 2) CreateDirectoryA(sub.c_str(), nullptr);
    }
    CreateDirectoryA(dir.c_str(), nullptr);
}

static void setBanner(const std::string& msg, ULONGLONG durationMs = 3500ULL, bool alsoNotify = false) {
    g_statusBanner        = msg;
    g_statusBannerUntilMs = GetTickCount64() + durationMs;
    g_viewDirty           = true;
    if (alsoNotify && !msg.empty()) {
        showNotification(msg.c_str());
    }
}

static std::string translateFurnitureTypeLoc(const std::string& fType) {
    const std::string f = strutil::canonicalFurniture(fType);
    if (f.empty()) return "";
    return i18n::translateFurnitureType(f.c_str());
}

static std::atomic<bool>      g_searchMenuOpen{false};
static std::atomic<bool>      g_settingsMenuOpen{false};
static std::atomic<bool>      g_appearanceMenuOpen{false};
static std::atomic<bool>      g_actorsMenuOpen{false};
static std::atomic<bool>      g_photoStudioMenuOpen{false};

// ============================================================================
//  Custom Key Predicate for Persistent IAT Filter
// ============================================================================
static bool kbFilterCustomPred(int vk) {
    const auto mode = hooks::kb_filter::getMode();
    if (hooks::kb_filter::hasMode(mode, hooks::kb_filter::FilterMode::FreeCamKeys)) {
        // Swallow Orbit toggle, FOV & Camera Roll keys while FreeCam is actively controlling camera
        if (vk == VK_TAB || vk == 'O' || vk == VK_OEM_4 || vk == VK_OEM_6 ||
            vk == 'N' || vk == 'M' || vk == '0') return true;
        if (static_cast<DWORD>(vk) == g_keys.freeCam.load(std::memory_order_relaxed)) return true;
    }
    if (g_cineCamActive.load(std::memory_order_relaxed) &&
        !hooks::kb_filter::hasMode(mode, hooks::kb_filter::FilterMode::MenuKeys)) {
        if (vk == VK_TAB || vk == 'O' || vk == VK_OEM_4 || vk == VK_OEM_6 ||
            static_cast<DWORD>(vk) == g_keys.cinematicCam.load(std::memory_order_relaxed)) {
            return true;
        }
    }
    if (hooks::kb_filter::hasMode(mode, hooks::kb_filter::FilterMode::SceneActive)) {
        // Prevent GTA weapon wheel / quick-draw / weapon hotkeys from pulling out a gun mid-scene
        // (even when SCENE_MENU is open and the user presses Tab for compact mode!)
        if (vk == VK_TAB || (vk >= '0' && vk <= '9')) {
            return true;
        }
        const DWORD k = static_cast<DWORD>(vk);
        if (k == g_keys.photoMode.load(std::memory_order_relaxed) ||
            k == g_keys.autoLight.load(std::memory_order_relaxed) ||
            k == g_keys.cinematicCam.load(std::memory_order_relaxed)) {
            return true;
        }
    }
    if (hooks::kb_filter::hasMode(mode, hooks::kb_filter::FilterMode::MenuKeys)) {
        const DWORD k = static_cast<DWORD>(vk);
        if (k == g_keys.menuStart.load(std::memory_order_relaxed) ||
            k == g_keys.alignMenu.load(std::memory_order_relaxed) ||
            k == g_keys.searchMenu.load(std::memory_order_relaxed) ||
            k == g_keys.freeCam.load(std::memory_order_relaxed) ||
            k == g_keys.cinematicCam.load(std::memory_order_relaxed) ||
            k == g_keys.autoMode.load(std::memory_order_relaxed) ||
            k == g_keys.pullout.load(std::memory_order_relaxed) ||
            k == g_keys.toggleHud.load(std::memory_order_relaxed) ||
            k == g_keys.hideAllUi.load(std::memory_order_relaxed) ||
            k == g_keys.photoMode.load(std::memory_order_relaxed) ||
            k == g_keys.autoLight.load(std::memory_order_relaxed)) {
            return true;
        }
        if (g_searchMenuOpen.load(std::memory_order_relaxed)) {
            if (vk == 'Q' || vk == 'E' || vk == 'F' || vk == VK_OEM_2 || vk == VK_TAB ||
                vk == VK_DELETE || vk == VK_PRIOR || vk == VK_NEXT ||
                vk == VK_HOME || vk == VK_END || vk == 'R' || vk == 'X') {
                return true;
            }
        }
        if (g_settingsMenuOpen.load(std::memory_order_relaxed)) {
            if (vk == 'Q' || vk == 'E') {
                return true;
            }
        }
        if (g_appearanceMenuOpen.load(std::memory_order_relaxed)) {
            if (vk == 'Q' || vk == 'E') {
                return true;
            }
        }
        if (g_actorsMenuOpen.load(std::memory_order_relaxed)) {
            if (vk == 'Q' || vk == 'E') {
                return true;
            }
        }
        if (g_photoStudioMenuOpen.load(std::memory_order_relaxed)) {
            if (vk == 'Q' || vk == 'E') {
                return true;
            }
        }
    }
    return false;
}

static std::atomic<int>       g_menuOpenEnvState{-1};
static std::atomic<ULONGLONG> g_menuClosedAtMs{0};

static void syncKbFilterMode() {
    const ui::UiPanel curPanel = g_ui.currentPanel();
    const bool menuOpen = g_ui.isMenuOpen();
    const bool textInput = menuOpen && g_ui.isTextInputActive();
    g_searchMenuOpen.store(curPanel == ui::UiPanel::SEARCH_MENU, std::memory_order_relaxed);
    g_settingsMenuOpen.store(curPanel == ui::UiPanel::SETTINGS_MENU, std::memory_order_relaxed);
    g_appearanceMenuOpen.store(curPanel == ui::UiPanel::APPEARANCE_MENU, std::memory_order_relaxed);
    g_actorsMenuOpen.store(curPanel == ui::UiPanel::ACTORS_MENU, std::memory_order_relaxed);
    g_photoStudioMenuOpen.store(curPanel == ui::UiPanel::PHOTO_STUDIO_MENU, std::memory_order_relaxed);
    hooks::kb_filter::FilterMode mode = hooks::kb_filter::FilterMode::None;
    const bool blindNav = g_ui.isBlindSceneNavActive();
    if (menuOpen || blindNav) {
        mode = mode | hooks::kb_filter::FilterMode::MenuKeys;
    }
    if (textInput) {
        mode = mode | hooks::kb_filter::FilterMode::AllKeys;
    }
    if (g_freeCam.isActive()) {
        mode = mode | hooks::kb_filter::FilterMode::FreeCamKeys;
    }
    const bool sceneNow = g_sceneActive.load(std::memory_order_relaxed);
    hair_fix::setSceneActive(sceneNow);
    if (sceneNow || g_cineCam.isActive()) {
        mode = mode | hooks::kb_filter::FilterMode::SceneActive;
    }
    hooks::kb_filter::setMode(mode);

    // Capture mouse wheel for scene zoom (both Normal-Mode SceneZoomCam and FreeCam)
    // whenever a scene or FreeCam is active (including while an OStim menu is open)
    // and the game window is foreground.
    bool wantWheel = false;
    if (g_sceneActive.load(std::memory_order_relaxed) || g_freeCam.isActive()) {
        HWND fg = GetForegroundWindow();
        DWORD fgPid = 0;
        if (fg != nullptr && GetWindowThreadProcessId(fg, &fgPid) != 0 && fgPid == GetCurrentProcessId()) {
            wantWheel = true;
        }
    }
    hooks::kb_filter::setWheelCapture(wantWheel);

    // Publish __OSTIMGTA_MENU_OPEN for sibling ViceHook mods (e.g. BodyDetails) with a 150ms
    // close grace window so the Enter/Esc keystroke closing OStim's menu never bleeds through.
    const ULONGLONG nowMs = GetTickCount64();
    bool envOpen = menuOpen;
    if (menuOpen) {
        g_menuClosedAtMs.store(0ULL, std::memory_order_relaxed);
    } else if (g_menuOpenEnvState.load(std::memory_order_relaxed) == 1) {
        ULONGLONG closedAt = g_menuClosedAtMs.load(std::memory_order_relaxed);
        if (closedAt == 0ULL) {
            g_menuClosedAtMs.store(nowMs, std::memory_order_relaxed);
            closedAt = nowMs;
        }
        if ((nowMs - closedAt) < 150ULL) {
            envOpen = true;
        }
    }
    const int wantEnv = envOpen ? 1 : 0;
    if (g_menuOpenEnvState.exchange(wantEnv, std::memory_order_relaxed) != wantEnv) {
        SetEnvironmentVariableA("__OSTIMGTA_MENU_OPEN", wantEnv ? "1" : "0");
    }
}

// ============================================================================
//  Scene Catalog Builder (for SEARCH_MENU)
// ============================================================================
static uint32_t classifySceneCategories(const SceneNode& n) {
    uint32_t mask = 0u;
    auto setCat = [&](ui::SceneCategory c) {
        mask |= (1u << static_cast<uint8_t>(c));
    };

    if (n.actorCount() == 1) setCat(ui::SceneCategory::SOLO);
    if (!n.furnitureType.empty()) setCat(ui::SceneCategory::FURNITURE);
    if (n.isIdle() || n.isIntro()) setCat(ui::SceneCategory::IDLE);

    auto hasToken = [&](std::initializer_list<const char*> toks) -> bool {
        for (const char* tk : toks) {
            if (n.id.find(tk) != std::string::npos) return true;
            for (const auto& t : n.tags) {
                if (t.find(tk) != std::string::npos) return true;
            }
            for (const auto& ac : n.actions) {
                if (ac.type.find(tk) != std::string::npos) return true;
                if (const ActionDef* ad = g_graph.findAction(ac.type)) {
                    if (ad->id.find(tk) != std::string::npos) return true;
                    for (const auto& at : ad->tags) {
                        if (at.find(tk) != std::string::npos) return true;
                    }
                }
            }
        }
        return false;
    };

    const bool isOral = hasToken({
        "oral", "blowjob", "fellatio", "cunnilingus", "anilingus",
        "licking", "sucking", "facesit", "deepthroat", "69"
    });
    const bool isSex = hasToken({
        "vaginalsex", "analsex", "intercourse", "penetration", "tribbing",
        "grinding", "cowgirl", "doggy", "missionary", "riding", "reversecowgirl", "prone"
    });
    const bool isForeplay = hasToken({
        "foreplay", "kiss", "fondl", "handjob", "fingering", "rubbing",
        "cuddle", "hug", "massage", "boobjob", "footjob", "thighjob",
        "spank", "masturbat", "undress", "teas", "holding"
    });

    if (isOral) setCat(ui::SceneCategory::ORAL);
    if (isSex)  setCat(ui::SceneCategory::SEX);
    if (isForeplay || (!n.isIdle() && !isOral && !isSex && !n.actions.empty())) {
        setCat(ui::SceneCategory::FOREPLAY);
    }

    return mask;
}

static std::string pickSceneIcon(const SceneNode& n) {
    for (const auto& nav : n.navigations) {
        if (!nav.icon.empty()) return nav.icon;
    }
    if (n.actorCount() == 1) {
        if (!n.actors.empty() && n.actors[0].intendedSex == "male") return "OStim/symbols/gender_m";
        return "OStim/symbols/gender_f";
    }
    if (n.actorCount() == 3 && n.actors.size() >= 3) {
        int males = 0;
        int females = 0;
        for (int i = 0; i < 3; ++i) {
            if (n.actors[static_cast<size_t>(i)].intendedSex == "male") ++males;
            else if (n.actors[static_cast<size_t>(i)].intendedSex == "female") ++females;
        }
        if (females == 3) return "OStim/symbols/gender_fff";
        if (males == 3)   return "OStim/symbols/gender_mmm";
        if (males == 2)   return "OStim/symbols/gender_mmf";
        return "OStim/symbols/gender_mff";
    }
    if (n.actors.size() >= 2) {
        const bool f0 = (n.actors[0].intendedSex == "female");
        const bool f1 = (n.actors[1].intendedSex == "female");
        if (f0 && f1) return "OStim/symbols/gender_ff";
        if (!f0 && !f1 && n.actors[0].intendedSex == "male" && n.actors[1].intendedSex == "male") {
            return "OStim/symbols/gender_mm";
        }
        return "OStim/symbols/gender_mf";
    }
    return "OStim/symbols/gender_mf";
}

static void buildSceneCatalog() {
    auto catalog = std::make_shared<std::vector<ui::SceneEntryView>>();
    const auto allPlayable = g_graph.searchNodes(0, "", "");
    catalog->reserve(allPlayable.size());

    std::map<std::string, int> packCounts;
    for (const SceneNode* n : allPlayable) {
        if (!n || n->isTransition || !n->hasAnimation || n->actorCount() <= 0) continue;
        ui::SceneEntryView ev{};
        ev.sceneId       = n->id;
        ev.name          = n->displayName.empty() ? n->id : n->displayName;
        ev.modpack       = n->modpack.empty() ? std::string("OStim") : n->modpack;
        ev.iconPath      = pickSceneIcon(*n);
        ev.actorCount    = n->actorCount();
        ev.furnitureType = n->furnitureType;
        ev.categoryMask  = classifySceneCategories(*n);
        ev.searchKey     = scene_search::buildKey(ev.name, n->fileStem.empty() ? n->id : n->fileStem, ev.modpack);
        if (n->seqPos > 0 && n->seqLen >= 2) {
            ev.seqPos = n->seqPos;
            ev.seqLen = n->seqLen;
            ev.stage  = (n->seqPos == 1) ? ui::SceneStage::FIRST
                      : (n->seqPos >= n->seqLen) ? ui::SceneStage::LAST : ui::SceneStage::MIDDLE;
        }
        ++packCounts[ev.modpack];
        catalog->push_back(std::move(ev));
    }

    // Build dynamic sorted pack list: "" (All), then "OStim" (if present), then alphabetical pack names
    auto packs = std::make_shared<std::vector<ui::PackOptionView>>();
    packs->reserve(packCounts.size() + 1);
    packs->push_back(ui::PackOptionView{"", "", static_cast<int>(catalog->size())});

    auto itOStim = packCounts.find("OStim");
    if (itOStim != packCounts.end()) {
        packs->push_back(ui::PackOptionView{itOStim->first, itOStim->first, itOStim->second});
    }

    std::vector<std::string> otherPacks;
    otherPacks.reserve(packCounts.size());
    for (const auto& kv : packCounts) {
        if (kv.first == "OStim") continue;
        otherPacks.push_back(kv.first);
    }
    std::sort(otherPacks.begin(), otherPacks.end(), [](const std::string& a, const std::string& b) {
        const std::string la = strutil::toLower(a);
        const std::string lb = strutil::toLower(b);
        if (la != lb) return la < lb;
        return a < b;
    });
    for (const std::string& pk : otherPacks) {
        packs->push_back(ui::PackOptionView{pk, pk, packCounts[pk]});
    }

    std::unordered_map<std::string, int> packIdxMap;
    packIdxMap.reserve(packs->size() * 2 + 4);
    for (size_t i = 1; i < packs->size(); ++i) {
        packIdxMap[(*packs)[i].name] = static_cast<int>(i);
    }
    for (ui::SceneEntryView& ev : *catalog) {
        auto it = packIdxMap.find(ev.modpack);
        ev.packIndex = (it != packIdxMap.end()) ? it->second : 0;
    }

    // Ordered "Next" sequences (GraphTable::linkSequences): scenes of one sequence share a name; keep them together
    // and in order (X-1, X-2, ...). seqHeadIdx temporarily holds the pre-sort index of the first scene as group key.
    std::unordered_map<std::string, int> idxOf;
    idxOf.reserve(catalog->size() * 2 + 4);
    for (size_t i = 0; i < catalog->size(); ++i) idxOf[(*catalog)[i].sceneId] = static_cast<int>(i);
    for (ui::SceneEntryView& ev : *catalog) {
        const SceneNode* n = (ev.seqPos > 0) ? g_graph.findNode(ev.sceneId) : nullptr;
        auto it = n ? idxOf.find(n->seqHead) : idxOf.end();
        ev.seqHeadIdx = (it != idxOf.end()) ? it->second : -1;
    }
    std::sort(catalog->begin(), catalog->end(),
              [](const ui::SceneEntryView& a, const ui::SceneEntryView& b) {
                  if (a.actorCount != b.actorCount) return a.actorCount < b.actorCount;
                  if (a.name != b.name) return a.name < b.name;
                  if (a.seqHeadIdx != b.seqHeadIdx) return a.seqHeadIdx < b.seqHeadIdx;
                  if (a.seqPos != b.seqPos) return a.seqPos < b.seqPos;
                  return a.sceneId < b.sceneId;
              });
    idxOf.clear();
    for (size_t i = 0; i < catalog->size(); ++i) idxOf[(*catalog)[i].sceneId] = static_cast<int>(i);
    int stageCounts[4] = {};
    std::map<std::string, std::pair<int, int>> orderedPerPack;  // pack -> (ordered, total)
    for (ui::SceneEntryView& ev : *catalog) {
        ev.seqHeadIdx = -1;
        ev.seqNextIdx = -1;
        const SceneNode* n = (ev.seqPos > 0) ? g_graph.findNode(ev.sceneId) : nullptr;
        if (n != nullptr) {
            auto h = idxOf.find(n->seqHead);
            auto x = n->seqNext.empty() ? idxOf.end() : idxOf.find(n->seqNext);
            ev.seqHeadIdx = (h != idxOf.end()) ? h->second : -1;
            ev.seqNextIdx = (x != idxOf.end()) ? x->second : -1;
        }
        if (ev.seqHeadIdx < 0) {  // sequence head missing from the catalog: treat the scene as unordered
            ev.stage  = ui::SceneStage::ALL;
            ev.seqPos = 0;
            ev.seqLen = 0;
        }
        ++stageCounts[static_cast<int>(ev.stage) & 3];
        auto& pp = orderedPerPack[ev.modpack];
        ++pp.second;
        if (ev.stage != ui::SceneStage::ALL) ++pp.first;
    }
    std::string perPack;
    for (const auto& kv : orderedPerPack) {
        if (!perPack.empty()) perPack += ", ";
        perPack += kv.first + "=" + std::to_string(kv.second.first) + "/" + std::to_string(kv.second.second);
    }
    logf("Scene order: %zu Next-sequences, first=%d middle=%d last=%d, unordered=%d; ordered per pack: %s",
         g_graph.loadStats().sequences, stageCounts[1], stageCounts[2], stageCounts[3], stageCounts[0],
         perPack.c_str());

    g_sceneCatalog   = std::move(catalog);
    g_availablePacks = std::move(packs);
}

// ============================================================================
//  Nearby Adult NPC Scanner & Smart Start Node Selection
// ============================================================================
struct NearbyNpcCandidate {
    Ped   ped{};
    float distSq   = 0.0f;
    float dist     = 0.0f;
    bool  isFemale = true;
};

static std::vector<NearbyNpcCandidate> gatherNearbyAdultNpcs(float maxRadius = 12.0f) {
    std::vector<NearbyNpcCandidate> out;
    const Ped player = nat::playerPedId();
    if (!safety::isAdultLivingHumanPed(player)) return out;

    const Vector3 pPos = nat::getEntityCoords(player);
    const float maxDistSq = maxRadius * maxRadius;

    nat::forEachNearbyPed(player, [&](Entity e) {
        if (e == player) return;
        if (!nat::isEntityVisible(e)) return;  // Skip hidden/invisible peds (e.g. VicePeds's tucked-away original protagonist)
        if (!safety::isAdultLivingHumanPed(e)) return;
        const Vector3 cPos = nat::getEntityCoords(e);
        const float dx = cPos.x - pPos.x;
        const float dy = cPos.y - pPos.y;
        const float dz = cPos.z - pPos.z;
        const float d2 = dx * dx + dy * dy + dz * dz;
        if (d2 <= maxDistSq) {
            NearbyNpcCandidate c{};
            c.ped      = e;
            c.distSq   = d2;
            c.dist     = std::sqrt(d2);
            c.isFemale = vicepeds::isPedFemaleSmart(e);
            out.push_back(c);
        }
    });

    std::sort(out.begin(), out.end(), [](const NearbyNpcCandidate& a, const NearbyNpcCandidate& b) {
        return a.distSq < b.distSq;
    });
    return out;
}

static void refreshNearestAdultNpc(float maxRadius = 12.0f) {
    g_hasNearestNpc       = false;
    g_nearestNpc          = Ped{};
    g_nearestNpcDist      = 0.0f;
    g_nearestNpcFemale    = true;
    g_nearbyAdultNpcCount = 0;

    const auto cands = gatherNearbyAdultNpcs(maxRadius);
    g_nearbyAdultNpcCount = static_cast<int>(cands.size());
    if (!cands.empty()) {
        g_hasNearestNpc    = true;
        g_nearestNpc       = cands[0].ped;
        g_nearestNpcDist   = cands[0].dist;
        g_nearestNpcFemale = cands[0].isFemale;
    }
}

static void rescanFurniture(bool notify) {
    const Ped player = nat::playerPedId();
    if (!nat::doesEntityExist(player)) return;
    g_scannedFurniture = FurnitureScanner::scanNearby(player, g_cfg.furnitureSearchRadius);
    g_viewDirty = true;
    if (notify) {
        const size_t furnCount = (g_scannedFurniture.size() > 1) ? (g_scannedFurniture.size() - 1) : 0;
        char buf[96];
        std::snprintf(buf, sizeof(buf), i18n::tr(i18n::Str::MsgFurnFoundFmt), furnCount);
        setBanner(buf, 2500ULL, false);
    }
}

static const SceneNode* pickBestStartNodeBySexes(const std::vector<bool>& isFemales, const std::string& furnType) {
    const int nActors = static_cast<int>(isFemales.size());
    if (nActors <= 0) return nullptr;

    std::vector<std::string> actorSexes;
    actorSexes.reserve(isFemales.size());
    for (bool f : isFemales) {
        actorSexes.push_back(f ? "female" : "male");
    }

    auto pickFromList = [&](const std::vector<const SceneNode*>& list) -> const SceneNode* {
        if (list.empty()) return nullptr;
        int bestScore = -100000;
        std::vector<const SceneNode*> bestPool;

        for (const SceneNode* n : list) {
            if (!n || n->isTransition || !n->hasAnimation) continue;
            if (n->actorCount() != nActors) continue;

            int score = 0;
            bool sexExact = true;
            for (int i = 0; i < nActors; ++i) {
                const std::string& want = n->actors[static_cast<size_t>(i)].intendedSex;
                if (!want.empty() && want != actorSexes[static_cast<size_t>(i)]) {
                    sexExact = false;
                }
            }
            if (sexExact)             score += 100;
            if (n->isIntro())         score += 40;
            if (n->isIdle())          score += 25;
            if (!n->noRandomSelection) score += 15;

            if (score > bestScore) {
                bestScore = score;
                bestPool.clear();
                bestPool.push_back(n);
            } else if (score == bestScore) {
                bestPool.push_back(n);
            }
        }
        if (bestPool.empty()) return nullptr;
        return bestPool[rng::nextIndex(bestPool.size())];
    };

    const SceneNode* chosen = pickFromList(g_graph.getNodesFor(nActors, furnType));
    if (!chosen && !furnType.empty()) {
        chosen = pickFromList(g_graph.getNodesFor(nActors, ""));
    }
    if (!chosen) {
        chosen = g_graph.getRandomStartNode(nActors, furnType);
    }
    return chosen;
}

static const SceneNode* pickBestStartNode(const std::vector<Ped>& peds, const std::string& furnType) {
    std::vector<bool> isFemales;
    isFemales.reserve(peds.size());
    for (const Ped& p : peds) {
        isFemales.push_back(vicepeds::isPedFemaleSmart(p));
    }
    return pickBestStartNodeBySexes(isFemales, furnType);
}

// ============================================================================
//  Lazy Pose Hook Installation & Skeleton Dump
// ============================================================================
static bool ensurePoseHookReady() {
    if (!g_engineReady) return false;
    if (g_poseHookInstalled) return true;
    bool chained     = false;
    bool hairColOk   = false;
    bool exprOk      = false;
    bool exprChained = false;
    if (!skel::ensurePoseHookInstalled(&chained, &hairColOk, &face_driver::onExprProcessAll, &exprOk, &exprChained)) {
        logf("ERROR: ensurePoseHookInstalled() failed!");
        return false;
    }
    g_poseHookInstalled = true;
    g_poseHookChained   = chained;
    g_hairColHookOk     = hairColOk;
    g_exprHookOk        = exprOk;
    g_exprHookChained   = exprChained;
    face_driver::setEnabled(g_cfg.enableFacial && g_cfg.useNativeMood && g_exprHookOk);
    logf("SkeletonPose hook installed lazily (chained=%d hairCol=%d expr=%d exprChained=%d)",
         chained ? 1 : 0, hairColOk ? 1 : 0, exprOk ? 1 : 0, exprChained ? 1 : 0);
    if (g_cfg.hairClothFix > 0) {
        logf("HairCloth: hairClothFix=%d, active mode=%d (0 = hook refused)", g_cfg.hairClothFix,
             cloth::installForEngine(g_cfg.hairClothFix));
    }
    // Strand-hair head-tilt baldness fixer (ShieldStrong physics mode — keeps GPU smh_sim active).
    const bool hairBaldFixOk = hair_fix::install(skel::g_base);
    logf("HairPovCull: installed=%d", hairBaldFixOk ? 1 : 0);
    return true;
}

static void dumpPlayerSkeleton() {
    if (!g_engineReady) {
        setBanner(i18n::tr(i18n::Str::MsgEngineNotReadyDump), 4000ULL, true);
        return;
    }
    const Ped player = nat::playerPedId();
    if (!nat::doesEntityExist(player)) {
        setBanner(i18n::tr(i18n::Str::MsgPlayerNotFoundDump), 3500ULL, true);
        return;
    }

    const std::string outDir = !g_dllDir.empty() ? g_dllDir
                             : (!g_gameDir.empty() ? pjoin(g_gameDir, "mods") : std::string("."));
    ensureDirRecursive(outDir);
    const std::string outPath = pjoin(outDir, "OStimGTA_skeleton_dump.json");

    int boneCount = 0;
    const bool ok = skel::dumpSkeletonToJson(player, outPath, &boneCount);
    if (ok) {
        char msg[192];
        std::snprintf(msg, sizeof(msg), i18n::tr(i18n::Str::MsgSkeletonSavedFmt), boneCount);
        logf("Skeleton dump OK: %d bones -> %s", boneCount, outPath.c_str());
        setBanner(msg, 5000ULL, true);
    } else {
        logf("Skeleton dump FAILED -> %s", outPath.c_str());
        setBanner(i18n::tr(i18n::Str::MsgSkeletonSaveErr), 4000ULL, true);
    }
}

// Ctrl+Shift+F8: records the game's own local transforms of pelvis/thigh/arm helper bones on the player, outside
// scenes, 10 times a second for up to 180 s, to OStimGTA_pose_rec.csv. Used to learn how RAGE expressions drive the
// RB_/BM_/MH_ helpers that lockSoftTissueBones pins to bind during scenes.
// Bone probe: Ctrl+Shift+F9 steps through bone groups; the current group is lifted 6 cm in scenes.
static void tickBoneProbe() {
    struct Group { const char* label; const char* pat[6]; };
    static const Group kGroups[] = {
        {"OFF", {}},
        {"BM_pelvis* (front/rear/L/R)", {"bm_pelvis", "bm_l_pelvis", "bm_r_pelvis"}},
        {"MH_*Hip*", {"mh_l_hip", "mh_r_hip"}},
        {"GM_L01_C_Pelvis*", {"gm_l01_c_pelvis"}},
        {"GM_U01_C_Pelvis*", {"gm_u01_c_pelvis"}},
        {"GM_L01 thighs", {"gm_l01_l_thigh", "gm_l01_r_thigh"}},
        {"RB_*Thigh*/RB_*Hip", {"rb_l_thigh", "rb_r_thigh", "rb_l_hip", "rb_r_hip"}},
        {"BM/MH butt", {"bm_l_butt", "bm_r_butt", "mh_l_butt", "mh_r_butt"}},
        {"SKEL_Pelvis only", {"=skel_pelvis"}},
        {"SEC_* (all)", {"sec_"}},
        {"GM_* (all others)", {"gm_"}},
        {"head helpers (PH/FACIAL/MH head)", {"ph_head", "mh_head", "facial_", "fb_"}},
    };
    constexpr int kN = static_cast<int>(sizeof(kGroups) / sizeof(kGroups[0]));
    static int  cur = 0;
    static bool wasDown = false;
    const bool down = (GetAsyncKeyState(VK_CONTROL) & 0x8000) && (GetAsyncKeyState(VK_SHIFT) & 0x8000) &&
                      (GetAsyncKeyState(VK_F9) & 0x8000);
    const bool pressed = down && !wasDown;
    wasDown = down;
    if (!pressed) return;
    cur = (cur + 1) % kN;
    skel::g_boneProbe.skelObj.store(0, std::memory_order_release);
    if (cur == 0) { showNotification("Щуп костей: выкл"); logf("BoneProbe: off"); return; }
    skel::SkelView sv{};
    std::vector<skel::BoneInfo> all;
    if (!skel::openSkeleton(nat::playerPedId(), sv) || !skel::readFullBindPose(sv, all)) {
        showNotification("Щуп: скелет игрока не найден");
        return;
    }
    int c = 0, slotless = 0;
    std::string names, missing;
    for (const skel::BoneInfo& bi : all) {
        std::string lo = bi.name;
        for (char& ch : lo) ch = static_cast<char>(std::tolower(static_cast<unsigned char>(ch)));
        bool hit = false;
        for (const char* p : kGroups[cur].pat) {
            if (!p) break;
            if (p[0] == '=') hit = hit || lo == (p + 1);
            else hit = hit || lo.rfind(p, 0) == 0;
        }
        if (!hit) continue;
        if (bi.slotIndex < 0 || bi.slotIndex >= sv.n) { ++slotless; missing += " " + bi.name; continue; }
        if (c >= 96) break;
        skel::g_boneProbe.slot[c++] = static_cast<int16_t>(bi.slotIndex);
        names += " " + bi.name;
    }
    skel::g_boneProbe.count.store(c, std::memory_order_release);
    skel::g_boneProbe.skelObj.store(sv.obj, std::memory_order_release);
    char msg[256];
    std::snprintf(msg, sizeof(msg), "Щуп %d/%d: %s (%d костей, %d без слота)", cur, kN - 1, kGroups[cur].label, c, slotless);
    showNotification(msg);
    logf("BoneProbe %d: %s | moved:%s | no slot:%s", cur, kGroups[cur].label, names.c_str(), missing.c_str());
}

// Anatomy equipped on one actor is still streaming for a while; equipping another actor in that window (adding or
// swapping a scene member) can leave the first one's nipples/areolas never loaded. Re-apply those recent actors.
static std::unordered_map<uint64_t, ULONGLONG> g_anatomyAtMs;
static void noteAnatomy(Ped ped) { g_anatomyAtMs[ped.a] = GetTickCount64(); }
static void refreshRecentAnatomy(Ped newPed) {
    if (!g_cfg.applyAnatomy) return;
    const ULONGLONG now = GetTickCount64();
    const auto actors = g_thread.actors();  // copy: re-applying waits
    for (const auto& a : actors) {
        if (a.ped == newPed || !a.undressed || !nat::doesEntityExist(a.ped)) continue;
        const auto it = g_anatomyAtMs.find(a.ped.a);
        if (it == g_anatomyAtMs.end() || now - it->second > 20000ULL) continue;
        logf("Anatomy: re-applying ped %016llX (equipped %llu ms before a scene member change)",
             static_cast<unsigned long long>(a.ped.a), static_cast<unsigned long long>(now - it->second));
        applyPedAppearanceLive(a.ped, a.isFemale, a.isPlayer, a.femaleApp, a.maleApp);
        noteAnatomy(a.ped);
    }
}

static void tickPoseRecorder(ULONGLONG nowMs) {
    // Every SKEL_/RB_/BM_/MH_/GM_/SEC_ bone of the player (facial FB_/FACIAL_ and props left out).
    static bool      wasDown = false, on = false;
    static ULONGLONG startMs = 0, nextMs = 0;
    static FILE*     f       = nullptr;
    static std::vector<int> slots;
    static int       rows    = 0;
    static FILE*     fc      = nullptr;  // collider recording
    static uint32_t  lastColFrame = 0;
    static std::vector<std::string> colBoneNames;

    const bool down = (GetAsyncKeyState(VK_CONTROL) & 0x8000) && (GetAsyncKeyState(VK_SHIFT) & 0x8000) &&
                      (GetAsyncKeyState(VK_F8) & 0x8000);
    // With poseRecord=true in the ini the recording also starts by itself, once, 10 s after a female player is readable.
    static bool      autoDone  = false;
    static ULONGLONG autoReady = 0;
    bool autoStart = false;
    if (g_cfg.poseRecord && !autoDone && !on && !g_thread.isActive()) {
        skel::SkelView probe{};
        const Ped pp = nat::playerPedId();
        if (g_engineReady && nat::doesEntityExist(pp) && !nat::isPedMale(pp) && skel::openSkeleton(pp, probe)) {
            if (autoReady == 0) autoReady = nowMs;
            if (nowMs - autoReady >= 10000ULL) { autoStart = true; autoDone = true; }
        } else {
            autoReady = 0;
        }
    }
    const bool pressed = (down && !wasDown) || autoStart;
    wasDown = down;
    if (down && !on) logf("PoseRec: key seen");

    auto stop = [&](const char* why) {
        hair::g_colRec.cped.store(0, std::memory_order_release);
        if (fc) std::fclose(fc);
        fc = nullptr;
        if (f) std::fclose(f);
        f  = nullptr;
        on = false;
        logf("PoseRec: stopped (%s), rows=%d", why, rows);
        showNotification(("Запись поз остановлена: " + std::to_string(rows) + " строк").c_str());
    };

    if (pressed && on) { stop("key"); return; }
    if (pressed && !on) {
        if (!g_engineReady || g_thread.isActive() || g_dllDir.empty()) {
            showNotification("Запись поз: только вне сцены");
            return;
        }
        const Ped player = nat::playerPedId();
        skel::SkelView sv{};
        if (!nat::doesEntityExist(player) || !skel::openSkeleton(player, sv)) {
            showNotification("Запись поз: скелет игрока не найден");
            return;
        }
        const std::string path = pjoin(g_dllDir, "OStimGTA_pose_rec.csv");
        if (fopen_s(&f, path.c_str(), "w") != 0) f = nullptr;
        if (!f) { showNotification("Запись поз: не удалось открыть файл"); return; }
        std::fprintf(f, "ms");
        std::vector<skel::BoneInfo> all;
        slots.clear();
        if (skel::readFullBindPose(sv, all)) {
            for (const skel::BoneInfo& bi : all) {
                std::string lo = bi.name;
                for (char& c : lo) c = static_cast<char>(std::tolower(static_cast<unsigned char>(c)));
                const bool want = lo.rfind("skel_", 0) == 0 || lo.rfind("rb_", 0) == 0 || lo.rfind("bm_", 0) == 0 ||
                                  lo.rfind("mh_", 0) == 0 || lo.rfind("gm_", 0) == 0 || lo.rfind("sec_", 0) == 0;
                if (!want || bi.slotIndex < 0 || bi.slotIndex >= sv.n) continue;
                slots.push_back(bi.slotIndex);
                const char* nm = lo.c_str();
                std::fprintf(f, ",%s.qx,%s.qy,%s.qz,%s.qw,%s.tx,%s.ty,%s.tz", nm, nm, nm, nm, nm, nm, nm);
            }
        }
        const int found = static_cast<int>(slots.size());

        // Hair colliders + skeleton object-space bones, both read inside the hair hook (same instant).
        {
            hair::ColRec& cr = hair::g_colRec;
            cr.cped.store(0, std::memory_order_release);
            cr.boneCount = 0;
            colBoneNames.clear();
            for (const skel::BoneInfo& bi : all) {
                std::string lo = bi.name;
                for (char& c : lo) c = static_cast<char>(std::tolower(static_cast<unsigned char>(c)));
                if (lo.rfind("skel_", 0) != 0 || lo.find("finger") != std::string::npos || lo.find("toe") != std::string::npos) continue;
                if (bi.slotIndex < 0 || bi.slotIndex >= sv.n || cr.boneCount >= hair::ColRec::kMaxBones) continue;
                cr.boneSlot[cr.boneCount++] = static_cast<int16_t>(bi.slotIndex);
                colBoneNames.push_back(lo);
            }
            cr.skelBuf = sv.buf;
            cr.nSlots  = sv.n;
            cr.comps   = 0;
            const std::string cpath = pjoin(g_dllDir, "OStimGTA_collider_rec.csv");
            if (fopen_s(&fc, cpath.c_str(), "w") != 0) fc = nullptr;
            if (fc) {
                std::fprintf(fc, "ms,comp,count");
                for (int c = 0; c < hair::ColRec::kMaxCols; ++c)
                    std::fprintf(fc, ",c%d.type,c%d.s0,c%d.s1,c%d.s2,c%d.px,c%d.py,c%d.pz,c%d.qx,c%d.qy,c%d.qz,c%d.qw", c, c, c, c, c, c, c, c, c, c, c);
                for (const std::string& nm : colBoneNames)
                    std::fprintf(fc, ",%s.qx,%s.qy,%s.qz,%s.qw,%s.px,%s.py,%s.pz", nm.c_str(), nm.c_str(), nm.c_str(), nm.c_str(), nm.c_str(), nm.c_str(), nm.c_str());
                std::fprintf(fc, "\n");
                lastColFrame = cr.frame;
                cr.cped.store(skel::resolvePed(player), std::memory_order_release);
            }
        }
        const int kN    = static_cast<int>(all.size());
        std::fprintf(f, "\n");
        on = true; rows = 0; startMs = nowMs; nextMs = nowMs;
        logf("PoseRec: started, %d/%d bones -> %s", found, kN, path.c_str());
        showNotification(("Запись поз началась (" + std::to_string(found) + " костей). Ctrl+Shift+F8 — стоп").c_str());
        return;
    }
    if (!on) return;
    if (g_thread.isActive()) { stop("scene started"); return; }
    if (nowMs - startMs > 180000ULL) { stop("180 s"); return; }
    if (nowMs < nextMs) return;
    nextMs = nowMs + 150ULL;

    if (fc) {
        hair::ColRec& cr = hair::g_colRec;
        const uint32_t s0 = cr.seq.load(std::memory_order_acquire);
        if ((s0 & 1u) == 0 && cr.frame != lastColFrame) {
            static hair::Collider cols[hair::ColRec::kMaxComps][hair::ColRec::kMaxCols];
            static float bones[hair::ColRec::kMaxBones][8];
            int counts[hair::ColRec::kMaxComps] = {};
            const int comps = std::min(cr.comps, hair::ColRec::kMaxComps);
            std::memcpy(cols, cr.cols, sizeof(cols));
            std::memcpy(bones, cr.bones, sizeof(bones));
            std::memcpy(counts, cr.colCount, sizeof(counts));
            const uint32_t fr = cr.frame;
            std::atomic_thread_fence(std::memory_order_acquire);
            if (cr.seq.load(std::memory_order_relaxed) == s0) {
                lastColFrame = fr;
                for (int ci = 0; ci < comps; ++ci) {
                    std::fprintf(fc, "%llu,%d,%d", static_cast<unsigned long long>(nowMs - startMs), ci, counts[ci]);
                    for (int c = 0; c < hair::ColRec::kMaxCols; ++c) {
                        if (c >= counts[ci]) { std::fprintf(fc, ",,,,,,,,,,,"); continue; }
                        const hair::Collider& k = cols[ci][c];
                        std::fprintf(fc, ",%u,%.4f,%.4f,%.4f,%.4f,%.4f,%.4f,%.4f,%.4f,%.4f,%.4f", k.typeBits & 0x3Fu, k.shape[0], k.shape[1],
                                     k.shape[2], k.pos[0], k.pos[1], k.pos[2], k.rot[0], k.rot[1], k.rot[2], k.rot[3]);
                    }
                    for (size_t b = 0; b < colBoneNames.size(); ++b)
                        std::fprintf(fc, ",%.4f,%.4f,%.4f,%.4f,%.4f,%.4f,%.4f", bones[b][0], bones[b][1], bones[b][2], bones[b][3],
                                     bones[b][4], bones[b][5], bones[b][6]);
                    std::fprintf(fc, "\n");
                }
            }
        }
    }

    skel::SkelView sv{};
    if (!skel::openSkeleton(nat::playerPedId(), sv)) return;
    std::fprintf(f, "%llu", static_cast<unsigned long long>(nowMs - startMs));
    for (size_t i = 0; i < slots.size(); ++i) {
        float v[8] = {};
        if (slots[i] >= sv.n || !hooks::guardedPeek(sv.buf + static_cast<size_t>(slots[i]) * 48, v, sizeof(v))) {
            std::fprintf(f, ",,,,,,,");
            continue;
        }
        std::fprintf(f, ",%.4f,%.4f,%.4f,%.4f,%.4f,%.4f,%.4f", v[0], v[1], v[2], v[3], v[4], v[5], v[6]);
    }
    std::fprintf(f, "\n");
    ++rows;
}

// Writes the skeleton dump once when the file is missing (the offline animation audit reads it).
// At most one attempt per load: waits for a player skeleton that stayed readable for 5 s, outside scenes.
static void tickAutoSkeletonDump(ULONGLONG nowMs) {
    static bool        s_done       = false;
    static ULONGLONG   s_nextMs     = 0;
    static ULONGLONG   s_readySince = 0;
    if (s_done || !g_engineReady || nowMs < s_nextMs) return;
    s_nextMs = nowMs + 1000ULL;

    const std::string outPath = pjoin(g_dllDir, "OStimGTA_skeleton_dump.json");
    if (g_dllDir.empty() || GetFileAttributesA(outPath.c_str()) != INVALID_FILE_ATTRIBUTES) {
        s_done = true;
        return;
    }
    const Ped player = nat::playerPedId();
    skel::SkelView sv{};
    if (g_thread.isActive() || !nat::doesEntityExist(player) || !skel::openSkeleton(player, sv)) {
        s_readySince = 0;
        return;
    }
    if (s_readySince == 0) s_readySince = nowMs;
    if (nowMs - s_readySince < 5000ULL) return;

    s_done = true;
    const std::string tmpPath = outPath + ".tmp";
    int boneCount = 0;
    if (skel::dumpSkeletonToJson(player, tmpPath, &boneCount) && MoveFileExA(tmpPath.c_str(), outPath.c_str(), 0)) {
        logf("Skeleton dump (automatic) OK: %d bones -> %s", boneCount, outPath.c_str());
    } else {
        DeleteFileA(tmpPath.c_str());
        logf("Skeleton dump (automatic) FAILED -> %s (no retry until the next load)", outPath.c_str());
    }
}

// ============================================================================
//  OStimThread Integration Callbacks
// ============================================================================
static bool      g_spawnInFlight    = false;
static ULONGLONG g_lastSavedSpawnMs = 0;

static void safeDeleteSpawnedPed(Ped ped) {
    forgetSavedWardrobe(ped);
    if (!nat::doesEntityExist(ped)) return;
    nat::setEntityVisible(ped, false);
    nat::setEntityCollision(ped, false, false, false);
    nat::setEntityAsMissionEntity(ped, true, true);
    nat::deletePed(&ped);
    if (nat::doesEntityExist(ped)) {
        // Fallback if DELETE_PED was deferred/ignored by the runner (e.g. VODKA Continued):
        // move out of view, release mission flag, and retry deletion once.
        const Vector3 cur = nat::getEntityCoords(ped);
        nat::freezeEntityPosition(ped, true);
        nat::setEntityCoords(ped, {cur.x, cur.y, cur.z - 200.0f}, false, false, false, false, -1.0f);
        nat::deletePed(&ped);
        if (nat::doesEntityExist(ped)) {
            nat::setPedAsNoLongerNeeded(&ped);
            nat::setEntityAsNoLongerNeeded(&ped);
        }
    }
}

static ThreadCallbacks makeThreadCallbacks() {
    ThreadCallbacks cb{};

    cb.onPlayAnim = [](int actorSlot, Ped ped, const std::string& animStem,
                       float phaseSec, float speed, bool looping, bool crossfade) {
        if (!ensurePoseHookReady()) return;
        std::shared_ptr<const OAnimClip> clip = g_animCache.get(animStem);
        if (!clip) {
            logf("WARN: Missing .oanim clip '%s', falling back to built-in test pose", animStem.c_str());
            static std::shared_ptr<const OAnimClip> s_fallback = OAnimClip::makeBuiltinTestPose();
            clip = s_fallback;
        }
        const SceneNode* node = g_thread.currentNode();
        const contacts::Track* track = node ? contacts::find(node->id, g_thread.speedIndex()) : nullptr;
        if (!g_skelMgr.setActorAnim(actorSlot, ped, clip, phaseSec, speed, looping, crossfade, track)) {
            logf("WARN: setActorAnim failed for slot=%d clip=%s", actorSlot, animStem.c_str());
        }
    };

    cb.impactClip = [](const std::string& stem) { return g_animCache.get(stem); };
    cb.impactClock = [](Ped p) { return g_skelMgr.impactPhase(p); };
    cb.onSetPlaybackSpeed = [](float playbackSpeed) {
        g_skelMgr.setAllActorsSpeed(playbackSpeed);
    };

    cb.onReleaseAnim = [](Ped ped) {
        const auto& actors = g_thread.actors();
        for (int i = 0; i < static_cast<int>(actors.size()) && i < face_driver::kMaxActors; ++i) {
            if (actors[static_cast<size_t>(i)].ped == ped) {
                face_driver::clearActor(i);
                break;
            }
        }
        g_skelMgr.clearActor(ped);
        g_facial.clearActor(ped);
        g_exprDirector.clearActor(ped);
    };

    static bool s_vpUndressWarnedThisScene = false;
    cb.onUndress = [](Ped ped, uint32_t stripMask, bool fullStrip,
                      const FemaleAppearance& femApp, const MaleAppearance& maleApp) {
        if (!g_cfg.autoUndress && !g_cfg.undressAtStart && !g_manualUndressOverride) return;
        if (vicepeds::isCustomPed(ped)) {
            if (g_manualUndressOverride || !s_vpUndressWarnedThisScene) {
                s_vpUndressWarnedThisScene = true;
                const char* msg = (i18n::getLang() == i18n::Lang::RU)
                                      ? "VicePeds: персонажи не раздеваются — нужна раздетая модель (.character)"
                                      : "VicePeds: custom characters cannot be undressed — use a nude .character model";
                setBanner(msg, 4500ULL, false);
            }
        }
        undressPed(ped, stripMask, fullStrip, g_cfg.applyAnatomy, &femApp, &maleApp);
        noteAnatomy(ped);
    };

    cb.onUndressVsu = [](Ped ped, vsu::UndressStage stage, bool bottomOnly,
                         const FemaleAppearance& femApp, const MaleAppearance& maleApp) {
        if (!g_cfg.autoUndress && !g_cfg.undressAtStart && !g_manualUndressOverride) return;
        if (vicepeds::isCustomPed(ped)) {
            if (g_manualUndressOverride || !s_vpUndressWarnedThisScene) {
                s_vpUndressWarnedThisScene = true;
                const char* msg = (i18n::getLang() == i18n::Lang::RU)
                                      ? "VicePeds: персонажи не раздеваются — нужна раздетая модель (.character)"
                                      : "VicePeds: custom characters cannot be undressed — use a nude .character model";
                setBanner(msg, 4500ULL, false);
            }
        }
        undressPedVsuStage(ped, stage, bottomOnly, g_cfg.applyAnatomy, &femApp, &maleApp);
        noteAnatomy(ped);
    };

    cb.onClimaxEvent = [](int actorIdx, Ped actorPed, bool actorIsFemale,
                          int partnerIdx, Ped partnerPed, uint8_t penisTargetMode,
                          bool isPullout, bool isFacial, bool isChest, bool isBack,
                          bool isThigh, bool partnerOral, float climaxDurSec) {
        phys_rt::ClimaxEventInfo ev{};
        ev.actorIdx        = actorIdx;
        ev.actorPed        = actorPed;
        ev.actorIsFemale   = actorIsFemale;
        ev.partnerIdx      = partnerIdx;
        ev.partnerPed      = partnerPed;
        ev.penisTargetMode = penisTargetMode;
        ev.isPullout       = isPullout;
        ev.isFacialTagged  = isFacial;
        ev.isChestTagged   = isChest;
        ev.isBackTagged    = isBack;
        ev.isThighTagged   = isThigh;
        ev.partnerOral     = partnerOral;
        ev.climaxDurSec    = climaxDurSec;

        Vector3 facePos{}, faceFwd{}, faceUp{};
        bool hasFace = false;
        Vector3 torsoPos{}, pelvisPos{};
        bool hasBody = false;
        if (partnerPed.valid() && nat::doesEntityExist(partnerPed)) {
            hasFace = g_skelMgr.getActorFacePoseWorld(partnerPed, facePos, faceFwd, faceUp);
            const Vector3 pBase = nat::getEntityCoords(partnerPed);
            pelvisPos = pBase;
            torsoPos  = Vector3{pBase.x, pBase.y, pBase.z + 0.24f};
            Vector3 zPos{}, zFwd{}, zRight{}, zUp{};
            float fDist = 0.0f, mO = 0.0f, mU = 0.0f, mV = 0.0f, mW = 0.0f, mH = 0.0f;
            const int prefPelvisZone = (penisTargetMode == 5) ? 12 /*Perineum*/ : 11 /*Vulva*/;
            if (g_skelMgr.getActorZoneWorldTransform(partnerPed, prefPelvisZone, zPos, zFwd, zRight, zUp, fDist, mO, mU, mV, mW, mH) ||
                g_skelMgr.getActorZoneWorldTransform(partnerPed, 11 /*Vulva*/, zPos, zFwd, zRight, zUp, fDist, mO, mU, mV, mW, mH) ||
                g_skelMgr.getActorZoneWorldTransform(partnerPed, 5 /*Pelvis*/, zPos, zFwd, zRight, zUp, fDist, mO, mU, mV, mW, mH)) {
                pelvisPos = zPos;
            }
            if (g_skelMgr.getActorZoneWorldTransform(partnerPed, 1 /*Chest*/, zPos, zFwd, zRight, zUp, fDist, mO, mU, mV, mW, mH)) {
                torsoPos = zPos;
            }
            hasBody   = true;
        }
        g_phys.onClimaxEvent(ev,
                             hasFace ? &facePos   : nullptr,
                             hasBody ? &torsoPos  : nullptr,
                             hasBody ? &pelvisPos : nullptr);
    };

    cb.onRedress = [](Ped ped) {
        s_vpUndressWarnedThisScene = false;
        redressPed(ped);
    };

    cb.onApplyAppearance = [](Ped ped, bool isFemale, bool isPlayer,
                              const FemaleAppearance& femApp, const MaleAppearance& maleApp) {
        noteAnatomy(ped);
        return applyPedAppearanceLive(ped, isFemale, isPlayer, femApp, maleApp);
    };

    cb.onFacialUpdate = [](Ped ped, const std::string& exprName, float excitement,
                           float speed, float lookPitch, float lookYaw) {
        const auto& actorsEarly = g_thread.actors();
        const ThreadActorState* actEarly = nullptr;
        for (const auto& a : actorsEarly) {
            if (a.ped == ped) { actEarly = &a; break; }
        }
        constexpr uint32_t kLowerSlotMask = (1u << (32 - 30)) | (1u << (52 - 30)) |
                                            (1u << (53 - 30)) | (1u << (54 - 30));
        const bool lowerUndressed = vicepeds::isCustomPed(ped) ||
                                    (actEarly && (actEarly->undressed || ((actEarly->strippedMask & kLowerSlotMask) != 0u))) ||
                                    ostim::isPedLowerUndressedCached(ped);
        if (!g_cfg.enableFacial) {
            face_driver::setEnabled(false);
            g_facial.clearActor(ped);
            g_exprDirector.clearActor(ped);
            g_skelMgr.setActorFacial(ped, 0.0f, 0.0f, 0.0f, 0.0f, 0.0f, 0.0f, false,
                                     0.0f, false, false, skel::PenisTargetMode::None, false,
                                     0.0f, 1.0f, false, false, false, lowerUndressed);
            return;
        }
        // Generic excitement tiers delegate to FacialEngine Layer 4 smooth curve (and allow Layer 2 events);
        // explicit scene/action overrides (climax, openmouth, tongue, kissing, penetrated, stimulated, etc.) override Layer 1.
        std::string overrideExpr;
        if (!exprName.empty() &&
            exprName != "neutral" &&
            exprName != "sensual" &&
            exprName != "pleasure_high" &&
            exprName.rfind("tier_", 0) != 0) {
            overrideExpr = exprName;
        }
        const float normSpeed = std::clamp((speed - 0.5f) / 2.5f, 0.0f, 1.0f);

        // Locate actor slot & Drive native Rockstar FaceEngine (44 DOFs via crExpressions::ProcessAll)
        int actorIdx = -1;
        const ThreadActorState* act = nullptr;
        const auto& actors = g_thread.actors();
        for (int i = 0; i < static_cast<int>(actors.size()); ++i) {
            if (actors[static_cast<size_t>(i)].ped == ped) {
                actorIdx = i;
                act      = &actors[static_cast<size_t>(i)];
                break;
            }
        }

        // PhotoMode Manual Facial Expression Override (works live even while scene is frozen!)
        const auto manualPreset = (actorIdx >= 0) ? g_photoMode.actorExpr(actorIdx) : photo_math::ManualExprPreset::Auto;
        const bool hasManualExpr = (manualPreset != photo_math::ManualExprPreset::Auto);
        const photo_math::ManualExprMapping manualMap = hasManualExpr
                                                            ? photo_math::mapManualExpr(manualPreset, act ? act->isFemale : true)
                                                            : photo_math::ManualExprMapping{};

        float effExcitement = excitement;
        float effSpeed      = speed;
        float effNormSpeed  = normSpeed;
        if (hasManualExpr && manualMap.isOverride) {
            overrideExpr  = manualMap.facialToken;
            effExcitement = manualMap.excitement;
            effSpeed      = manualMap.speed;
            effNormSpeed  = std::clamp((manualMap.speed - 0.5f) / 2.5f, 0.0f, 1.0f);
        }

        // OStim JSON expressions (nullptr = nothing loaded, switched off, or manual PhotoMode override active)
        const face_driver::ExprLayer* exprLayer = nullptr;
        if (!hasManualExpr && g_cfg.useJsonExpressions && act && !g_exprLib.empty()) {
            face_expr::Request rq{};
            rq.isFemale   = act->isFemale;
            rq.isClimaxing = act->isClimaxing;
            rq.excitement = effExcitement;
            rq.speed01    = effNormSpeed;
            rq.underlying = g_exprLib.underlyingFor(g_thread.currentNode(), actorIdx, act->actionExpr,
                                                    [](const std::string& t) { return g_graph.findAction(t); });
            rq.overrideExpr = g_exprLib.forSet(act->roleExpr);
            exprLayer = &g_exprDirector.update(ped, rq, g_exprLib, GetTickCount64());
        }

        const bool wantFaceEngine = g_cfg.useNativeMood && g_exprHookOk &&
                                    act != nullptr && actorIdx >= 0 && actorIdx < face_driver::kMaxActors;
        const std::string exprLow = strutil::toLower(overrideExpr);
        const bool isGeoOral = (actorIdx >= 0 && actorIdx < face_driver::kMaxActors) &&
                               skel::isGeoOralGiver(actorIdx);
        const bool isOralGiverExpr = hasManualExpr
                                         ? (manualMap.oralOpen > 0.5f)
                                         : ((act && act->isGivingOral) || isGeoOral ||
                                            exprLow == "openmouth" || exprLow == "blowjob" ||
                                            exprLow == "oral" || exprLow == "deepthroating" ||
                                            exprLow == "tongue" || exprLow == "licking");
        const bool isOralReceiver  = hasManualExpr ? false : (act && act->isReceivingOral);
        const bool effClimaxing    = hasManualExpr ? (manualMap.faceMoodId == 3) : (act && act->isClimaxing);
        const bool effAfterglow    = hasManualExpr ? (manualMap.faceMoodId == 8) : (act && act->isAfterglow);
        const bool effKissing      = hasManualExpr ? (manualMap.faceMoodId == 7) : (act && act->isKissing);
        const bool effAhegao       = hasManualExpr ? manualMap.enableAhegao : g_cfg.enableClimaxAhegao;
        float targetOralJawExtra   = 0.0f;

        face_driver::FaceMood mood = face_driver::FaceMood::Slow;
        float oralOpen = 0.0f;
        if (wantFaceEngine) {
            face_driver::setEnabled(true);

            if (hasManualExpr) {
                mood               = static_cast<face_driver::FaceMood>(manualMap.faceMoodId);
                oralOpen           = manualMap.oralOpen;
                targetOralJawExtra = manualMap.oralJawExtra;
            } else if ((act && act->isClimaxing) || exprLow == "climax" || exprLow == "orgasm") {
                mood = face_driver::FaceMood::Climax;
            } else if (isOralGiverExpr) {
                mood               = act->isFemale ? face_driver::FaceMood::OralFemaleGiver : face_driver::FaceMood::OralMaleGiver;
                oralOpen           = 1.0f;
                targetOralJawExtra = act->isFemale ? 1.0f : 0.35f;
            } else if (isOralReceiver) {
                mood = face_driver::FaceMood::OralReceiver;
            } else if ((act && act->isKissing) || exprLow == "kissing" || exprLow == "kiss") {
                mood = face_driver::FaceMood::Kiss;
            } else if ((act && act->isAfterglow) || exprLow == "afterglow") {
                mood = face_driver::FaceMood::Afterglow;
            } else if (act && act->isIdlePose && effExcitement < 20.0f) {
                mood = face_driver::FaceMood::Idle;
            } else if (effNormSpeed > 0.65f || effExcitement > 70.0f) {
                mood = face_driver::FaceMood::Fast;
            } else {
                mood = face_driver::FaceMood::Slow;
            }
        } else {
            if (!g_cfg.useNativeMood) {
                face_driver::setEnabled(false);
            }
            if (hasManualExpr) {
                targetOralJawExtra = manualMap.oralJawExtra;
            } else if (isOralGiverExpr) {
                targetOralJawExtra = (act && !act->isFemale) ? 0.35f : 1.0f;
            }
        }

        // Auto Partner Eye Contact: organically tracks the best in-FOV partner's eyes when scene JSON
        // did not author an explicit look offset and actor is not mid-climax or kissing.
        float effLookPitch  = lookPitch;
        float effLookYaw    = lookYaw;
        bool  eyeGazeLocked = (act && act->hasExplicitLook);
        if (g_cfg.enableAutoEyeContact && act && !act->hasExplicitLook &&
            !effClimaxing && !effKissing && actors.size() >= 2) {
            Vector3 myEye{}, myFwd{}, myUp{};
            if (g_skelMgr.getActorFacePoseWorld(ped, myEye, myFwd, myUp)) {
                const float hP[3] = {myEye.x, myEye.y, myEye.z};
                const float hF[3] = {myFwd.x, myFwd.y, myFwd.z};
                const float hU[3] = {myUp.x,  myUp.y,  myUp.z};
                float bestScore = 1e30f;
                float bestPitch = 0.0f, bestYaw = 0.0f;
                bool  foundTarget = false;
                const bool isPovMode = (g_cineCam.mode() == CineMode::FirstPersonPOV);
                const int  povIdx    = isPovMode ? g_cineCam.povActorIdx() : -1;
                const Vector3 povCamPos = isPovMode ? nat::getFinalRenderedCamCoord() : Vector3{};
                for (int pi = 0; pi < static_cast<int>(actors.size()); ++pi) {
                    if (pi == actorIdx) continue;
                    Vector3 pEye{}, pFwd{}, pUp{};
                    if (!g_skelMgr.getActorFacePoseWorld(actors[static_cast<size_t>(pi)].ped, pEye, pFwd, pUp)) continue;
                    // In First-Person POV, aim at the live POV camera for the POV actor so eye contact
                    // hits the viewer's lens directly despite the +11.5cm near-plane clearance offset.
                    const Vector3 tgtEye = (isPovMode && pi == povIdx) ? povCamPos : pEye;
                    const float tP[3] = {tgtEye.x, tgtEye.y, tgtEye.z};
                    float ecPitch = 0.0f, ecYaw = 0.0f;
                    if (!face_driver::computeAutoEyeContact(hP, hF, hU, tP, ecPitch, ecYaw)) continue;
                    const float dx = tgtEye.x - myEye.x;
                    const float dy = tgtEye.y - myEye.y;
                    const float dz = tgtEye.z - myEye.z;
                    const float dist = std::sqrt(dx * dx + dy * dy + dz * dz);
                    const float fwdDot = (dist > 1e-4f)
                                             ? ((dx * myFwd.x + dy * myFwd.y + dz * myFwd.z) / dist)
                                             : 0.0f;
                    // Prefer partners directly in front of the face (high fwdDot) over side-by-side partners,
                    // with strong priority for Actor 0 (or the active POV actor) in 3P+ scenes.
                    const bool isPrimary = (isPovMode ? (pi == povIdx) : (pi == 0));
                    const float score = (1.5f - std::clamp(fwdDot, 0.0f, 1.0f)) * dist * (isPrimary ? 0.35f : 1.0f);
                    if (score < bestScore) {
                        bestScore   = score;
                        bestPitch   = ecPitch;
                        bestYaw     = ecYaw;
                        foundTarget = true;
                    }
                }
                if (foundTarget) {
                    effLookPitch  = bestPitch;
                    effLookYaw    = bestYaw;
                    eyeGazeLocked = true;
                }
            }
        }

        const float climaxProg01 = hasManualExpr
                                       ? manualMap.climaxProgress01
                                       : ((act && act->isClimaxing && g_thread.climaxDurationSec() > 0.1f)
                                              ? std::clamp(1.0f - act->climaxTimer / g_thread.climaxDurationSec(), 0.0f, 1.0f)
                                              : -1.0f);

        const auto ptMode = act ? static_cast<skel::PenisTargetMode>(act->penisTargetMode)
                                : skel::PenisTargetMode::None;
        const Ped ptPed = (act && act->penisTargetSlot >= 0 && act->penisTargetSlot < static_cast<int>(actors.size()))
                              ? actors[static_cast<size_t>(act->penisTargetSlot)].ped
                              : Ped{};
        g_skelMgr.setActorPenisTarget(ped, ptPed);
        const FacialPoseOut fp = g_facial.updateActor(
            ped, 0.05f, overrideExpr, "", 0.0f,
            effExcitement, effNormSpeed, effLookPitch, effLookYaw, g_cfg.useNativeMood, wantFaceEngine,
            targetOralJawExtra, exprLayer,
            act ? act->isFemale : true, effAhegao,
            act ? act->stamina : 1.0f, climaxProg01);
        const bool eyeGazeActive = eyeGazeLocked || (effClimaxing && effAhegao);
        if (wantFaceEngine && actorIdx >= 0 && act) {
            // Forward resolved smooth eyePitch/eyeYaw (Auto-Eye Contact / scene gaze / climax eye-roll)
            // directly into FaceEngine's native kDofEyeLookL/R (0x1DD10849 / 0x64495675) Vec2 DOFs!
            const uintptr_t skelObj = g_skelMgr.getActorSkelObj(ped);
            const ULONGLONG nowMs = GetTickCount64();
            const ULONGLONG effClimaxStartMs =
                (hasManualExpr && effClimaxing) ? (nowMs > 1800ULL ? (nowMs - 1800ULL) : 1ULL) : act->climaxStartMs;
            const ULONGLONG effAfterglowStartMs =
                (hasManualExpr && effAfterglow) ? (nowMs > 1000ULL ? (nowMs - 1000ULL) : 1ULL) : act->afterglowStartMs;
            face_driver::updateActor(actorIdx, skelObj, act->isFemale, mood, oralOpen,
                                     effExcitement * 0.01f, effSpeed, g_cfg.facialIntensity, exprLayer,
                                     effClimaxStartMs, g_thread.climaxDurationSec(),
                                     effAfterglowStartMs, g_thread.afterglowDurationSec(),
                                     act->stamina, effAhegao,
                                     fp.eyeYaw, fp.eyePitch, eyeGazeActive);
        }
        g_skelMgr.setActorFacial(ped, fp.jawOpen, fp.eyePitch, fp.eyeYaw, fp.blink, fp.brow,
                                 fp.tongueOut, fp.moodDrivesJaw, fp.oralJawExtra,
                                 isOralGiverExpr, isOralReceiver, ptMode, effKissing,
                                 effExcitement * 0.01f, act ? act->stamina : 1.0f,
                                 effClimaxing, effAfterglow,
                                 eyeGazeActive, lowerUndressed,
                                 act ? act->erectionOverride : 0);
    };

    cb.onPlaySound = [](const std::string& category, Vector3 pos, bool isFemale) {
        // Resolve the exact speaking actor for facial expressions + real-time audio lip-sync
        int   bestIdx    = -1;
        float bestExc    = 0.0f;
        face_driver::VocalKind vocalKind = face_driver::VocalKind::None;
        const bool isVocalEvent = (category == "moan" || category == "moan_muffled" ||
                                   category == "climax" || category == "kiss" || category == "laugh");
        if (isVocalEvent || category == "spank") {
            const auto& actors = g_thread.actors();
            float bestDistSq = 1e30f;
            for (int i = 0; i < static_cast<int>(actors.size()); ++i) {
                const auto& a = actors[static_cast<size_t>(i)];
                if (a.isFemale != isFemale || !nat::doesEntityExist(a.ped)) continue;
                const Vector3 ap = nat::getEntityCoords(a.ped);
                const float dx = ap.x - pos.x, dy = ap.y - pos.y, dz = ap.z - pos.z;
                const float d2 = dx * dx + dy * dy + dz * dz;
                if (bestIdx < 0 || d2 < bestDistSq) {
                    bestDistSq = d2;
                    bestIdx    = i;
                    bestExc    = a.excitement;
                }
            }
            if (g_cfg.enableFacial && bestIdx >= 0) {
                const Ped targetPed = actors[static_cast<size_t>(bestIdx)].ped;
                if (category == "moan" || category == "moan_muffled" || category == "spank" || category == "climax") {
                    const float dur = (category == "climax") ? 2.5f : ((category == "spank") ? 0.55f : 0.85f);
                    g_facial.triggerEvent(targetPed, (category == "moan_muffled") ? "moan" : category, dur);
                }
                if (g_cfg.useJsonExpressions) {
                    g_exprDirector.triggerEvent(targetPed, (category == "moan_muffled") ? "moan" : category, g_exprLib);
                }
                if (bestIdx < face_driver::kMaxActors) {
                    if (category == "moan" || category == "moan_muffled") vocalKind = face_driver::VocalKind::Moan;
                    else if (category == "climax")                        vocalKind = face_driver::VocalKind::Climax;
                    else if (category == "kiss")                          vocalKind = face_driver::VocalKind::Kiss;
                    else if (category == "laugh")                         vocalKind = face_driver::VocalKind::Laugh;
                    if (vocalKind != face_driver::VocalKind::None) {
                        g_facial.onVocalTrigger(bestIdx, vocalKind);
                    }
                }
            }
        }

        if (!g_cfg.enableAudio || !g_audio.isReady()) return;

        std::string audioCat = category;
        float pitchScale = 1.0f;
        const bool isMuffled = (category == "moan_muffled");
        if (category == "moan") {
            audioCat = (bestExc >= 70.0f) ? (isFemale ? "moan_intense_f" : "moan_intense_m")
                                          : (isFemale ? "moan_f" : "moan_m");
        } else if (isMuffled) {
            audioCat = isFemale ? "moan_muffled_f" : "moan_muffled_m";
        } else if (category == "climax") {
            audioCat = isFemale ? "climax_f" : "climax_m";
        }

        Vector3 camPos{};
        float   camYawRad = 0.0f;
        if (g_freeCam.isActive()) {
            camPos    = g_freeCam.getCamPos();
            camYawRad = g_freeCam.getCamYawRad();
        } else {
            camPos = nat::getFinalRenderedCamCoord();
            const Vector3 camRot = nat::getFinalRenderedCamRot(2);
            camYawRad = g_freeCam.rotIsDegrees() ? (camRot.z * FreeCam::kDeg2Rad) : camRot.z;
        }

        // Resolve voice volume multiplier: per-actor manual override takes priority over global gender volume
        float actorVolMult = 1.0f;
        if (isVocalEvent) {
            const auto& actors = g_thread.actors();
            if (bestIdx >= 0 && bestIdx < static_cast<int>(actors.size()) &&
                actors[static_cast<size_t>(bestIdx)].voiceVolumeOverride >= 0.0f) {
                actorVolMult = actors[static_cast<size_t>(bestIdx)].voiceVolumeOverride;
            } else {
                actorVolMult = isFemale ? g_cfg.femaleVoiceVolume : g_cfg.maleVoiceVolume;
            }
        }

        LipSyncClip lipClip{};
        const bool wantLip = (g_cfg.enableFacial && g_cfg.enableAudioLipSync &&
                              bestIdx >= 0 && bestIdx < face_driver::kMaxActors &&
                              vocalKind != face_driver::VocalKind::None);
        const bool played = g_audio.playCategory(audioCat, pos, camPos, camYawRad, pitchScale,
                                                 wantLip ? &lipClip : nullptr, "", actorVolMult,
                                                 isVocalEvent ? bestIdx : -1);
        if (played && wantLip && !lipClip.frames.empty()) {
            const float effPitch    = isMuffled ? 0.88f : pitchScale;
            const float frameStepMs = static_cast<float>(LipSyncClip::kFrameMs) / std::clamp(effPitch, 0.5f, 2.0f);
            g_facial.onVocalAudioStart(bestIdx, vocalKind,
                                       &lipClip.frames[0].amp,
                                       &lipClip.frames[0].funnel,
                                       sizeof(LipSyncFrame),
                                       static_cast<uint32_t>(lipClip.frames.size()),
                                       frameStepMs,
                                       isMuffled,
                                       lipClip.speechiness);
        }
    };

    cb.onNotify = [](const std::string& msg) {
        setBanner(msg, 3500ULL, true);
    };

    cb.onQueryActorRoot = [](Ped ped, float outTargetChar[3], float outRootBindT[3]) -> bool {
        return g_skelMgr.queryAndSyncActorRoot(ped, outTargetChar, outRootBindT);
    };

    cb.onSetSosBend = [](Ped ped, int sosBend) {
        g_skelMgr.setActorSosBend(ped, sosBend);
    };

    cb.onSetScale = [](Ped ped, float scale) {
        g_skelMgr.setActorScale(ped, scale);
    };

    cb.onReadBodySize = [](Ped ped) -> float {
        return skel::readPedBodySizeByHandle(ped);
    };

    cb.onWriteBodySize = [](Ped ped, float scale) -> bool {
        return skel::writePedBodySizeByHandle(ped, scale);
    };

    cb.onQueryActorBindMetrics = [](Ped ped, float& outHeadH, float& outMouthH, float& outHipToSole) -> bool {
        return g_skelMgr.getActorBindMetrics(ped, outHeadH, outMouthH, outHipToSole);
    };

    cb.onSetScaleParams = [](Ped ped, float entityScale, float actorScale, float sceneScale, float alignScale) {
        g_skelMgr.setActorScaleParams(ped, entityScale, actorScale, sceneScale, alignScale);
    };

    cb.onSetActorSceneTransform = [](Ped ped, float offX, float offY, float offZ, float yawRad) {
        g_skelMgr.setActorSceneTransform(ped, offX, offY, offZ, yawRad);
    };

    cb.onSetActorTilt = [](Ped ped, float fwdRad, float sideRad) {
        g_skelMgr.setActorTilt(ped, fwdRad, sideRad);
    };

    cb.onQuerySceneMinBodyZ = [](float& outMinZ) -> bool {
        return skel::querySceneMinBodyZ(outMinZ);
    };

    cb.onUpdateHairFloors = [](const ActorFloorDef* floors, int count) {
        if (!floors || count <= 0) {
            g_skelMgr.clearHairFloors();
            return;
        }
        Ped peds[hair::kMaxActors]{};
        hair::Floor hf[hair::kMaxActors]{};
        const int n = (count < hair::kMaxActors) ? count : hair::kMaxActors;
        for (int i = 0; i < n; ++i) {
            peds[i]         = floors[i].ped;
            hf[i].point[0]  = floors[i].point[0];
            hf[i].point[1]  = floors[i].point[1];
            hf[i].point[2]  = floors[i].point[2];
            hf[i].normal[0] = floors[i].normal[0];
            hf[i].normal[1] = floors[i].normal[1];
            hf[i].normal[2] = floors[i].normal[2];
        }
        g_skelMgr.updateHairFloors(peds, hf, n);
    };

    cb.onReapplyExprs = [](Ped ped, const std::vector<SavedCharacterExpr>& exprs) {
        reapplySavedExprs(ped, exprs);
    };

    cb.onDeleteSpawnedPed = [](Ped ped) {
        safeDeleteSpawnedPed(ped);
    };

    return cb;
}

// ============================================================================
//  Hidden Player Management & 3D -> 2D Highlighted Actor Head Marker
// ============================================================================
static void hidePlayerAtSceneCenter(Ped player, Vector3 savedPos, float savedHeading) {
    g_playerHiddenForScene     = true;
    g_hiddenPlayerSavedPos     = savedPos;
    g_hiddenPlayerSavedHeading = savedHeading;
    if (nat::doesEntityExist(player)) {
        nat::setEntityVisible(player, false);
        nat::setEntityCollision(player, false, false, false);
        nat::freezeEntityPosition(player, true);
        nat::setEntityInvincible(player, true);
        nat::setEntityCoords(player, g_thread.anchorPos(), false, false, false, false, -1.0f);
        nat::setEntityVelocity(player, {0.0f, 0.0f, 0.0f});
    }
}

static void restoreHiddenPlayer(bool restoreSavedPos) {
    if (!g_playerHiddenForScene) return;
    const Ped player = nat::playerPedId();
    if (nat::doesEntityExist(player)) {
        if (restoreSavedPos && g_cfg.resetPositionOnEnd) {
            float gZ = g_hiddenPlayerSavedPos.z - 0.95f;
            nat::getGroundZAndNormal({g_hiddenPlayerSavedPos.x, g_hiddenPlayerSavedPos.y,
                                      g_hiddenPlayerSavedPos.z + 0.5f}, gZ);
            nat::setEntityCoords(player, {g_hiddenPlayerSavedPos.x, g_hiddenPlayerSavedPos.y, gZ},
                                 false, false, false, false, -1.0f);
            nat::setEntityHeading(player, g_hiddenPlayerSavedHeading);
        }
        nat::setEntityVisible(player, true);
        nat::freezeEntityPosition(player, false);
        nat::setEntityCollision(player, true, true, false);
        nat::setEntityInvincible(player, false);
        nat::setPedCanRagdoll(player, true);
        nat::setPedCanRagdollFromPlayerImpact(player, true);
        nat::setBlockingOfNonTemporaryEvents(player, false);
        nat::setPedKeepTask(player, false);
        nat::setPedCanUseAutoConversationLookat(player, true);
        nat::clearPedTasksImmediately(player);
        nat::setEntityVelocity(player, {0.0f, 0.0f, 0.0f});
    }
    g_playerHiddenForScene = false;
}

static void trackHiddenSceneNpc(Ped ped) {
    if (!nat::doesEntityExist(ped)) return;
    for (const Ped existing : g_hiddenSceneNpcs) {
        if (existing == ped) return;
    }
    g_hiddenSceneNpcs.push_back(ped);
}

static void restoreHiddenSceneNpcs() {
    for (const Ped p : g_hiddenSceneNpcs) {
        if (!nat::doesEntityExist(p)) continue;
        nat::setEntityVisible(p, true);
        nat::freezeEntityPosition(p, false);
        nat::setEntityCollision(p, true, true, false);
        nat::setEntityInvincible(p, false);
        nat::setPedCanRagdoll(p, true);
        nat::setPedCanRagdollFromPlayerImpact(p, true);
        nat::setBlockingOfNonTemporaryEvents(p, false);
        nat::setPedKeepTask(p, false);
        nat::setPedCanUseAutoConversationLookat(p, true);
        nat::clearPedTasksImmediately(p);
        nat::setEntityVelocity(p, {0.0f, 0.0f, 0.0f});
    }
    g_hiddenSceneNpcs.clear();
}

static void updateHeadMarker() {
    const int idx = g_ui.getHighlightedActorIndex();
    if (idx < 0 || !g_thread.isActive() || idx >= g_thread.actorCount()) {
        g_ui.setHeadMarker({});
        return;
    }

    Ped ped{};
    bool isPlayer = false;
    bool isFemale = true;
    std::string name;
    FemaleAppearance femApp{};
    MaleAppearance   maleApp{};
    if (!g_thread.getActorInfo(idx, ped, isPlayer, isFemale, name, femApp, maleApp) ||
        !nat::doesEntityExist(ped)) {
        g_ui.setHeadMarker({});
        return;
    }

    Vector3 headPos{};
    if (!g_skelMgr.getActorHeadWorldPos(ped, headPos)) {
        const Vector3 ec = nat::getEntityCoords(ped);
        headPos = {ec.x, ec.y, ec.z + 0.75f};
    }
    const Vector3 target{headPos.x, headPos.y, headPos.z + 0.25f};

    g_freeCam.ensureRotationUnits();
    const Vector3 camPos = nat::getFinalRenderedCamCoord();
    const Vector3 camRot = nat::getFinalRenderedCamRot(2);
    float fovDeg         = nat::getFinalRenderedCamFov();
    if (!std::isfinite(camPos.x + camPos.y + camPos.z + camRot.x + camRot.y + camRot.z)) {
        g_ui.setHeadMarker({});
        return;
    }
    if (!std::isfinite(fovDeg) || fovDeg < 10.0f || fovDeg > 140.0f) {
        fovDeg = 55.0f;
    }

    const float k     = g_freeCam.rotIsDegrees() ? FreeCam::kDeg2Rad : 1.0f;
    const float pitch = camRot.x * k;
    const float roll  = camRot.y * k;
    const float yaw   = camRot.z * k;

    const float cp = std::cos(pitch), sp = std::sin(pitch);
    const float cy = std::cos(yaw),   sy = std::sin(yaw);
    const float cr = std::cos(roll),  sr = std::sin(roll);

    // GTA camera basis (rotOrder = 2): forward = (-sin(yaw)*cos(pitch), cos(yaw)*cos(pitch), sin(pitch))
    const float fwd[3]    = {-sy * cp, cy * cp, sp};
    const float right0[3] = {cy, sy, 0.0f};
    const float up0[3]    = {sy * sp, -cy * sp, cp};
    const float right[3]  = {
        right0[0] * cr + up0[0] * sr,
        right0[1] * cr + up0[1] * sr,
        right0[2] * cr + up0[2] * sr
    };
    const float up[3] = {
        up0[0] * cr - right0[0] * sr,
        up0[1] * cr - right0[1] * sr,
        up0[2] * cr - right0[2] * sr
    };

    const float dx = target.x - camPos.x;
    const float dy = target.y - camPos.y;
    const float dz = target.z - camPos.z;

    const float camZ = dx * fwd[0]   + dy * fwd[1]   + dz * fwd[2];
    if (camZ <= 0.08f) {
        g_ui.setHeadMarker({});
        return;
    }
    const float camX = dx * right[0] + dy * right[1] + dz * right[2];
    const float camY = dx * up[0]    + dy * up[1]    + dz * up[2];

    const int cx = GetSystemMetrics(SM_CXSCREEN);
    const int cyScr = GetSystemMetrics(SM_CYSCREEN);
    const float aspect = (cx > 0 && cyScr > 0)
                             ? std::clamp(static_cast<float>(cx) / static_cast<float>(cyScr), 1.0f, 4.0f)
                             : (16.0f / 9.0f);

    const float tanHalfY = std::tan(fovDeg * 0.5f * FreeCam::kDeg2Rad);
    const float tanHalfX = tanHalfY * aspect;
    if (tanHalfY <= 1e-4f || tanHalfX <= 1e-4f) {
        g_ui.setHeadMarker({});
        return;
    }

    const float ndcX = camX / (camZ * tanHalfX);
    const float ndcY = camY / (camZ * tanHalfY);
    const float rawSx = 0.5f + 0.5f * ndcX;
    const float rawSy = 0.5f - 0.5f * ndcY;
    if (!std::isfinite(rawSx) || !std::isfinite(rawSy) ||
        rawSx < -0.1f || rawSx > 1.1f || rawSy < -0.1f || rawSy > 1.1f) {
        g_ui.setHeadMarker({});
        return;
    }

    char lbl[96];
    std::snprintf(lbl, sizeof(lbl), "[%d/%d] %s", idx + 1, g_thread.actorCount(), name.c_str());

    ui::HeadMarkerView hm{};
    hm.visible  = true;
    hm.sx       = std::clamp(rawSx, 0.04f, 0.96f);
    hm.sy       = std::clamp(rawSy, 0.04f, 0.96f);
    hm.isFemale = isFemale;
    hm.label    = lbl;
    g_ui.setHeadMarker(hm);
}

// ============================================================================
//  Scene Start / Stop Helpers
// ============================================================================
// Build live world-space actor pose context for Cinematic Camera Director & First-Person POV
static cine_math::ShotContext buildCineShotContext() {
    cine_math::ShotContext ctx{};
    const Vector3 anchor = g_thread.isActive()
                               ? g_thread.anchorPos()
                               : nat::getEntityCoords(nat::playerPedId());
    ctx.sceneCenter     = {anchor.x, anchor.y, anchor.z};
    ctx.sceneHeadingRad = g_thread.isActive()
                              ? g_thread.anchorHeadingRad()
                              : (nat::getEntityHeading(nat::playerPedId()) * FreeCam::kDeg2Rad);
    if (!g_thread.isActive()) return ctx;

    const auto& actors = g_thread.actors();
    ctx.actorCount     = std::min(static_cast<int>(actors.size()), 8);
    ctx.isOral         = g_thread.isCurrentSceneOral();
    ctx.isKiss         = g_thread.isCurrentSceneKiss();
    ctx.climaxActorIdx = g_thread.climaxingActorIndex();
    ctx.anyClimax      = (ctx.climaxActorIdx >= 0);
    ctx.anyAfterglow   = g_thread.isAnyActorAfterglow();
    ctx.normSpeed01    = (g_thread.speedCount() > 1)
                             ? std::clamp(static_cast<float>(g_thread.speedIndex()) /
                                              static_cast<float>(g_thread.speedCount() - 1),
                                          0.0f, 1.0f)
                             : 0.35f;
    if (ctx.anyClimax && g_thread.climaxDurationSec() > 0.1f) {
        const auto& ca = actors[static_cast<size_t>(ctx.climaxActorIdx)];
        ctx.climaxProgress01 = std::clamp(1.0f - ca.climaxTimer / g_thread.climaxDurationSec(), 0.0f, 1.0f);
    }

    for (int i = 0; i < ctx.actorCount; ++i) {
        const ThreadActorState& a = actors[static_cast<size_t>(i)];
        cine_math::ActorPoseBrief& b = ctx.actors[i];
        b.isFemale    = a.isFemale;
        b.isClimaxing = a.isClimaxing;
        b.isAfterglow = a.isAfterglow;
        Vector3 eye{}, fwd{}, up{}, hip{};
        if (g_skelMgr.getActorFacePoseWorld(a.ped, eye, fwd, up, &hip)) {
            b.valid   = true;
            b.eyePos  = {eye.x, eye.y, eye.z};
            b.faceFwd = {fwd.x, fwd.y, fwd.z};
            b.faceUp  = {up.x, up.y, up.z};
            b.hipPos  = {hip.x, hip.y, hip.z};
        } else if (nat::doesEntityExist(a.ped)) {
            const Vector3 p = nat::getEntityCoords(a.ped);
            const float h   = nat::getEntityHeading(a.ped) * FreeCam::kDeg2Rad;
            b.valid   = true;
            b.eyePos  = {p.x, p.y, p.z + 0.62f};
            b.faceFwd = {-std::sin(h), std::cos(h), 0.0f};
            b.faceUp  = {0.0f, 0.0f, 1.0f};
            b.hipPos  = {p.x, p.y, p.z};
        }
    }
    return ctx;
}

static bool             g_savedWaypointActive = false;
static Vector3          g_savedWaypointPos{};
static std::vector<int> g_hiddenWorldBlips;

// SEH-guarded read of GTA VI 1.0.2.1 Global Blip Pool (RVA 0x07BC6828) for nearby active blip handles.
static void collectNearbyWorldBlipHandlesSeh(uintptr_t gameBase, const Vector3& center,
                                             float maxDistSq, std::vector<int>& outHandles) {
    __try {
        const uintptr_t poolPtr = *reinterpret_cast<const uintptr_t*>(gameBase + 0x07BC6828u);
        if (!poolPtr || poolPtr < 0x10000) return;
        const uintptr_t storage  = *reinterpret_cast<const uintptr_t*>(poolPtr + 0x00);
        const uint32_t  stride   = *reinterpret_cast<const uint32_t*>(poolPtr + 0x08);
        const uint32_t  cap      = *reinterpret_cast<const uint32_t*>(poolPtr + 0x0C);
        const uintptr_t flagsPtr = *reinterpret_cast<const uintptr_t*>(poolPtr + 0x28);
        if (!storage || !flagsPtr || stride < 0x150 || stride > 0x400 || cap == 0 || cap > 16384) return;

        const uint32_t* flagsArr = reinterpret_cast<const uint32_t*>(flagsPtr);
        const uint8_t*  baseData = reinterpret_cast<const uint8_t*>(storage);

        for (uint32_t i = 0; i < cap; ++i) {
            const uint32_t fl  = flagsArr[i];
            const uint32_t gen = (fl >> 24) & 0x7Fu;
            if (gen == 0 || (fl & 0x80000000u) != 0) continue;
            const uint8_t* elem = baseData + static_cast<size_t>(i) * stride;
            if (elem[0x14A] != 0) continue;
            const float bx = *reinterpret_cast<const float*>(elem + 0xD0);
            const float by = *reinterpret_cast<const float*>(elem + 0xD4);
            const float dx = bx - center.x;
            const float dy = by - center.y;
            if ((dx * dx + dy * dy) <= maxDistSq) {
                const int handle = static_cast<int>((i << 8) | gen);
                if (handle > 0) outHandles.push_back(handle);
            }
        }
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        outHandles.clear();
    }
}

static void suppressNearbyWorldBlipsForScene(const Vector3& center) {
    if (!g_hiddenWorldBlips.empty()) return;
    if (!nativeExists(nid::BLIP_ADD_MODIFIER) || !nativeExists(nid::BLIP_REMOVE_MODIFIER)) return;
    if (!addr::g_resolution.isKnownLayout()) return;
    const uintptr_t gameBase = reinterpret_cast<uintptr_t>(getGameBase());
    if (!gameBase) return;

    std::vector<int> handles;
    handles.reserve(64);
    collectNearbyWorldBlipHandlesSeh(gameBase, center, 250.0f * 250.0f, handles);

    int hiddenCount = 0;
    for (int h : handles) {
        if (nat::blipAddModifier(h, nid::kBlipModifierHiddenHash)) {
            g_hiddenWorldBlips.push_back(h);
            ++hiddenCount;
        }
    }
    if (hiddenCount > 0) {
        logf("World blips hidden for scene: %d nearby 3D icons suppressed via blip_modifier_hidden", hiddenCount);
    }
}

static void restoreNearbyWorldBlipsAfterScene() {
    if (g_hiddenWorldBlips.empty()) return;
    int restored = 0;
    for (int h : g_hiddenWorldBlips) {
        nat::blipRemoveModifier(h, nid::kBlipModifierHiddenHash);
        ++restored;
    }
    g_hiddenWorldBlips.clear();
    logf("World blips restored after scene: %d 3D icons unhidden", restored);
}

static void suppressWaypointForScene() {
    if (g_savedWaypointActive) return;
    if (nat::isWaypointActive()) {
        g_savedWaypointPos    = nat::getActiveWaypointCoords();
        g_savedWaypointActive = true;
        nat::setWaypointOff();
        logf("Waypoint hidden for scene (saved %.1f, %.1f, %.1f)",
             g_savedWaypointPos.x, g_savedWaypointPos.y, g_savedWaypointPos.z);
    }
}

static void restoreWaypointAfterScene() {
    if (!g_savedWaypointActive) return;
    nat::setNewWaypointAtCoord(g_savedWaypointPos.x, g_savedWaypointPos.y, g_savedWaypointPos.z, 0);
    logf("Waypoint restored after scene (%.1f, %.1f, %.1f)",
         g_savedWaypointPos.x, g_savedWaypointPos.y, g_savedWaypointPos.z);
    g_savedWaypointActive = false;
}

static void stopActiveScene(bool redress) {
    if (g_freeCam.isActive()) {
        g_freeCam.disable();
        g_freeCamActive.store(false, std::memory_order_relaxed);
    }
    if (g_cineCam.isActive()) {
        g_cineCam.stop();
        g_cineCamActive.store(false, std::memory_order_relaxed);
    }
    g_skelMgr.clearPovHideHead();
    hair_fix::setPovHideHairSkelObj(0);
    if (g_sceneZoomCam.isActive()) {
        g_sceneZoomCam.disable();
    }
    hooks::kb_filter::setWheelCapture(false);
    hooks::kb_filter::consumeWheelDelta();
    if (g_thread.isActive()) {
        g_thread.stop(redress);
    }
    restoreHiddenPlayer(true);
    restoreHiddenSceneNpcs();
    restoreWaypointAfterScene();
    restoreNearbyWorldBlipsAfterScene();
    nat::hidePedWeaponForCutscene(nat::playerPedId(), false);
    nat::setScriptedSceneMode(false);
    g_scriptedSceneCamMode = false;
    g_photoMode.resetOnSceneEnd();
    g_lighting.resetOnSceneEnd();
    g_photoFrozen.store(false, std::memory_order_relaxed);
    g_skelMgr.setAllActorsPaused(false);
    g_skelMgr.clearAll();
    g_facial.clearAll();
    g_exprDirector.clearAll();
    g_audio.stopAll();
    g_phys.onSceneEnded(redress);
    g_ui.setHeadMarker({});
    g_sceneActive.store(false, std::memory_order_relaxed);
    setSceneActiveEnv(false);
    g_ui.closeMenuOnSceneEnd();
    syncKbFilterMode();
    g_viewDirty = true;
}

static void publishUiViewState();

static bool startSceneWithPeds(std::vector<Ped> peds, const SceneNode* explicitNode, bool preserveSlotOrder = false) {
    if (!g_engineReady) {
        setBanner(i18n::tr(i18n::Str::MsgEngineRequired), 4500ULL, true);
        return false;
    }
    if (g_graph.playableSceneCount() == 0) {
        setBanner(i18n::tr(i18n::Str::MsgNoScenesLoaded), 4500ULL, true);
        return false;
    }
    if (!ensurePoseHookReady()) {
        setBanner(i18n::tr(i18n::Str::MsgPoseHookErr), 4500ULL, true);
        return false;
    }

    // Strict adult-only filter on every ped
    for (const Ped& p : peds) {
        if (!safety::isAdultLivingHumanPed(p)) {
            setBanner(i18n::tr(i18n::Str::MsgAdultOnlyBlocked), 3500ULL, true);
            return false;
        }
    }

    // Order MF 2P scenes with Male in slot 0 and Female in slot 1 unless explicit scene slot ordering was matched
    if (!preserveSlotOrder && peds.size() == 2) {
        const bool p0Male = !vicepeds::isPedFemaleSmart(peds[0]);
        const bool p1Male = !vicepeds::isPedFemaleSmart(peds[1]);
        if (!p0Male && p1Male) {
            std::swap(peds[0], peds[1]);
        }
    }

    // Auto-clear stale furniture selection if player moved far away or entity despawned
    if (g_hasSelectedFurniture && g_selectedFurniture.valid) {
        const Vector3 leadPos = nat::getEntityCoords(peds[0]);
        const float dx = leadPos.x - g_selectedFurniture.pos.x;
        const float dy = leadPos.y - g_selectedFurniture.pos.y;
        const float dz = leadPos.z - g_selectedFurniture.pos.z;
        const bool entGone = g_selectedFurniture.entity.valid() &&
                             !nat::doesEntityExist(g_selectedFurniture.entity);
        if (entGone || (dx * dx + dy * dy + dz * dz) > 100.0f) {
            g_hasSelectedFurniture = false;
            g_selectedFurniture    = FurnitureSpot{};
        }
    }

    FurnitureSpot autoFurnSpot{};
    const FurnitureSpot* furnPtr = (g_hasSelectedFurniture && g_selectedFurniture.valid)
                                       ? &g_selectedFurniture
                                       : nullptr;
    if (!furnPtr && g_cfg.autoUseFurniture) {
        const auto nearbyFurn = FurnitureScanner::scanNearby(peds[0], g_cfg.furnitureSearchRadius);
        for (const FurnitureSpot& fs : nearbyFurn) {
            if (fs.valid && fs.type != "none") {
                autoFurnSpot = fs;
                furnPtr      = &autoFurnSpot;
                break;
            }
        }
    }
    const std::string furnType = furnPtr ? furnPtr->type : "";

    const SceneNode* startNode = explicitNode;
    if (!startNode || !startNode->hasAnimation || startNode->actorCount() != static_cast<int>(peds.size())) {
        startNode = pickBestStartNode(peds, furnType);
    }
    if (!startNode) {
        setBanner(i18n::tr(i18n::Str::MsgNoCompatScene), 3500ULL, true);
        return false;
    }

    if (g_thread.isActive()) {
        stopActiveScene(false);
    }

    const bool ok = g_thread.start(peds, furnPtr, startNode, g_graph, g_alignDB, makeThreadCallbacks());
    if (!ok) {
        return false;
    }

    g_sceneActive.store(true, std::memory_order_relaxed);
    if (!g_scriptedSceneCamMode) {
        nat::setScriptedSceneMode(true);
        g_scriptedSceneCamMode = true;
    }
    suppressWaypointForScene();
    suppressNearbyWorldBlipsForScene(g_thread.anchorPos());

    if (g_cfg.enableAutoModeDefault && !g_thread.isAutoMode()) {
        g_thread.toggleAutoMode();
    }
    if (g_cfg.freeCamAutoOnStart) {
        if (g_sceneZoomCam.isActive()) {
            g_sceneZoomCam.disable();
        }
        g_freeCam.setSpeed(g_cfg.freeCamSpeed);
        g_freeCam.setFov(g_cfg.freeCamFov);
        if (g_freeCam.enable(g_thread.anchorPos(), g_thread.anchorHeadingRad())) {
            g_freeCam.setOrbit(g_cfg.freeCamStartOrbit);
            g_freeCamActive.store(true, std::memory_order_relaxed);
        }
    } else if (g_cfg.cinematicAutoOnStart) {
        if (g_sceneZoomCam.isActive()) {
            g_sceneZoomCam.disable();
        }
        g_freeCam.ensureRotationUnits();
        g_cineCam.applyConfig(g_cfg);
        if (g_cineCam.startDirector(buildCineShotContext(), g_freeCam.rotIsDegrees())) {
            g_cineCamActive.store(true, std::memory_order_relaxed);
        }
    } else {
        // Default on scene start: First-Person POV on Actor 0 (POV 1)
        if (g_sceneZoomCam.isActive()) {
            g_sceneZoomCam.disable();
        }
        g_freeCam.ensureRotationUnits();
        g_cineCam.applyConfig(g_cfg);
        if (g_cineCam.startPOV(0, buildCineShotContext(), g_freeCam.rotIsDegrees())) {
            g_cineCamActive.store(true, std::memory_order_relaxed);
            const auto& actors = g_thread.actors();
            if (!actors.empty()) {
                g_skelMgr.setPovHideHeadPed(actors[0].ped);
                hair_fix::setPovHideHairSkelObj(g_skelMgr.getActorSkelObj(actors[0].ped));
            }
        }
    }

    // Publish fresh scene navs/autoMode state immediately so UiOverlay transitions to SCENE_MENU
    // (when Auto-Mode is OFF) before syncKbFilterMode() updates the IAT keyboard filter.
    publishUiViewState();
    syncKbFilterMode();
    g_viewDirty = false;
    logf("Scene started: id='%s' actors=%zu furn='%s'",
         startNode->id.c_str(), peds.size(), furnType.c_str());
    return true;
}

static bool start1PSolo(const SceneNode* explicitNode = nullptr) {
    const Ped player = nat::playerPedId();
    if (!safety::isAdultLivingHumanPed(player)) {
        setBanner(i18n::tr(i18n::Str::MsgPlayerNotReady), 3000ULL, true);
        return false;
    }
    return startSceneWithPeds({player}, explicitNode, false);
}

// Multi-actor launcher supporting 1P through skel::kMaxActors (8P).
// Matches player + nearest valid adult NPCs within radius to scene actors' intendedSex
// with graceful fallback to nearest remaining adult NPCs when exact gender mix isn't present.
static bool startMultiActorScene(int actorCount, const SceneNode* explicitNode = nullptr, float radius = 12.0f) {
    if (actorCount < 1 || actorCount > skel::kMaxActors) {
        char msg[128];
        std::snprintf(msg, sizeof(msg), i18n::tr(i18n::Str::MsgUnsupportedActorsFmt),
                      actorCount, skel::kMaxActors);
        setBanner(msg, 3500ULL, true);
        return false;
    }
    if (actorCount == 1) {
        return start1PSolo(explicitNode);
    }

    const Ped player = nat::playerPedId();
    if (!safety::isAdultLivingHumanPed(player)) {
        setBanner(i18n::tr(i18n::Str::MsgPlayerNotReady), 3000ULL, true);
        return false;
    }

    const auto candidates = gatherNearbyAdultNpcs(radius);
    g_nearbyAdultNpcCount = static_cast<int>(candidates.size());
    if (!candidates.empty()) {
        g_hasNearestNpc    = true;
        g_nearestNpc       = candidates[0].ped;
        g_nearestNpcDist   = candidates[0].dist;
        g_nearestNpcFemale = candidates[0].isFemale;
    }

    const int neededNpcs = actorCount - 1;
    if (static_cast<int>(candidates.size()) < neededNpcs) {
        const int missing = neededNpcs - static_cast<int>(candidates.size());
        char msg[160];
        const i18n::Lang lang = i18n::getLang();
        if (lang == i18n::Lang::KO || lang == i18n::Lang::JA ||
            lang == i18n::Lang::ZH_CN || lang == i18n::Lang::ZH_TW) {
            std::snprintf(msg, sizeof(msg), i18n::tr(i18n::Str::MsgNeedMoreNpcsFmt),
                          actorCount, radius, missing);
        } else {
            std::snprintf(msg, sizeof(msg), i18n::tr(i18n::Str::MsgNeedMoreNpcsFmt),
                          missing, radius, actorCount);
        }
        setBanner(msg, 3800ULL, true);
        return false;
    }

    // Smart slot assignment by intendedSex when launching an explicit scene
    if (explicitNode && explicitNode->actorCount() == actorCount) {
        std::vector<Ped>  assigned(static_cast<size_t>(actorCount));
        std::vector<bool> slotFilled(static_cast<size_t>(actorCount), false);
        std::vector<bool> candUsed(candidates.size(), false);

        const std::string playerSex = vicepeds::isPedFemaleSmart(player) ? "female" : "male";

        // 1. Place player in the first slot matching player's sex, else first unspecified slot, else slot 0
        int playerSlot = -1;
        for (int s = 0; s < actorCount; ++s) {
            if (explicitNode->actors[static_cast<size_t>(s)].intendedSex == playerSex) {
                playerSlot = s;
                break;
            }
        }
        if (playerSlot < 0) {
            for (int s = 0; s < actorCount; ++s) {
                if (explicitNode->actors[static_cast<size_t>(s)].intendedSex.empty()) {
                    playerSlot = s;
                    break;
                }
            }
        }
        if (playerSlot < 0) playerSlot = 0;
        assigned[static_cast<size_t>(playerSlot)]   = player;
        slotFilled[static_cast<size_t>(playerSlot)] = true;

        // 2. Fill remaining slots that specify intendedSex with the nearest matching-sex NPC
        for (int s = 0; s < actorCount; ++s) {
            if (slotFilled[static_cast<size_t>(s)]) continue;
            const std::string& want = explicitNode->actors[static_cast<size_t>(s)].intendedSex;
            if (want.empty()) continue;
            for (size_t c = 0; c < candidates.size(); ++c) {
                if (candUsed[c]) continue;
                const char* cSex = candidates[c].isFemale ? "female" : "male";
                if (want == cSex) {
                    assigned[static_cast<size_t>(s)]   = candidates[c].ped;
                    slotFilled[static_cast<size_t>(s)] = true;
                    candUsed[c]                        = true;
                    break;
                }
            }
        }

        // 3. Fallback: fill any remaining slots with the closest unused adult NPCs
        for (int s = 0; s < actorCount; ++s) {
            if (slotFilled[static_cast<size_t>(s)]) continue;
            for (size_t c = 0; c < candidates.size(); ++c) {
                if (candUsed[c]) continue;
                assigned[static_cast<size_t>(s)]   = candidates[c].ped;
                slotFilled[static_cast<size_t>(s)] = true;
                candUsed[c]                        = true;
                break;
            }
        }

        return startSceneWithPeds(std::move(assigned), explicitNode, true);
    }

    // Generic multi-actor start (no explicit node): take player + nearest (actorCount-1) NPCs,
    // ordered Male-first to match OStim MF / MMF / MFF conventions.
    std::vector<Ped> peds;
    peds.reserve(static_cast<size_t>(actorCount));
    peds.push_back(player);
    for (int i = 0; i < neededNpcs; ++i) {
        peds.push_back(candidates[static_cast<size_t>(i)].ped);
    }
    std::stable_sort(peds.begin(), peds.end(), [](const Ped& a, const Ped& b) {
        const bool aMale = !vicepeds::isPedFemaleSmart(a);
        const bool bMale = !vicepeds::isPedFemaleSmart(b);
        return aMale && !bMale;
    });
    return startSceneWithPeds(std::move(peds), nullptr, true);
}

static bool start2PNearest(const SceneNode* explicitNode = nullptr) {
    return startMultiActorScene(2, explicitNode, g_cfg.npcSearchRadius);
}

static void togglePhotoModeFreeze() {
    if (!g_thread.isActive()) return;
    const bool ru = (i18n::getLang() == i18n::Lang::RU);
    if (!g_photoMode.isFrozen()) {
        // Remember current camera so exiting Freeze-Frame restores it seamlessly
        if (g_freeCam.isActive()) {
            g_photoMode.rememberPrevCam(PhotoMode::PrevCamKind::FreeCam, 0);
        } else if (g_cineCam.isActive()) {
            const auto kind = (g_cineCam.mode() == CineMode::FirstPersonPOV)
                                  ? PhotoMode::PrevCamKind::Pov
                                  : PhotoMode::PrevCamKind::Director;
            g_photoMode.rememberPrevCam(kind, g_cineCam.povActorIdx());
        } else {
            g_photoMode.rememberPrevCam(PhotoMode::PrevCamKind::None, 0);
        }

        // Freeze scene animation + soft-tissue physics without freezing engine or camera
        g_thread.setPaused(true);
        g_skelMgr.setAllActorsPaused(true);
        g_photoMode.setFrozen(true);
        g_photoFrozen.store(true, std::memory_order_relaxed);

        // Inherit exact live camera pose/FOV/roll into FreeCam with zero jump
        if (!g_freeCam.isActive()) {
            g_freeCam.ensureRotationUnits();
            const Vector3 camPos = nat::getFinalRenderedCamCoord();
            const Vector3 camRot = nat::getFinalRenderedCamRot(2);
            const float   camFov = nat::getFinalRenderedCamFov();
            const float   k      = g_freeCam.rotIsDegrees() ? FreeCam::kDeg2Rad : 1.0f;

            if (g_cineCam.isActive()) {
                g_cineCam.stop();
                g_cineCamActive.store(false, std::memory_order_relaxed);
            }
            g_skelMgr.clearPovHideHead();
            hair_fix::setPovHideHairSkelObj(0);
            if (g_sceneZoomCam.isActive()) {
                g_sceneZoomCam.disable();
            }
            g_freeCam.setSpeed(g_cfg.freeCamSpeed);
            if (g_freeCam.enableFromPose(camPos, camRot.z * k, camRot.x * k, camRot.y * k,
                                         camFov, g_thread.anchorPos())) {
                g_freeCamActive.store(true, std::memory_order_relaxed);
            }
        }
        setBanner(ru ? "Фоторежим: Стоп-кадр (, / . — шаг, N / M — крен, 0 — сброс)"
                     : "PhotoMode: Frozen (, / . step, N / M roll, 0 reset)",
                  3200ULL, false);
    } else {
        g_thread.setPaused(false);
        g_skelMgr.setAllActorsPaused(false);
        g_photoMode.setFrozen(false);
        g_photoFrozen.store(false, std::memory_order_relaxed);

        const auto prev = g_photoMode.prevCamKind();
        if (prev == PhotoMode::PrevCamKind::None) {
            if (g_freeCam.isActive()) {
                g_freeCam.disable();
                g_freeCamActive.store(false, std::memory_order_relaxed);
            }
        } else if (prev == PhotoMode::PrevCamKind::Director) {
            if (g_freeCam.isActive()) {
                g_freeCam.disable();
                g_freeCamActive.store(false, std::memory_order_relaxed);
            }
            g_freeCam.ensureRotationUnits();
            if (g_cineCam.startDirector(buildCineShotContext(), g_freeCam.rotIsDegrees())) {
                g_cineCamActive.store(true, std::memory_order_relaxed);
            }
        } else if (prev == PhotoMode::PrevCamKind::Pov) {
            if (g_freeCam.isActive()) {
                g_freeCam.disable();
                g_freeCamActive.store(false, std::memory_order_relaxed);
            }
            g_freeCam.ensureRotationUnits();
            if (g_cineCam.startPOV(g_photoMode.prevPovActor(), buildCineShotContext(), g_freeCam.rotIsDegrees())) {
                g_cineCamActive.store(true, std::memory_order_relaxed);
            }
        }
        setBanner(ru ? "Воспроизведение продолжено" : "Playback resumed", 2000ULL, false);
    }
    syncKbFilterMode();
    g_viewDirty = true;
}

static void applyAllConfigToEngines() {
    i18n::applyConfigLanguage(g_cfg.language);
    g_keys.loadFrom(g_cfg);
    g_thread.applyConfig(g_cfg);
    g_skelMgr.setTransitionBlendSec(g_cfg.transitionBlendSec);
    g_audio.setMuted(!g_cfg.enableAudio);
    g_audio.setVolume(g_cfg.audioVolume);
    g_audio.setMoanVolume(g_cfg.moanVolume);
    g_audio.setSfxVolume(g_cfg.sfxVolume);
    g_audio.setVoicePackFemale(g_cfg.voicePackFemale);
    g_audio.setVoicePackMale(g_cfg.voicePackMale);
    g_facial.setIntensity(g_cfg.facialIntensity);
    g_facial.setLipSyncConfig(g_cfg.enableAudioLipSync, g_cfg.lipSyncStrength);
    face_driver::setEnabled(g_cfg.enableFacial && g_cfg.useNativeMood && g_exprHookOk);
    g_freeCam.setSpeed(g_cfg.freeCamSpeed);
    g_freeCam.setFov(g_cfg.freeCamFov);
    g_cineCam.applyConfig(g_cfg);
    g_lighting.applyConfig(g_cfg);
    g_photoMode.applyConfig(g_cfg);
    skel::g_enablePenetrationAim.store(g_cfg.enablePenetrationAim, std::memory_order_relaxed);
    skel::g_enableContactIK.store(g_cfg.enableContactIK, std::memory_order_relaxed);
    skel::g_useContactTracks.store(g_cfg.useContactTracks, std::memory_order_relaxed);
    skel::g_enableHeadIK.store(g_cfg.enableHeadIK, std::memory_order_relaxed);
    skel::g_enableLegIK.store(g_cfg.enableLegIK, std::memory_order_relaxed);
    skel::g_enableBodyPhysics.store(g_cfg.enableBodyPhysics, std::memory_order_relaxed);
    skel::g_bodyPhysicsStrength.store(std::clamp(g_cfg.bodyPhysicsStrength, 0.0f, 2.0f), std::memory_order_relaxed);
    skel::g_enableBreathingAndSpasms.store(g_cfg.enableBreathingAndSpasms, std::memory_order_relaxed);
    ppa::g_enabled.store(g_cfg.enablePPA, std::memory_order_relaxed);
    ppa::g_strength.store(std::clamp(g_cfg.ppaStrength, 0.0f, 2.0f), std::memory_order_relaxed);
    g_phys.applyConfig(g_cfg);
    hair_fix::g_enabled.store(false, std::memory_order_relaxed);
    g_gamepadEnabledAtomic.store(g_cfg.gamepadEnabled, std::memory_order_relaxed);
}

// Resolves an index from the Actors Menu Saved Characters list (user-saved entries in g_savedChars only).
static const SavedCharacter* resolveSelectableChar(int idx, SavedCharacter& /*scratch*/) {
    if (idx < 0) return nullptr;
    return g_savedChars.get(static_cast<size_t>(idx));
}

// Computes horizontal camera-relative right/forward unit vectors so whole-scene movement
// ("Left/Right", "Forward/Back") always matches what the user sees on screen in every camera mode.
static void getActiveCamHorizontalBasis(float& outRightX, float& outRightY,
                                        float& outFwdX,   float& outFwdY) {
    constexpr float kDegToRad = 3.14159265358979323846f / 180.0f;
    float yaw = 0.0f;
    bool  haveYaw = false;

    if (g_freeCam.isActive()) {
        yaw = g_freeCam.getCamYawRad();
        haveYaw = std::isfinite(yaw);
    } else if (g_cineCam.isActive()) {
        const auto& cp = g_cineCam.currentPose();
        if (cp.hasBasis) {
            const float hx  = cp.camFwd.x;
            const float hy  = cp.camFwd.y;
            const float len = std::sqrt(hx * hx + hy * hy);
            if (std::isfinite(len) && len > 1e-3f) {
                outFwdX   = hx / len;
                outFwdY   = hy / len;
                outRightX =  outFwdY;
                outRightY = -outFwdX;
                return;
            }
        }
        yaw = cp.yawRad;
        haveYaw = std::isfinite(yaw);
    } else {
        g_freeCam.ensureRotationUnits();
        const Vector3 gpRot = nat::getGameplayCamRot(2);
        if (std::isfinite(gpRot.z)) {
            yaw = g_freeCam.rotIsDegrees() ? (gpRot.z * kDegToRad) : gpRot.z;
            haveYaw = true;
        }
    }

    if (!haveYaw) {
        yaw = g_thread.isActive() ? g_thread.anchorHeadingRad() : 0.0f;
        if (!std::isfinite(yaw)) yaw = 0.0f;
    }
    const float sy = std::sin(yaw);
    const float cy = std::cos(yaw);
    outFwdX   = -sy;
    outFwdY   =  cy;
    outRightX =  cy;
    outRightY =  sy;
}

// ============================================================================
//  UiCommand Dispatcher (runs exclusively on scriptMain fiber)
// ============================================================================
// ============================================================================
//  Sequence packs (ostim_sequence.h)
// ============================================================================
struct SeqHost {
    bool change(const std::string& id) {
        const SceneNode* n = g_graph.findNode(id);
        return n != nullptr && g_thread.changeNode(n);
    }
    void setSpeed(int idx) {
        if (idx >= 0) g_thread.setSpeed(std::clamp(idx, 0, std::max(0, g_thread.speedCount() - 1)));
    }
    void setExcitement(int actorIdx, float pct) {
        g_thread.setActorExcitement(actorIdx, pct);
    }
    void onEvent(const seq::StepEvent& ev) {
        if (!g_thread.isActive()) return;
        const auto& acts = g_thread.actors();
        switch (ev.kind) {
            case seq::EventKind::Climax: {
                if (ev.flag) g_thread.triggerPullout(/*allowIdleFallback=*/false);
                const int aIdx = (ev.actor >= 0 && ev.actor < static_cast<int>(acts.size())) ? ev.actor : 0;
                g_thread.triggerClimax(aIdx);
                break;
            }
            case seq::EventKind::SwapRoles:
                if (g_thread.actorCount() >= 2) g_thread.swapActors(ev.value < 0 ? -1 : 1);
                break;
            case seq::EventKind::ToggleUndress:
                g_manualUndressOverride = true;
                g_thread.toggleAllUndress();
                g_manualUndressOverride = false;
                break;
            case seq::EventKind::ClothSlot:
                if (ev.actor >= 0 && ev.actor < static_cast<int>(acts.size()) &&
                    ev.zone >= 0 && ev.zone < vsu::kClothSlotCount) {
                    const auto& act = acts[static_cast<size_t>(ev.actor)];
                    setPedClothSlotStripped(act.ped, static_cast<vsu::ClothSlot>(ev.zone), ev.flag,
                                            g_cfg.applyAnatomy, &act.femaleApp, &act.maleApp);
                    uint16_t aWorn = 0, aStrip = 0;
                    queryPedSlotMasks(act.ped, aWorn, aStrip);
                    g_thread.syncActorManualUndress(ev.actor, aWorn, aStrip);
                }
                break;
            case seq::EventKind::UndressMask:
                if (ev.actor >= 0 && ev.actor < static_cast<int>(acts.size())) {
                    const auto& act = acts[static_cast<size_t>(ev.actor)];
                    applyPedUndressMask(act.ped, static_cast<uint16_t>(ev.value & 0xFFFF),
                                        g_cfg.applyAnatomy, &act.femaleApp, &act.maleApp);
                    uint16_t aWorn = 0, aStrip = 0;
                    queryPedSlotMasks(act.ped, aWorn, aStrip);
                    g_thread.syncActorManualUndress(ev.actor, aWorn, aStrip);
                }
                break;
            case seq::EventKind::FluidApply:
                if (g_cfg.enableCumDecals &&
                    ev.actor >= 0 && ev.actor < static_cast<int>(acts.size()) &&
                    ev.zone >= 0 && ev.zone < static_cast<int>(phys::CumZone::COUNT)) {
                    static constexpr int kHits[3] = {2, 4, 8};
                    g_phys.applyManualMarks(acts[static_cast<size_t>(ev.actor)].ped, ev.actor,
                                            static_cast<phys::CumZone>(ev.zone),
                                            kHits[std::clamp(ev.value, 0, 2)]);
                }
                break;
            case seq::EventKind::FluidClear:
                if (ev.actor < 0) {
                    for (const auto& a : acts) g_phys.clearManualPed(a.ped);
                    g_phys.clearManualGround();
                } else if (ev.actor < static_cast<int>(acts.size())) {
                    const Ped target = acts[static_cast<size_t>(ev.actor)].ped;
                    if (ev.zone < 0) g_phys.clearManualPed(target);
                    else if (ev.zone < static_cast<int>(phys::CumZone::COUNT))
                        g_phys.clearManualZone(target, static_cast<phys::CumZone>(ev.zone));
                }
                break;
            case seq::EventKind::CleanActors:
                for (size_t i = 0; i < acts.size(); ++i) {
                    g_phys.cleanPed(acts[i].ped, /*resetInflation=*/true);
                    skel::requestSoftMorphRecapture(static_cast<int>(i), 300ULL);
                }
                g_phys.cleanAllTracked(/*resetInflation=*/true);
                break;
            case seq::EventKind::FacialExpr:
                if (ev.actor < 0) {
                    g_photoMode.clearAllExprOverrides();
                } else if (ev.value >= 0 && ev.value < static_cast<int>(photo_math::ManualExprPreset::COUNT)) {
                    g_photoMode.setActorExpr(ev.actor, static_cast<photo_math::ManualExprPreset>(ev.value));
                }
                break;
        }
        g_viewDirty = true;
    }
    std::string currentId() const { return g_thread.currentNode() ? g_thread.currentNode()->id : std::string(); }
    float       clipSec() const { return g_thread.sceneClipRealSec(); }
    int         climaxTotal() const { return g_thread.totalClimaxCount(); }
    bool        climaxing() const { return g_thread.anyClimaxing(); }
};

static bool seqRu() { return i18n::getLang() == i18n::Lang::RU; }

static void stopSequence() {
    g_seqPlayer.stop();
    g_seqPlayingIdx = -1;
}

static ui::SequenceEntryView buildSequenceEntryView(const seq::Sequence& s, bool forceEditable = false) {
    ui::SequenceEntryView e{};
    e.name       = s.name;
    e.pack       = s.pack;
    e.furniture  = s.furniture;
    e.actorCount = s.actorCount;
    e.steps      = static_cast<int>(s.steps.size());
    e.playable   = s.playable;
    e.totalSec   = static_cast<int>(std::lround(s.totalSec));
    e.loop       = s.loop;
    e.editable   = forceEditable || (!s.path.empty() && !s.multiInFile);
    e.stepViews.reserve(s.steps.size());
    for (const seq::Step& st : s.steps) {
        ui::SequenceStepView sv{};
        const SceneNode* n = g_graph.findNode(st.sceneId);
        sv.sceneName   = (n && !n->displayName.empty()) ? n->displayName : st.sceneId;
        sv.durationSec = st.durationSec;
        sv.speed       = st.speed;
        sv.untilClimax = st.untilClimax;
        sv.eventCount  = static_cast<int>(st.events.size());
        sv.playable    = st.playable;
        for (const seq::StepEvent& ev : st.events) {
            if (ev.kind == seq::EventKind::Climax) { sv.hasClimaxEv = true; break; }
        }
        e.eventCount += sv.eventCount;
        e.stepViews.push_back(std::move(sv));
    }
    return e;
}

static void rebuildSequenceViews() {
    auto views = std::make_shared<std::vector<ui::SequenceEntryView>>();
    views->reserve(g_sequences.size());
    for (const seq::Sequence& s : g_sequences) {
        views->push_back(buildSequenceEntryView(s, false));
    }
    g_seqViews = views;
}

static void resolveSingleSequence(seq::Sequence& s) {
    seq::resolve(s, [](const std::string& id) {
        seq::SceneInfo i{};
        if (const SceneNode* n = g_graph.findNode(id); n != nullptr && n->hasAnimation) {
            i.found      = true;
            i.actorCount = n->actorCount();
            i.clipSec    = n->lengthSec;
            i.furniture  = strutil::canonicalFurniture(n->furnitureType);
        }
        return i;
    });
}

static void rebuildSequenceDraftView() {
    resolveSingleSequence(g_seqDraft);
    g_seqDraftView = buildSequenceEntryView(g_seqDraft, true);
}

static seq::Sequence* resolveEditableSequenceTarget(int idx) {
    if (idx == ui::kSeqEditDraft) return &g_seqDraft;
    if (idx < 0 || idx >= static_cast<int>(g_sequences.size())) return nullptr;
    seq::Sequence& s = g_sequences[static_cast<size_t>(idx)];
    if (s.path.empty() || s.multiInFile) return nullptr;
    return &s;
}

static void commitEditableSequenceTarget(int idx, seq::Sequence& s) {
    if (idx == ui::kSeqEditDraft) {
        rebuildSequenceDraftView();
    } else {
        resolveSingleSequence(s);
        seq::saveSequence(s);
        rebuildSequenceViews();
    }
}

static void reloadSequences() {
    std::vector<std::string> bad;
    std::vector<seq::Sequence> all = g_seqDir.empty() ? std::vector<seq::Sequence>{} : seq::loadAll(g_seqDir, &bad);
    for (const std::string& f : bad) logf("Sequences: %s is not valid JSON, skipped", f.c_str());
    size_t hidden = 0;
    std::vector<seq::Sequence> keep;
    for (seq::Sequence& s : all) {
        resolveSingleSequence(s);
        // The base game data ships about 40 dialogue sequences whose scenes are usually not installed: hide those
        if (s.playable == 0 && s.pack.empty()) { ++hidden; continue; }
        keep.push_back(std::move(s));
    }
    std::stable_sort(keep.begin(), keep.end(), [](const seq::Sequence& a, const seq::Sequence& b) {
        const bool pa = !a.pack.empty(), pb = !b.pack.empty();
        if (pa != pb) return pa;  // packs and recordings before the loose files of the base data
        if (a.pack != b.pack) return a.pack < b.pack;
        return strutil::toLower(a.name) < strutil::toLower(b.name);
    });
    // Keep the running sequence marked in the new list (-1 if its file was removed)
    if (g_seqPlayingIdx >= 0) {
        g_seqPlayingIdx = -1;
        for (size_t i = 0; i < keep.size(); ++i) {
            if (keep[i].path == g_seqPlayer.sequence().path && keep[i].name == g_seqPlayer.sequence().name) {
                g_seqPlayingIdx = static_cast<int>(i);
                break;
            }
        }
    }
    g_sequences = std::move(keep);
    rebuildSequenceViews();
    logf("Sequences: %zu ready, %zu hidden (scenes not installed), %zu unreadable", g_sequences.size(), hidden, bad.size());
}

static void playSequence(int idx) {
    if (idx < 0 || idx >= static_cast<int>(g_sequences.size())) return;
    const seq::Sequence s = g_sequences[static_cast<size_t>(idx)];
    if (s.playable <= 0) return;
    if (g_thread.isActive()) {
        if (g_thread.actorCount() != s.actorCount) {
            setBanner(seqRu() ? "Нужно актёров: " + std::to_string(s.actorCount)
                              : "This sequence needs " + std::to_string(s.actorCount) + " actors", 3500ULL, true);
            return;
        }
        if (!s.furniture.empty() && !strutil::furnitureMatches(s.furniture, g_thread.furniture().type)) {
            setBanner(seqRu() ? "Для этой последовательности нужна мебель: " + s.furniture
                              : "This sequence needs furniture: " + s.furniture, 3500ULL, true);
            return;
        }
    } else {
        const SceneNode* first = nullptr;
        for (const seq::Step& st : s.steps) {
            if (st.playable) { first = g_graph.findNode(st.sceneId); break; }
        }
        if (first == nullptr || !startMultiActorScene(first->actorCount(), first, g_cfg.npcSearchRadius) ||
            !g_thread.isActive()) return;  // startMultiActorScene has shown the reason
    }
    if (g_thread.isAutoMode()) g_thread.toggleAutoMode();  // both would change poses
    SeqHost h;
    if (!g_seqPlayer.start(s, h)) {
        stopSequence();
        setBanner(seqRu() ? "Не удалось запустить последовательность" : "Could not start this sequence", 3500ULL, true);
        return;
    }
    g_seqPlayingIdx = idx;
    std::string msg = (seqRu() ? "Последовательность: " : "Sequence: ") + s.name;
    const int missing = static_cast<int>(s.steps.size()) - s.playable;
    if (missing > 0) msg += (seqRu() ? "  (пропущено шагов: " : "  (steps skipped: ") + std::to_string(missing) + ")";
    setBanner(msg, 3000ULL, missing > 0);
}

// The player picked another pose or switched Auto-Mode on: do not pull them back to the sequence. (A pullout does not
// pause it: that is how a step with "until": "climax" ends.)
static void pauseSequenceForUser() {
    if (!g_seqPlayer.active() || g_seqPlayer.paused()) return;
    g_seqPlayer.pause();
    setBanner(seqRu() ? "Последовательность на паузе" : "Sequence paused. Resume it in the Sequences menu", 3000ULL, false);
}

static void finishRecording() {
    const std::vector<seq::Step> steps = g_seqRecorder.finish();
    const float trimmedSec = g_seqRecorder.lastTrimmedSec();
    if (steps.empty()) {
        setBanner(seqRu() ? "Записывать нечего (нет смен поз или воспроизведения)"
                          : "Nothing was recorded (no pose changes or playback)",
                  2800ULL, true);
        return;
    }
    const std::time_t now = std::time(nullptr);
    std::tm t{};
#if defined(OSTIM_PENGVIN)
    localtime_r(&now, &t);
#else
    localtime_s(&t, &now);
#endif
    char name[64];
    std::snprintf(name, sizeof(name), "Recorded %04d-%02d-%02d %02d-%02d-%02d", t.tm_year + 1900, t.tm_mon + 1, t.tm_mday,
                  t.tm_hour, t.tm_min, t.tm_sec);
    const std::string path = pjoin(pjoin(g_seqDir, "My Sequences"), (std::string(name) + ".json").c_str());
    const bool ok = !g_seqDir.empty() && seq::save(path, name, steps);
    logf("Sequences: recording with %zu steps (trimmed %.1fs idle) -> %s (%s)",
         steps.size(), trimmedSec, path.c_str(), ok ? "saved" : "FAILED");
    if (ok) reloadSequences();
    if (ok) {
        char msg[192];
        if (trimmedSec >= 0.3f) {
            std::snprintf(msg, sizeof(msg),
                          seqRu() ? "Сохранено: %s (%zu шаг., обрезано %.1fс пауз)"
                                  : "Saved: %s (%zu steps, trimmed %.1fs idle)",
                          name, steps.size(), trimmedSec);
        } else {
            std::snprintf(msg, sizeof(msg),
                          seqRu() ? "Сохранено: %s (%zu шаг.)"
                                  : "Saved: %s (%zu steps)",
                          name, steps.size());
        }
        setBanner(msg, 4000ULL, true);
    } else {
        setBanner(seqRu() ? "Не удалось сохранить запись" : "Could not save the recording", 4000ULL, true);
    }
}

static void tickSequences(float dtSec) {
    if (!g_thread.isActive()) {
        if (g_seqPlayer.active()) { stopSequence(); g_viewDirty = true; }
        if (g_seqRecorder.active()) { finishRecording(); g_viewDirty = true; }  // scene over: keep what was recorded
        return;
    }
    if (g_thread.isPaused()) return;  // PhotoMode freeze
    if (g_seqRecorder.active()) {
        const SceneNode* n = g_thread.currentNode();
        if (n != nullptr && !n->isTransition) g_seqRecLastScene = n->id;  // time in a transition belongs to the scene before it
        std::vector<float> excVec;
        const auto& acts = g_thread.actors();
        excVec.reserve(acts.size());
        for (const auto& a : acts) excVec.push_back(a.excitement);
        const ui::UiPanel curPanel = g_ui.currentPanel();
        const bool menuOpen        = g_ui.isMenuOpen();
        const bool inPauseMenu     = (curPanel == ui::UiPanel::SEQUENCES_MENU ||
                                      curPanel == ui::UiPanel::SEARCH_MENU ||
                                      curPanel == ui::UiPanel::SETTINGS_MENU ||
                                      curPanel == ui::UiPanel::KEYBINDS_MENU);
        const bool isIdleScene     = (n != nullptr && !n->isTransition && n->isIdle());
        g_seqRecorder.tick(dtSec, g_seqRecLastScene, g_thread.speedIndex(), excVec,
                           menuOpen, inPauseMenu, isIdleScene);
        // Detect natural (auto) climax that wasn't already recorded by manual TRIGGER_PULLOUT
        const int curClimaxTotal = g_thread.totalClimaxCount();
        if (curClimaxTotal > g_seqRecLastClimaxTotal) {
            if (!g_seqRecManualClimax) {
                const int cIdx = g_thread.climaxingActorIndex();
                g_seqRecorder.recordEvent(seq::EventKind::Climax, cIdx >= 0 ? cIdx : 0, -1, 0, /*pullout=*/false);
            }
            g_seqRecLastClimaxTotal = curClimaxTotal;
        }
        g_seqRecManualClimax = false;
    }
    if (g_seqPlayer.active()) {
        SeqHost h;
        const seq::Event ev = g_seqPlayer.tick(dtSec, h);
        if (ev != seq::Event::None) g_viewDirty = true;
        if (ev == seq::Event::Finished) {
            stopSequence();
            setBanner(seqRu() ? "Последовательность закончена" : "Sequence finished", 2500ULL, false);
        }
    }
}

static void processUiCommands() {
    std::vector<ui::UiCommand> cmds;
    g_ui.drainCommands(cmds);
    if (cmds.empty()) return;

    bool didSavedSpawnCmd = false;
    auto canBeginSavedSpawn = [&]() -> bool {
        if (didSavedSpawnCmd || g_spawnInFlight) return false;
        const ULONGLONG now = GetTickCount64();
        if (g_lastSavedSpawnMs != 0 && (now - g_lastSavedSpawnMs) < 500ULL) return false;
        didSavedSpawnCmd   = true;
        g_spawnInFlight    = true;
        g_lastSavedSpawnMs = now;
        return true;
    };
    auto endSavedSpawn = [&]() {
        g_spawnInFlight    = false;
        g_lastSavedSpawnMs = GetTickCount64();
    };

    for (const ui::UiCommand& cmd : cmds) {
        switch (cmd.type) {
            case ui::UiCommandType::START_2P_SCENE:
                start2PNearest(nullptr);
                break;

            case ui::UiCommandType::START_3P_SCENE:
                startMultiActorScene(3, nullptr, g_cfg.npcSearchRadius);
                break;

            case ui::UiCommandType::START_1P_SOLO:
                start1PSolo(nullptr);
                break;

            case ui::UiCommandType::START_CAST_PRESET: {
                if (g_thread.isActive() || cmd.intValue < 0) break;
                if (!canBeginSavedSpawn()) break;
                const SceneCastPreset* pr = g_castPresets.get(static_cast<size_t>(cmd.intValue));
                if (!pr || pr->actors.empty()) { endSavedSpawn(); break; }

                const Ped playerPed = nat::playerPedId();
                if (!nat::doesEntityExist(playerPed)) { endSavedSpawn(); break; }
                const Vector3 playerPos = nat::getEntityCoords(playerPed);
                const float   playerHdg = nat::getEntityHeading(playerPed);
                const float   playerRad = playerHdg * FreeCam::kDeg2Rad;

                std::vector<bool> sexes;
                sexes.reserve(pr->actors.size());
                for (const auto& sc : pr->actors) sexes.push_back(sc.isFemale);
                const std::string furnType = (g_hasSelectedFurniture && g_selectedFurniture.valid)
                                                 ? g_selectedFurniture.type
                                                 : "";
                const SceneNode* startNode = pickBestStartNodeBySexes(sexes, furnType);
                if (!startNode) {
                    setBanner(i18n::tr(i18n::Str::MsgNoCompatScene), 3500ULL, true);
                    endSavedSpawn();
                    break;
                }

                std::vector<Ped> peds;
                peds.reserve(pr->actors.size());
                std::vector<OStimThread::NewCastActorSpec> specs;
                specs.reserve(pr->actors.size());
                std::vector<Ped> newlySpawned;
                bool usedPlayer = false;
                bool spawnOk    = true;

                for (const SavedCharacter& sc : pr->actors) {
                    OStimThread::NewCastActorSpec sp{};
                    sp.customName          = sc.name;
                    sp.femaleApp           = sc.femaleApp;
                    sp.maleApp             = sc.maleApp;
                    sp.exprs               = sc.exprs;
                    sp.voiceVolumeOverride = sc.voiceVolumeOverride;

                    if (sc.isPlayer && !usedPlayer && safety::isAdultLivingHumanPed(playerPed)) {
                        sp.ped            = playerPed;
                        sp.spawnedByOStim = false;
                        usedPlayer        = true;
                    } else {
                        Ped newPed{};
                        if (!spawnSavedCharacter1to1(sc, playerPos, playerRad, newPed)) {
                            spawnOk = false;
                            break;
                        }
                        sp.ped            = newPed;
                        sp.spawnedByOStim = true;
                        newlySpawned.push_back(newPed);
                    }
                    peds.push_back(sp.ped);
                    specs.push_back(std::move(sp));
                }

                if (!spawnOk || !startSceneWithPeds(peds, startNode, true)) {
                    for (Ped p : newlySpawned) {
                        safeDeleteSpawnedPed(p);
                    }
                    if (!spawnOk) {
                        setBanner(i18n::tr(i18n::Str::MsgCharSpawnErr), 3200ULL, true);
                    }
                    endSavedSpawn();
                    publishUiViewState();
                    g_viewDirty = false;
                    break;
                }

                if (!usedPlayer) {
                    hidePlayerAtSceneCenter(playerPed, playerPos, playerHdg);
                }

                std::vector<OStimThread::ReplacedActorInfo> oldActors;
                g_thread.replaceAllActors(specs, nullptr, oldActors);
                for (const auto& sp : specs) {
                    refreshRecentAnatomy(sp.ped);
                }
                const bool ru = (i18n::getLang() == i18n::Lang::RU);
                char msg[160];
                std::snprintf(msg, sizeof(msg),
                              ru ? "Запущен пресет состава: %s" : "Started cast preset: %s",
                              pr->name.c_str());
                setBanner(msg, 3000ULL, true);
                endSavedSpawn();
                publishUiViewState();
                g_viewDirty = false;
                break;
            }

            case ui::UiCommandType::END_SCENE:
                stopActiveScene(g_cfg.redressOnEnd);
                break;

            case ui::UiCommandType::NAVIGATE_SCENE: {
                if (!g_thread.isActive()) break;
                pauseSequenceForUser();
                bool navigated = false;
                if (const SceneNode* navSrc = g_thread.navigationSourceNode()) {
                    const std::string want = strutil::toLower(cmd.strArg);
                    for (size_t i = 0; i < navSrc->navigations.size(); ++i) {
                        if (navSrc->navigations[i].destination == want ||
                            navSrc->navigations[i].rawDestination == want) {
                            navigated = g_thread.navigateOptionFrom(navSrc, i);
                            break;
                        }
                    }
                }
                if (!navigated) {
                    if (const SceneNode* dst = g_graph.findNode(cmd.strArg)) {
                        g_thread.navigateTo(dst);
                    }
                }
                publishUiViewState();
                g_viewDirty = false;
                break;
            }

            case ui::UiCommandType::JUMP_TO_SCENE: {
                const SceneNode* target = g_graph.findNode(cmd.strArg);
                if (!target || !target->hasAnimation) break;
                if (g_thread.isActive()) {
                    if (target->actorCount() == g_thread.actorCount()) {
                        pauseSequenceForUser();
                        g_thread.navigateTo(target);
                    } else {
                        char msg[128];
                        std::snprintf(msg, sizeof(msg), i18n::tr(i18n::Str::MsgSceneRequiresActorsFmt),
                                      target->displayName.c_str(), target->actorCount(), g_thread.actorCount());
                        setBanner(msg, 3000ULL, true);
                    }
                } else {
                    startMultiActorScene(target->actorCount(), target, g_cfg.npcSearchRadius);
                }
                publishUiViewState();
                g_viewDirty = false;
                break;
            }

            case ui::UiCommandType::SPEED_DELTA:
                if (g_thread.isActive()) {
                    if (cmd.intArg > 0) g_thread.speedUp();
                    else if (cmd.intArg < 0) g_thread.speedDown();
                    g_viewDirty = true;
                }
                break;

            case ui::UiCommandType::TOGGLE_UNDRESS:
                if (g_thread.isActive()) {
                    g_manualUndressOverride = true;
                    g_thread.toggleAllUndress();
                    g_manualUndressOverride = false;
                    if (g_seqRecorder.active()) g_seqRecorder.recordEvent(seq::EventKind::ToggleUndress);
                    for (const auto& a : g_thread.actors()) {
                        if (vicepeds::isCustomPed(a.ped)) {
                            const char* msg = (i18n::getLang() == i18n::Lang::RU)
                                                  ? "VicePeds: персонажи не раздеваются — нужна раздетая модель (.character)"
                                                  : "VicePeds: custom characters cannot be undressed — use a nude .character model";
                            setBanner(msg, 4500ULL, false);
                            break;
                        }
                    }
                    g_viewDirty = true;
                }
                break;

            case ui::UiCommandType::TOGGLE_CLOTH_SLOT: {
                if (!g_thread.isActive()) break;
                const auto& acts = g_thread.actors();
                if (cmd.intArg < 0 || cmd.intArg >= static_cast<int>(acts.size())) break;
                if (cmd.intValue < 0 || cmd.intValue >= vsu::kClothSlotCount) break;
                const auto& act = acts[static_cast<size_t>(cmd.intArg)];
                const bool ru   = (i18n::getLang() == i18n::Lang::RU);
                if (vicepeds::isCustomPed(act.ped)) {
                    setBanner(ru ? "VicePeds: персонажи не раздеваются — нужна раздетая модель (.character)"
                                 : "VicePeds: custom characters cannot be undressed — use a nude .character model",
                              4500ULL, false);
                    break;
                }
                const auto slot = static_cast<vsu::ClothSlot>(cmd.intValue);
                uint16_t wornM = 0, stripM = 0;
                queryPedSlotMasks(act.ped, wornM, stripM);
                const uint16_t bit = vsu::slotBit(slot);
                const bool currentlyWorn = (wornM & bit) != 0;
                const bool currentlyStripped = (stripM & bit) != 0;
                if (currentlyWorn) {
                    const int changed = setPedClothSlotStripped(act.ped, slot, /*strip=*/true, g_cfg.applyAnatomy,
                                                                &act.femaleApp, &act.maleApp);
                    uint16_t afterWornM = 0, afterStripM = 0;
                    queryPedSlotMasks(act.ped, afterWornM, afterStripM);
                    g_thread.syncActorManualUndress(cmd.intArg, afterWornM, afterStripM);
                    if (changed == 0 && (afterWornM & bit) != 0) {
                        setBanner(ru ? "Этот слот нельзя снять (у NPC нет базового тела под одеждой)"
                                     : "Cannot strip this slot (NPC has no bare body mesh underneath)",
                                  3000ULL, true);
                    } else if (g_seqRecorder.active()) {
                        g_seqRecorder.recordEvent(seq::EventKind::ClothSlot, cmd.intArg, cmd.intValue, 0, /*strip=*/true);
                    }
                } else if (currentlyStripped) {
                    setPedClothSlotStripped(act.ped, slot, /*strip=*/false, g_cfg.applyAnatomy,
                                            &act.femaleApp, &act.maleApp);
                    uint16_t afterWornM = 0, afterStripM = 0;
                    queryPedSlotMasks(act.ped, afterWornM, afterStripM);
                    g_thread.syncActorManualUndress(cmd.intArg, afterWornM, afterStripM);
                    if ((afterStripM & bit) != 0) {
                        setBanner(ru ? "Вещь не удалось вернуть сразу — попробуйте ещё раз"
                                     : "Piece did not re-equip yet — try toggling it once more",
                                  3000ULL, true);
                    } else if (g_seqRecorder.active()) {
                        g_seqRecorder.recordEvent(seq::EventKind::ClothSlot, cmd.intArg, cmd.intValue, 0, /*strip=*/false);
                    }
                }
                g_viewDirty = true;
                break;
            }

            case ui::UiCommandType::SEQ_PLAY:
                playSequence(cmd.intArg);
                publishUiViewState();
                g_viewDirty = false;
                break;

            case ui::UiCommandType::SEQ_PAUSE: {
                if (!g_seqPlayer.active()) break;
                if (g_seqPlayer.paused()) {
                    if (g_thread.isAutoMode()) g_thread.toggleAutoMode();
                    SeqHost h;
                    g_seqPlayer.resume(h);
                    if (!g_seqPlayer.active()) stopSequence();
                } else {
                    g_seqPlayer.pause();
                }
                g_viewDirty = true;
                break;
            }

            case ui::UiCommandType::SEQ_SKIP: {
                if (!g_seqPlayer.active()) break;
                SeqHost h;
                if (g_seqPlayer.skip(cmd.intArg, h) == seq::Event::Finished) {
                    stopSequence();
                    setBanner(seqRu() ? "Последовательность закончена" : "Sequence finished", 2500ULL, false);
                }
                g_viewDirty = true;
                break;
            }

            case ui::UiCommandType::SEQ_STOP:
                stopSequence();
                g_viewDirty = true;
                break;

            case ui::UiCommandType::SEQ_LOOP:
                g_seqPlayer.setLoop(!g_seqPlayer.loop());
                g_viewDirty = true;
                break;

            case ui::UiCommandType::SEQ_DURATION_SCALE: {
                const float next = (std::fabs(cmd.floatArg) < 1e-4f)
                                       ? 1.0f
                                       : std::round((g_seqPlayer.durationScale() + cmd.floatArg) * 4.0f) / 4.0f;
                g_seqPlayer.setDurationScale(next);
                g_viewDirty = true;
                break;
            }

            case ui::UiCommandType::SEQ_RECORD:
                if (g_seqRecorder.active()) {
                    finishRecording();
                } else if (g_thread.isActive()) {
                    g_seqRecLastScene       = g_thread.currentNode() ? g_thread.currentNode()->id : std::string();
                    g_seqRecLastClimaxTotal = g_thread.totalClimaxCount();
                    g_seqRecManualClimax    = false;
                    g_seqRecorder.start(g_seqRecLastScene, g_thread.speedIndex(), /*startArmed=*/true);
                    setBanner(seqRu() ? "Запись наготове — выберите первую позу или закройте меню (паузы обрежутся авто)"
                                      : "Recording armed — pick your first pose or close menu (idle pauses auto-trimmed)",
                              3500ULL, false);
                }
                g_viewDirty = true;
                break;

            case ui::UiCommandType::SEQ_RELOAD:
                reloadSequences();
                setBanner((seqRu() ? "Последовательностей: " : "Sequences found: ") + std::to_string(g_sequences.size()),
                          2500ULL, false);
                g_viewDirty = true;
                break;

            case ui::UiCommandType::SEQ_DELETE: {
                if (cmd.intArg < 0 || cmd.intArg >= static_cast<int>(g_sequences.size())) break;
                const seq::Sequence& s = g_sequences[static_cast<size_t>(cmd.intArg)];
                if (s.path.empty() || s.multiInFile) break;
                if (g_seqPlayingIdx == cmd.intArg) stopSequence();
                std::error_code ec;
                const bool ok = std::filesystem::remove(json_detail::utf8Path(s.path), ec);
                logf("Sequences: delete %s (%s)", s.path.c_str(), ok ? "OK" : "FAILED");
                reloadSequences();
                setBanner(ok ? (seqRu() ? "Последовательность удалена" : "Sequence deleted")
                             : (seqRu() ? "Не удалось удалить файл" : "Could not delete file"),
                          2500ULL, !ok);
                g_viewDirty = true;
                break;
            }

            case ui::UiCommandType::SEQ_EDIT_LOOP: {
                seq::Sequence* target = resolveEditableSequenceTarget(cmd.intArg);
                if (target == nullptr) break;
                target->loop = !target->loop;
                if (cmd.intArg >= 0 && g_seqPlayingIdx == cmd.intArg) g_seqPlayer.setLoop(target->loop);
                commitEditableSequenceTarget(cmd.intArg, *target);
                g_viewDirty = true;
                break;
            }

            case ui::UiCommandType::SEQ_EDIT_SCALE_ALL: {
                seq::Sequence* target = resolveEditableSequenceTarget(cmd.intArg);
                if (target == nullptr || !(cmd.floatArg > 0.1f)) break;
                for (seq::Step& st : target->steps) {
                    if (st.durationSec > 0.0f) {
                        st.durationSec = std::clamp(std::round(st.durationSec * cmd.floatArg * 10.0f) / 10.0f, 0.5f, 3600.0f);
                        for (seq::StepEvent& ev : st.events) {
                            ev.atSec = std::clamp(ev.atSec * cmd.floatArg, 0.0f, st.durationSec);
                        }
                    }
                }
                commitEditableSequenceTarget(cmd.intArg, *target);
                g_viewDirty = true;
                break;
            }

            case ui::UiCommandType::SEQ_EDIT_STEP_DUR: {
                seq::Sequence* target = resolveEditableSequenceTarget(cmd.intArg);
                if (target == nullptr || cmd.subArg < 0 || cmd.subArg >= static_cast<int>(target->steps.size())) break;
                seq::Step& st = target->steps[static_cast<size_t>(cmd.subArg)];
                const float oldDur = st.durationSec;
                float newDur = std::round((oldDur + cmd.floatArg) * 10.0f) / 10.0f;
                if (newDur < 0.0f) newDur = 0.0f;
                newDur = std::min(newDur, 3600.0f);
                st.durationSec = newDur;
                if (oldDur > 0.1f && newDur > 0.1f) {
                    const float ratio = newDur / oldDur;
                    for (seq::StepEvent& ev : st.events) {
                        ev.atSec = std::clamp(ev.atSec * ratio, 0.0f, newDur);
                    }
                }
                commitEditableSequenceTarget(cmd.intArg, *target);
                g_viewDirty = true;
                break;
            }

            case ui::UiCommandType::SEQ_EDIT_STEP_CLIMAX: {
                seq::Sequence* target = resolveEditableSequenceTarget(cmd.intArg);
                if (target == nullptr || cmd.subArg < 0 || cmd.subArg >= static_cast<int>(target->steps.size())) break;
                target->steps[static_cast<size_t>(cmd.subArg)].untilClimax =
                    !target->steps[static_cast<size_t>(cmd.subArg)].untilClimax;
                commitEditableSequenceTarget(cmd.intArg, *target);
                g_viewDirty = true;
                break;
            }

            case ui::UiCommandType::SEQ_EDIT_STEP_DEL: {
                seq::Sequence* target = resolveEditableSequenceTarget(cmd.intArg);
                if (target == nullptr || cmd.subArg < 0 || cmd.subArg >= static_cast<int>(target->steps.size())) break;
                if (cmd.intArg != ui::kSeqEditDraft && target->steps.size() <= 1) break;
                target->steps.erase(target->steps.begin() + cmd.subArg);
                commitEditableSequenceTarget(cmd.intArg, *target);
                g_viewDirty = true;
                break;
            }

            case ui::UiCommandType::SEQ_QUEUE_ADD: {
                seq::Sequence* target = resolveEditableSequenceTarget(cmd.intArg);
                const SceneNode* node = g_graph.findNode(cmd.strArg);
                if (target == nullptr || node == nullptr || !node->hasAnimation) break;

                // Validate actor count & furniture compatibility with existing steps in this sequence/queue
                if (target->actorCount > 0 && node->actorCount() != target->actorCount) {
                    char msg[128];
                    std::snprintf(msg, sizeof(msg),
                                  seqRu() ? "Очередь на %d акт. — выберите сцену на %d акт."
                                          : "Queue is %dP — pick a %dP animation",
                                  target->actorCount, target->actorCount);
                    setBanner(msg, 2600ULL, true);
                    break;
                }
                const std::string nodeFurn = strutil::canonicalFurniture(node->furnitureType);
                if (!target->furniture.empty() && !nodeFurn.empty() &&
                    !strutil::furnitureMatches(target->furniture, nodeFurn)) {
                    char msg[160];
                    std::snprintf(msg, sizeof(msg),
                                  seqRu() ? "Несовместимая мебель (нужна: %s)"
                                          : "Incompatible furniture (queue uses: %s)",
                                  target->furniture.c_str());
                    setBanner(msg, 2600ULL, true);
                    break;
                }

                std::vector<const SceneNode*> toAdd;
                if (cmd.intValue == 1 && !node->seqNext.empty()) {
                    const SceneNode* cur = node;
                    std::unordered_set<std::string> seen;
                    while (cur != nullptr && toAdd.size() < 64 && seen.insert(cur->id).second) {
                        if (cur->hasAnimation && cur->actorCount() == node->actorCount()) {
                            toAdd.push_back(cur);
                        }
                        cur = cur->seqNext.empty() ? nullptr : g_graph.findNode(cur->seqNext);
                    }
                } else {
                    toAdd.push_back(node);
                }

                int added = 0;
                for (const SceneNode* cn : toAdd) {
                    if (target->steps.size() >= 500) break;
                    seq::Step st{};
                    st.sceneId     = strutil::toLower(cn->id);
                    st.durationSec = 0.0f;  // 0 = play 1 full animation pass seamlessly
                    st.speed       = -1;
                    st.untilClimax = false;
                    target->steps.push_back(std::move(st));
                    ++added;
                }
                if (added > 0) {
                    commitEditableSequenceTarget(cmd.intArg, *target);
                    const std::string disp = !node->displayName.empty() ? node->displayName : node->id;
                    char msg[192];
                    if (added > 1) {
                        std::snprintf(msg, sizeof(msg),
                                      seqRu() ? "+Очередь (+%d шаг., всего %zu): %s"
                                              : "+Queue (+%d steps, total %zu): %s",
                                      added, target->steps.size(), disp.c_str());
                    } else {
                        std::snprintf(msg, sizeof(msg),
                                      seqRu() ? "+Очередь (#%zu): %s (1 цикл)"
                                              : "+Queue (#%zu): %s (1 pass)",
                                      target->steps.size(), disp.c_str());
                    }
                    setBanner(msg, 2200ULL, false);
                    g_viewDirty = true;
                }
                break;
            }

            case ui::UiCommandType::SEQ_QUEUE_UNDO: {
                seq::Sequence* target = resolveEditableSequenceTarget(cmd.intArg);
                if (target == nullptr || target->steps.empty()) break;
                if (cmd.intArg != ui::kSeqEditDraft && target->steps.size() <= 1) break;
                target->steps.pop_back();
                commitEditableSequenceTarget(cmd.intArg, *target);
                char msg[128];
                std::snprintf(msg, sizeof(msg),
                              seqRu() ? "Убран последний шаг (осталось %zu)"
                                      : "Removed last step (%zu left)",
                              target->steps.size());
                setBanner(msg, 1800ULL, false);
                g_viewDirty = true;
                break;
            }

            case ui::UiCommandType::SEQ_QUEUE_MOVE: {
                seq::Sequence* target = resolveEditableSequenceTarget(cmd.intArg);
                if (target == nullptr) break;
                const int sIdx = cmd.subArg;
                const int nIdx = sIdx + (cmd.intValue < 0 ? -1 : +1);
                if (sIdx < 0 || sIdx >= static_cast<int>(target->steps.size()) ||
                    nIdx < 0 || nIdx >= static_cast<int>(target->steps.size())) break;
                std::swap(target->steps[static_cast<size_t>(sIdx)], target->steps[static_cast<size_t>(nIdx)]);
                commitEditableSequenceTarget(cmd.intArg, *target);
                g_viewDirty = true;
                break;
            }

            case ui::UiCommandType::SEQ_QUEUE_CLEAR:
                g_seqDraft = seq::Sequence{};
                rebuildSequenceDraftView();
                setBanner(seqRu() ? "Черновик очереди очищен" : "Draft queue cleared", 1800ULL, false);
                g_viewDirty = true;
                break;

            case ui::UiCommandType::SEQ_QUEUE_SAVE: {
                if (g_seqDraft.steps.empty()) break;
                const std::time_t now = std::time(nullptr);
                std::tm t{};
#if defined(OSTIM_PENGVIN)
                localtime_r(&now, &t);
#else
                localtime_s(&t, &now);
#endif
                char name[64];
                std::snprintf(name, sizeof(name), "Queue %04d-%02d-%02d %02d-%02d-%02d",
                              t.tm_year + 1900, t.tm_mon + 1, t.tm_mday, t.tm_hour, t.tm_min, t.tm_sec);
                const std::string path = pjoin(pjoin(g_seqDir, "My Sequences"), (std::string(name) + ".json").c_str());
                const bool ok = !g_seqDir.empty() && seq::save(path, name, g_seqDraft.steps, g_seqDraft.loop);
                logf("Sequences: saved queue with %zu steps -> %s (%s)",
                     g_seqDraft.steps.size(), path.c_str(), ok ? "saved" : "FAILED");
                if (ok) {
                    const bool wantPlay = (cmd.intValue != 0);
                    g_seqDraft = seq::Sequence{};
                    rebuildSequenceDraftView();
                    reloadSequences();
                    int savedIdx = -1;
                    for (size_t i = 0; i < g_sequences.size(); ++i) {
                        if (g_sequences[i].name == name) { savedIdx = static_cast<int>(i); break; }
                    }
                    if (wantPlay && savedIdx >= 0) {
                        playSequence(savedIdx);
                    } else {
                        setBanner((seqRu() ? "Очередь сохранена: " : "Queue saved: ") + std::string(name),
                                  3200ULL, false);
                    }
                } else {
                    setBanner(seqRu() ? "Не удалось сохранить очередь" : "Could not save the queue", 3500ULL, true);
                }
                publishUiViewState();
                g_viewDirty = false;
                break;
            }

            case ui::UiCommandType::APPLY_UNDRESS_PRESET: {
                if (!g_thread.isActive()) break;
                const auto& acts = g_thread.actors();
                if (cmd.intArg < 0 || cmd.intArg >= static_cast<int>(acts.size())) break;
                const bool ru = (i18n::getLang() == i18n::Lang::RU);
                auto allPresets = vsu::builtinUndressPresets(ru);
                allPresets.insert(allPresets.end(), g_userUndressPresets.begin(), g_userUndressPresets.end());
                if (cmd.intValue < 0 || cmd.intValue >= static_cast<int>(allPresets.size())) break;
                const auto& pr  = allPresets[static_cast<size_t>(cmd.intValue)];
                const auto& act = acts[static_cast<size_t>(cmd.intArg)];
                if (vicepeds::isCustomPed(act.ped)) {
                    setBanner(ru ? "VicePeds: персонажи не раздеваются — нужна раздетая модель (.character)"
                                 : "VicePeds: custom characters cannot be undressed — use a nude .character model",
                              4500ULL, false);
                    break;
                }
                applyPedUndressMask(act.ped, pr.stripMask, g_cfg.applyAnatomy, &act.femaleApp, &act.maleApp);
                uint16_t afterWornM = 0, afterStripM = 0;
                queryPedSlotMasks(act.ped, afterWornM, afterStripM);
                g_thread.syncActorManualUndress(cmd.intArg, afterWornM, afterStripM);
                if (g_seqRecorder.active()) {
                    g_seqRecorder.recordEvent(seq::EventKind::UndressMask, cmd.intArg, -1, static_cast<int>(pr.stripMask));
                }
                char msg[192];
                std::snprintf(msg, sizeof(msg), ru ? "Пресет применён: %s" : "Undress preset applied: %s",
                              pr.name.c_str());
                setBanner(msg, 2600ULL, false);
                g_viewDirty = true;
                break;
            }

            case ui::UiCommandType::SAVE_UNDRESS_PRESET: {
                if (!g_thread.isActive()) break;
                const auto& acts = g_thread.actors();
                if (cmd.intArg < 0 || cmd.intArg >= static_cast<int>(acts.size())) break;
                const auto& act = acts[static_cast<size_t>(cmd.intArg)];
                uint16_t wornM = 0, stripM = 0;
                queryPedSlotMasks(act.ped, wornM, stripM);
                const bool ru = (i18n::getLang() == i18n::Lang::RU);
                if (stripM == 0) {
                    setBanner(ru ? "Сначала снимите хотя бы 1 слот одежды" : "Strip at least 1 clothing slot first",
                              2600ULL, true);
                    break;
                }
                const int idxNum = static_cast<int>(g_userUndressPresets.size()) + 1;
                char nameBuf[64];
                if (!cmd.strArg.empty()) {
                    std::snprintf(nameBuf, sizeof(nameBuf), "%s", cmd.strArg.c_str());
                } else {
                    std::snprintf(nameBuf, sizeof(nameBuf), ru ? "Мой пресет #%d" : "Custom Preset #%d", idxNum);
                }
                g_userUndressPresets.push_back(vsu::UndressPreset{nameBuf, stripM, false});
                const std::string iniDir = !g_dllDir.empty() ? g_dllDir : g_gameDir;
                const std::string pPath = iniDir + "\\OStimGTA_undress_presets.ini";
                vsu::saveUserUndressPresets(pPath, g_userUndressPresets);
                char msg[192];
                std::snprintf(msg, sizeof(msg), ru ? "Пресет сохранён: %s" : "Saved preset: %s", nameBuf);
                setBanner(msg, 2800ULL, false);
                g_viewDirty = true;
                break;
            }

            case ui::UiCommandType::DELETE_UNDRESS_PRESET: {
                const bool ru = (i18n::getLang() == i18n::Lang::RU);
                const auto builtins = vsu::builtinUndressPresets(ru);
                const int userIdx = cmd.intValue - static_cast<int>(builtins.size());
                if (userIdx >= 0 && userIdx < static_cast<int>(g_userUndressPresets.size())) {
                    g_userUndressPresets.erase(g_userUndressPresets.begin() + userIdx);
                    const std::string iniDir = !g_dllDir.empty() ? g_dllDir : g_gameDir;
                    const std::string pPath = iniDir + "\\OStimGTA_undress_presets.ini";
                    vsu::saveUserUndressPresets(pPath, g_userUndressPresets);
                    setBanner(ru ? "Пресет удалён" : "Preset deleted", 2200ULL, false);
                    g_viewDirty = true;
                }
                break;
            }

            case ui::UiCommandType::CLEAN_ACTORS: {
                if (g_thread.isActive()) {
                    const auto& acts = g_thread.actors();
                    for (size_t i = 0; i < acts.size(); ++i) {
                        g_phys.cleanPed(acts[i].ped, /*resetInflation=*/true);
                        skel::requestSoftMorphRecapture(static_cast<int>(i), 300ULL);
                    }
                }
                g_phys.cleanPed(nat::playerPedId(), /*resetInflation=*/true);
                g_phys.cleanAllTracked(/*resetInflation=*/true);
                if (g_seqRecorder.active()) g_seqRecorder.recordEvent(seq::EventKind::CleanActors);
                setBanner(i18n::tr(i18n::Str::MsgActorsCleaned), 3000ULL, false);
                g_viewDirty = true;
                break;
            }

            case ui::UiCommandType::FLUID_APPLY: {
                static_assert(static_cast<int>(phys::CumZone::Face) == 0 &&
                              static_cast<int>(phys::CumZone::Buttocks) == 13 &&
                              static_cast<int>(phys::CumZone::RightArm) == 19 &&
                              static_cast<int>(phys::CumZone::COUNT) == 20,
                              "ui::kFluidAreas zone IDs must stay in sync with phys::CumZone");
                if (!g_thread.isActive()) break;
                if (!g_cfg.enableCumDecals) {
                    const bool ru = (i18n::getLang() == i18n::Lang::RU);
                    setBanner(ru ? "Декали OCum отключены в Настройках"
                                 : "OCum decals are disabled in Settings", 3000ULL, true);
                    break;
                }
                const auto& acts = g_thread.actors();
                if (cmd.intArg < 0 || cmd.intArg >= static_cast<int>(acts.size())) break;
                static constexpr int kHits[3] = {2, 4, 8};
                g_phys.applyManualMarks(acts[static_cast<size_t>(cmd.intArg)].ped, cmd.intArg,
                                        static_cast<phys::CumZone>(cmd.intValue),
                                        kHits[std::clamp(cmd.subArg, 0, 2)]);
                if (g_seqRecorder.active()) {
                    g_seqRecorder.recordEvent(seq::EventKind::FluidApply, cmd.intArg, cmd.intValue, std::clamp(cmd.subArg, 0, 2));
                }
                g_viewDirty = true;
                break;
            }

            case ui::UiCommandType::FLUID_CLEAR: {
                if (!g_thread.isActive()) break;
                const auto& acts = g_thread.actors();
                if (cmd.intArg < 0) {
                    for (const auto& a : acts) g_phys.clearManualPed(a.ped);
                    g_phys.clearManualGround();
                    if (g_seqRecorder.active()) g_seqRecorder.recordEvent(seq::EventKind::FluidClear, -1, -1);
                } else if (cmd.intArg < static_cast<int>(acts.size())) {
                    const Ped target = acts[static_cast<size_t>(cmd.intArg)].ped;
                    if (cmd.intValue < 0) g_phys.clearManualPed(target);
                    else g_phys.clearManualZone(target, static_cast<phys::CumZone>(cmd.intValue));
                    if (g_seqRecorder.active()) g_seqRecorder.recordEvent(seq::EventKind::FluidClear, cmd.intArg, cmd.intValue);
                }
                g_viewDirty = true;
                break;
            }

            case ui::UiCommandType::SWAP_ROLES:
                if (g_thread.isActive() && g_thread.actorCount() >= 2) {
                    const int swapDelta = cmd.intValue < 0 ? -1 : 1;
                    g_thread.swapActors(swapDelta);
                    if (g_seqRecorder.active()) g_seqRecorder.recordEvent(seq::EventKind::SwapRoles, 0, -1, swapDelta);
                    const ThreadSnapshot snap = g_thread.getSnapshot();
                    std::string order;
                    for (size_t i = 0; i < snap.actors.size(); ++i) {
                        if (i > 0) order += ", ";
                        order += snap.actors[i].name;
                    }
                    char msg[256];
                    if (snap.rolePermTotal > 1 && !order.empty()) {
                        std::snprintf(msg, sizeof(msg), "%s (%d/%d: %s)",
                                      i18n::tr(i18n::Str::MsgThreadSwapped),
                                      snap.rolePermIndex + 1, snap.rolePermTotal,
                                      order.c_str());
                    } else {
                        std::snprintf(msg, sizeof(msg), "%s", i18n::tr(i18n::Str::MsgThreadSwapped));
                    }
                    setBanner(msg, 3500ULL, true);
                    publishUiViewState();
                    g_viewDirty = false;
                }
                break;

            case ui::UiCommandType::TOGGLE_FREECAM:
                if (g_freeCam.isActive()) {
                    g_freeCam.disable();
                    g_freeCamActive.store(false, std::memory_order_relaxed);
                    setBanner(i18n::tr(i18n::Str::MsgFreeCamOff), 2000ULL, false);
                } else {
                    if (g_cineCam.isActive()) {
                        g_cineCam.stop();
                        g_cineCamActive.store(false, std::memory_order_relaxed);
                    }
                    g_skelMgr.clearPovHideHead();
                    hair_fix::setPovHideHairSkelObj(0);
                    if (g_sceneZoomCam.isActive()) {
                        g_sceneZoomCam.disable();
                    }
                    g_freeCam.setSpeed(g_cfg.freeCamSpeed);
                    g_freeCam.setFov(g_cfg.freeCamFov);
                    const Vector3 center = g_thread.isActive()
                                               ? g_thread.anchorPos()
                                               : nat::getEntityCoords(nat::playerPedId());
                    const float hdg = g_thread.isActive()
                                          ? g_thread.anchorHeadingRad()
                                          : (nat::getEntityHeading(nat::playerPedId()) * FreeCam::kDeg2Rad);
                    if (g_freeCam.enable(center, hdg)) {
                        g_freeCam.setOrbit(g_cfg.freeCamStartOrbit);
                        g_freeCamActive.store(true, std::memory_order_relaxed);
                        g_ui.closeMenu();
                        setBanner(i18n::tr(g_cfg.freeCamStartOrbit
                                               ? i18n::Str::MsgFreeCamOrbitHint
                                               : i18n::Str::MsgFreeCamFreeFlyHint),
                                  2800ULL, false);
                    }
                }
                syncKbFilterMode();
                g_viewDirty = true;
                break;

            case ui::UiCommandType::TOGGLE_CINEMATIC_CAM:
                if (g_thread.isActive()) {
                    if (g_freeCam.isActive()) {
                        g_freeCam.disable();
                        g_freeCamActive.store(false, std::memory_order_relaxed);
                    }
                    if (g_sceneZoomCam.isActive()) {
                        g_sceneZoomCam.disable();
                    }
                    g_freeCam.ensureRotationUnits();
                    g_cineCam.applyConfig(g_cfg);
                    const cine_math::ShotContext ctx = buildCineShotContext();
                    const int dir = (cmd.intValue < 0) ? -1 : +1;
                    const CineMode nextMode = g_cineCam.cycleMode(ctx, g_freeCam.rotIsDegrees(), dir);
                    g_cineCamActive.store(nextMode != CineMode::Off, std::memory_order_relaxed);
                    if (nextMode == CineMode::Director) {
                        setBanner(i18n::tr(i18n::Str::MsgCineDirectorOn), 2800ULL, false);
                    } else if (nextMode == CineMode::FirstPersonPOV) {
                        const int pIdx = g_cineCam.povActorIdx();
                        const auto& actors = g_thread.actors();
                        const std::string aName = (pIdx >= 0 && pIdx < static_cast<int>(actors.size()))
                                                      ? actors[static_cast<size_t>(pIdx)].name
                                                      : ("Actor " + std::to_string(pIdx + 1));
                        char pb[160];
                        std::snprintf(pb, sizeof(pb), i18n::tr(i18n::Str::MsgCinePovFmt), aName.c_str());
                        setBanner(pb, 2800ULL, false);
                    } else {
                        setBanner(i18n::tr(i18n::Str::MsgCineOff), 2000ULL, false);
                    }
                    syncKbFilterMode();
                    g_viewDirty = true;
                }
                break;

            case ui::UiCommandType::TOGGLE_AUTOMODE:
                if (g_thread.isActive()) {
                    pauseSequenceForUser();
                    g_thread.toggleAutoMode();
                    g_viewDirty = true;
                }
                break;

            case ui::UiCommandType::TRIGGER_PULLOUT:
                if (g_thread.isActive()) {
                    // If the current scene has an explicit pullout/cum transition, switch to it
                    // AND still trigger climax so OCum/OInflation/audio/archive climax events fire.
                    g_thread.triggerPullout(/*allowIdleFallback=*/false);
                    g_thread.triggerClimax(0);
                    if (g_seqRecorder.active()) {
                        g_seqRecorder.recordEvent(seq::EventKind::Climax, 0, -1, 0, /*pullout=*/true);
                        g_seqRecManualClimax = true;
                    }
                    g_viewDirty = true;
                }
                break;

            case ui::UiCommandType::SCAN_FURNITURE:
                rescanFurniture(true);
                break;

            case ui::UiCommandType::SELECT_FURNITURE: {
                if (cmd.intArg < 0 || cmd.intArg >= static_cast<int>(g_scannedFurniture.size())) {
                    g_hasSelectedFurniture = false;
                    g_selectedFurniture    = FurnitureSpot{};
                    if (g_thread.isActive() && !g_scannedFurniture.empty()) {
                        g_thread.setFurniture(g_scannedFurniture[0]);
                    }
                    setBanner(i18n::tr(i18n::Str::MsgSurfaceGround), 2500ULL, false);
                } else {
                    g_selectedFurniture    = g_scannedFurniture[static_cast<size_t>(cmd.intArg)];
                    g_hasSelectedFurniture = g_selectedFurniture.valid;
                    if (g_thread.isActive() && g_selectedFurniture.valid) {
                        g_thread.setFurniture(g_selectedFurniture);
                    }
                    const std::string fLoc = translateFurnitureTypeLoc(g_selectedFurniture.type);
                    setBanner(std::string(i18n::tr(i18n::Str::MsgFurnitureSelected)) +
                                  (fLoc.empty() ? g_selectedFurniture.label : fLoc),
                              2800ULL, false);
                }
                g_viewDirty = true;
                break;
            }

            case ui::UiCommandType::ALIGN_ADJUST: {
                if (!g_thread.isActive() || !g_thread.currentNode()) break;
                const int slot = cmd.intArg;
                if (slot < 0 || slot >= g_thread.actorCount()) break;
                ActorAlign a = g_alignDB.get(g_thread.comboKey(), g_thread.currentNode()->id, slot);
                switch (cmd.subArg) {
                    case 0: a.x = std::clamp(a.x + cmd.floatArg, -3.0f, 3.0f); break;
                    case 1: a.y = std::clamp(a.y + cmd.floatArg, -3.0f, 3.0f); break;
                    case 2: a.z = std::clamp(a.z + cmd.floatArg, -2.0f, 2.0f); break;
                    case 3: {
                        a.rotDeg += cmd.floatArg;
                        while (a.rotDeg >  180.0f) a.rotDeg -= 360.0f;
                        while (a.rotDeg < -180.0f) a.rotDeg += 360.0f;
                        break;
                    }
                    case 4: a.scale = std::clamp(a.scale + cmd.floatArg, 0.70f, 1.30f); break;
                    case 5: {
                        const int step = (cmd.floatArg >= 0.0f) ? 1 : -1;
                        const int baseBend = g_thread.baseSosBendForActor(slot);
                        a.sosBendOffset = std::clamp(a.sosBendOffset + step, -10 - baseBend, 9 - baseBend);
                        break;
                    }
                    case 6: a.tiltFwdDeg  = std::clamp(a.tiltFwdDeg  + cmd.floatArg, -90.0f, 90.0f); break;
                    case 7: a.tiltSideDeg = std::clamp(a.tiltSideDeg + cmd.floatArg, -90.0f, 90.0f); break;
                    default: break;
                }
                g_thread.applyAlignment(slot, a);
                g_viewDirty = true;
                break;
            }

            case ui::UiCommandType::ALIGN_RESET: {
                if (!g_thread.isActive() || !g_thread.currentNode()) break;
                const std::string& combo   = g_thread.comboKey();
                const std::string& sceneId = g_thread.currentNode()->id;
                if (cmd.intArg < 0) {
                    g_alignDB.resetScene(combo, sceneId);
                    for (int i = 0; i < g_thread.actorCount(); ++i) {
                        g_thread.applyAlignment(i, ActorAlign{});
                    }
                } else if (cmd.intArg < g_thread.actorCount()) {
                    g_alignDB.reset(combo, sceneId, cmd.intArg);
                    g_thread.applyAlignment(cmd.intArg, ActorAlign{});
                }
                setBanner(i18n::tr(i18n::Str::MsgAlignReset), 2000ULL, false);
                g_viewDirty = true;
                break;
            }

            case ui::UiCommandType::ALIGN_COPY_STAGES: {
                if (!g_thread.isActive() || !g_thread.currentNode()) break;
                const std::string combo   = g_thread.comboKey();
                const std::string sceneId = g_thread.currentNode()->id;
                const bool ru   = (i18n::getLang() == i18n::Lang::RU);
                const int  from = (cmd.intArg < 0) ? 0 : cmd.intArg;
                const int  to   = (cmd.intArg < 0) ? g_thread.actorCount() - 1 : cmd.intArg;
                if (to >= g_thread.actorCount()) break;
                const std::vector<std::string> stages = g_graph.stageSiblings(sceneId);
                if (stages.empty()) {
                    setBanner(ru ? "У этой анимации нет других стадий" : "This animation has no other stages", 3000ULL, true);
                    break;
                }
                // Overwriting positions that were set by hand needs a second Enter within 5 s
                int own = 0;
                for (const std::string& s : stages) {
                    for (int i = from; i <= to; ++i) {
                        const ActorAlign have = g_alignDB.get(combo, s, i);
                        if (!have.isDefault() && !have.sameAs(g_alignDB.get(combo, sceneId, i))) { ++own; break; }
                    }
                }
                static std::string s_confirmKey;
                static ULONGLONG   s_confirmUntil = 0ULL;
                const std::string  key   = combo + "|" + sceneId + "|" + std::to_string(cmd.intArg);
                const ULONGLONG    nowMs = GetTickCount64();
                if (own > 0 && (s_confirmKey != key || nowMs > s_confirmUntil)) {
                    s_confirmKey   = key;
                    s_confirmUntil = nowMs + 5000ULL;
                    setBanner(ru ? "Стадий со своей позицией: " + std::to_string(own) + ". Нажмите ещё раз, чтобы заменить"
                                 : std::to_string(own) + " stage(s) have their own position. Press again to replace", 5000ULL, true);
                    break;
                }
                s_confirmKey.clear();
                for (int i = from; i <= to; ++i) {
                    const ActorAlign a = g_alignDB.get(combo, sceneId, i);
                    for (const std::string& s : stages) g_alignDB.set(combo, s, i, a);
                }
                setBanner(ru ? "Скопировано в стадии: " + std::to_string(stages.size()) + ". Не забудьте сохранить"
                             : "Copied to " + std::to_string(stages.size()) + " other stage(s). Remember to save", 3500ULL, true);
                g_viewDirty = true;
                break;
            }

            case ui::UiCommandType::ALIGN_SAVE: {
                if (!g_alignPath.empty() && g_alignDB.save(g_alignPath)) {
                    setBanner(i18n::tr(i18n::Str::MsgAlignSaved), 3000ULL, true);
                } else {
                    setBanner(i18n::tr(i18n::Str::MsgAlignSaveErr), 3000ULL, true);
                }
                break;
            }

            case ui::UiCommandType::SCENE_SHIFT: {
                if (!g_thread.isActive() || !g_thread.currentNode()) break;
                float rx = 1.0f, ry = 0.0f, fx = 0.0f, fy = 1.0f;
                getActiveCamHorizontalBasis(rx, ry, fx, fy);
                const float d = cmd.floatArg;
                switch (cmd.subArg) {
                    case 0: g_thread.shiftSceneWorld(rx * d, ry * d, 0.0f, 0.0f); break;  // Left / Right
                    case 1: g_thread.shiftSceneWorld(fx * d, fy * d, 0.0f, 0.0f); break;  // Forward / Back
                    case 2: g_thread.shiftSceneWorld(0.0f, 0.0f, d, 0.0f); break;         // Up / Down
                    case 3: g_thread.shiftSceneWorld(0.0f, 0.0f, 0.0f, d); break;         // Rotation (deg)
                    default: break;
                }
                g_viewDirty = true;
                break;
            }

            case ui::UiCommandType::SCENE_SHIFT_RESET: {
                if (!g_thread.isActive()) break;
                g_thread.resetScenePosition();
                setBanner(i18n::tr(i18n::Str::MsgScenePosReset), 2000ULL, false);
                g_viewDirty = true;
                break;
            }

            case ui::UiCommandType::APPLY_SETTINGS:
            case ui::UiCommandType::SAVE_CONFIG: {
                const OStimConfig& p = cmd.configPayload;

                // Gameplay
                std::snprintf(g_cfg.language, sizeof(g_cfg.language), "%s", p.language[0] ? p.language : "auto");
                g_cfg.resetPositionOnEnd          = p.resetPositionOnEnd;
                g_cfg.autoScaleActors             = p.autoScaleActors;
                g_cfg.enableContactIK             = p.enableContactIK;
                g_cfg.useContactTracks            = p.useContactTracks;
                g_cfg.enableHeadIK                = p.enableHeadIK;
                g_cfg.enableLegIK                 = p.enableLegIK;
                g_cfg.enableBodyPhysics           = p.enableBodyPhysics;
                g_cfg.bodyPhysicsStrength         = std::clamp(p.bodyPhysicsStrength, 0.0f, 2.0f);
                g_cfg.enablePPA                   = p.enablePPA;
                g_cfg.ppaStrength                 = std::clamp(p.ppaStrength, 0.0f, 2.0f);
                g_cfg.enableBreathingAndSpasms    = p.enableBreathingAndSpasms;
                g_cfg.enableHairBaldFix           = p.enableHairBaldFix;
                g_cfg.npcSearchRadius             = std::clamp(p.npcSearchRadius, 4.0f, 40.0f);
                g_cfg.furnitureSearchRadius       = std::clamp(p.furnitureSearchRadius, 2.0f, 20.0f);
                g_cfg.autoUseFurniture            = p.autoUseFurniture;
                g_cfg.suppressWantedInScene       = p.suppressWantedInScene;
                g_cfg.enablePenetrationAim        = p.enablePenetrationAim;
                g_cfg.maxPartnerScaleChange       = std::clamp(p.maxPartnerScaleChange, 0.0f, 0.25f);

                // Undressing
                g_cfg.autoUndress                 = p.autoUndress;
                g_cfg.undressAtStart              = p.undressAtStart;
                g_cfg.partialUndressing           = p.partialUndressing;
                g_cfg.vsuMode                     = std::clamp(p.vsuMode, 0, 2);
                g_cfg.enableUndressAnim           = p.enableUndressAnim;
                g_cfg.applyAnatomy                = p.applyAnatomy;
                g_cfg.redressOnEnd                = p.redressOnEnd;
                g_cfg.noDirt                      = p.noDirt;

                // Physiology (Block 1: OCum Ascended, OSweat, OBlush, OInflation)
                g_cfg.enableCumEffects            = p.enableCumEffects;
                g_cfg.enableCumDecals             = p.enableCumDecals;
                g_cfg.cumStrength                 = std::clamp(p.cumStrength, 0.0f, 2.0f);
                g_cfg.cumJetIntensity             = std::clamp(p.cumJetIntensity, 0.2f, 2.5f);
                g_cfg.cumSprayHeightDeg           = std::clamp(p.cumSprayHeightDeg, -60.0f, 60.0f);
                g_cfg.cumSpraySideDeg             = std::clamp(p.cumSpraySideDeg, -60.0f, 60.0f);
                g_cfg.cumSprayWidthDeg            = std::clamp(p.cumSprayWidthDeg, 0.0f, 45.0f);
                g_cfg.cumColorRed                 = std::clamp(p.cumColorRed, 0.0f, 1.5f);
                g_cfg.cumColorGreen               = std::clamp(p.cumColorGreen, 0.0f, 1.5f);
                g_cfg.cumColorBlue                = std::clamp(p.cumColorBlue, 0.0f, 1.5f);
                g_cfg.cumOpacity                  = std::clamp(p.cumOpacity, 0.1f, 3.0f);
                g_cfg.cumThickness                = std::clamp(p.cumThickness, 0.2f, 3.0f);
                g_cfg.cumViscosity                = std::clamp(p.cumViscosity, 0.25f, 4.0f);
                g_cfg.cumSpurtCount               = std::clamp(p.cumSpurtCount, 0, 15);
                g_cfg.cumDurationSec              = std::clamp(p.cumDurationSec, 30.0f, 600.0f);
                g_cfg.enableSweat                 = p.enableSweat;
                g_cfg.sweatStrength               = std::clamp(p.sweatStrength, 0.0f, 2.0f);
                g_cfg.enableBlush                 = p.enableBlush;
                g_cfg.blushStrength               = std::clamp(p.blushStrength, 0.0f, 2.0f);
                g_cfg.enableInflation             = p.enableInflation;
                g_cfg.inflationStrength           = std::clamp(p.inflationStrength, 0.0f, 2.0f);
                g_cfg.inflationDurationSec        = std::clamp(p.inflationDurationSec, 20.0f, 600.0f);

                // Excitement
                g_cfg.maleExcitementMult          = std::clamp(p.maleExcitementMult, 0.0f, 5.0f);
                g_cfg.femaleExcitementMult        = std::clamp(p.femaleExcitementMult, 0.0f, 5.0f);
                g_cfg.excitementDecayRate         = std::clamp(p.excitementDecayRate, 0.0f, 5.0f);
                g_cfg.postOrgasmExcitement        = std::clamp(p.postOrgasmExcitement, 0.0f, 80.0f);
                g_cfg.climaxDurationSec           = std::clamp(p.climaxDurationSec, 1.0f, 20.0f);
                g_cfg.useAutoClimaxAnims          = p.useAutoClimaxAnims;
                g_cfg.enableAfterglow             = p.enableAfterglow;
                g_cfg.enableClimaxAhegao          = p.enableClimaxAhegao;
                g_cfg.enableEdging                = p.enableEdging;
                g_cfg.enableClimaxSlowMo          = p.enableClimaxSlowMo;
                g_cfg.endOnPlayerOrgasm           = p.endOnPlayerOrgasm;
                g_cfg.endOnAllOrgasm              = p.endOnAllOrgasm;

                // AutoMode
                g_cfg.enableAutoModeDefault       = p.enableAutoModeDefault;
                g_cfg.autoSpeedControl            = p.autoSpeedControl;
                g_cfg.autoNextStage               = p.autoNextStage;
                g_cfg.autoNextLoops               = std::clamp(p.autoNextLoops, 1, 10);
                g_cfg.transitionBlendSec          = std::clamp(p.transitionBlendSec, 0.0f, 1.5f);
                g_cfg.autoModeAnimDurationSec     = std::clamp(p.autoModeAnimDurationSec, 5.0f, 90.0f);
                g_cfg.autoModeForeplayThreshold   = std::clamp(p.autoModeForeplayThreshold, 10.0f, 90.0f);
                g_cfg.autoModeForeplayDurationSec = std::clamp(p.autoModeForeplayDurationSec, 4.0f, 90.0f);
                g_cfg.autoModePullout             = p.autoModePullout;
                g_cfg.autoModePulloutThreshold    = std::clamp(p.autoModePulloutThreshold, 50.0f, 98.0f);

                // Audio
                g_cfg.enableAudio                 = p.enableAudio;
                g_cfg.audioVolume                 = std::clamp(p.audioVolume, 0.0f, 1.0f);
                g_cfg.moanVolume                  = std::clamp(p.moanVolume, 0.0f, 1.0f);
                g_cfg.femaleVoiceVolume           = std::clamp(p.femaleVoiceVolume, 0.0f, 1.0f);
                g_cfg.maleVoiceVolume             = std::clamp(p.maleVoiceVolume, 0.0f, 1.0f);
                g_cfg.sfxVolume                   = std::clamp(p.sfxVolume, 0.0f, 1.0f);
                g_cfg.moanIntervalScale           = std::clamp(p.moanIntervalScale, 0.3f, 3.0f);
                g_cfg.enableStrokeFoley           = p.enableStrokeFoley;
                g_cfg.voicePackFemale             = p.voicePackFemale.empty() ? "default" : p.voicePackFemale;
                g_cfg.voicePackMale               = p.voicePackMale.empty()   ? "default" : p.voicePackMale;

                // Facial
                g_cfg.enableFacial                = p.enableFacial;
                g_cfg.useNativeMood               = p.useNativeMood;
                g_cfg.facialIntensity             = std::clamp(p.facialIntensity, 0.2f, 1.5f);
                g_cfg.enableAutoEyeContact        = p.enableAutoEyeContact;
                g_cfg.enableAudioLipSync          = p.enableAudioLipSync;
                g_cfg.lipSyncStrength             = std::clamp(p.lipSyncStrength, 0.2f, 2.0f);

                // Camera
                g_cfg.freeCamAutoOnStart          = p.freeCamAutoOnStart;
                g_cfg.freeCamStartOrbit           = p.freeCamStartOrbit;
                g_cfg.freeCamSpeed                = std::clamp(p.freeCamSpeed, 0.5f, 15.0f);
                g_cfg.freeCamFov                  = std::clamp(p.freeCamFov, 25.0f, 100.0f);
                g_cfg.cinematicAutoOnStart        = p.cinematicAutoOnStart;
                g_cfg.cinematicCutIntervalSec     = std::clamp(p.cinematicCutIntervalSec, 3.0f, 30.0f);
                g_cfg.cinematicClimaxFocus        = p.cinematicClimaxFocus;
                g_cfg.cinematicHandheld           = std::clamp(p.cinematicHandheld, 0.0f, 1.5f);
                g_cfg.cinematicWallAvoid          = p.cinematicWallAvoid;

                // HUD
                g_cfg.showExcitementBars          = p.showExcitementBars;
                g_cfg.matchBarColorToGender       = p.matchBarColorToGender;
                g_cfg.showKeyHints                = p.showKeyHints;

                // Gamepad / Controller
                g_cfg.gamepadEnabled          = p.gamepadEnabled;
                g_cfg.gamepadMenuChord        = std::clamp(p.gamepadMenuChord, 0, gamepad::kChordCount - 1);
                g_cfg.gamepadStickSensitivity = std::clamp(p.gamepadStickSensitivity, 0.25f, 3.0f);
                g_cfg.gamepadDeadzone         = std::clamp(p.gamepadDeadzone, 0.25f, 2.0f);
                g_cfg.gamepadInvertY          = p.gamepadInvertY;
                g_cfg.gamepadEndSceneBind     = std::clamp(p.gamepadEndSceneBind, 0, gamepad::kEndBindCount - 1);
                g_cfg.gamepadBindSpeed        = std::clamp(p.gamepadBindSpeed, 0, gamepad::kSpeedPresetCount - 1);
                g_cfg.gamepadBindAutoMode     = std::clamp(p.gamepadBindAutoMode, 0, gamepad::kBindCount - 1);
                g_cfg.gamepadBindPullout      = std::clamp(p.gamepadBindPullout, 0, gamepad::kBindCount - 1);
                g_cfg.gamepadBindFreeCam      = std::clamp(p.gamepadBindFreeCam, 0, gamepad::kBindCount - 1);
                g_cfg.gamepadBindCineCam      = std::clamp(p.gamepadBindCineCam, 0, gamepad::kBindCount - 1);
                g_cfg.gamepadBindSwapRoles    = std::clamp(p.gamepadBindSwapRoles, 0, gamepad::kBindCount - 1);
                g_cfg.gamepadBindSearchMenu   = std::clamp(p.gamepadBindSearchMenu, 0, gamepad::kBindCount - 1);
                g_cfg.gamepadBindToggleHud    = std::clamp(p.gamepadBindToggleHud, 0, gamepad::kBindCount - 1);
                g_cfg.gamepadQuickAlignMode   = std::clamp(p.gamepadQuickAlignMode, 0, gamepad::kQuickAlignCount - 1);

                // Lighting & PhotoMode (Block 2)
                g_cfg.autoLightMode        = std::clamp(p.autoLightMode, 0, 2);
                g_cfg.autoLightPreset      = std::clamp(p.autoLightPreset, 0, 4);
                g_cfg.autoLightIntensity   = std::clamp(p.autoLightIntensity, 0.2f, 4.0f);
                g_cfg.autoLightRange       = std::clamp(p.autoLightRange, 1.5f, 12.0f);
                g_cfg.autoLightRimStrength = std::clamp(p.autoLightRimStrength, 0.0f, 2.0f);
                g_cfg.autoLightCrotchFill  = p.autoLightCrotchFill;
                g_cfg.dofEnabled           = p.dofEnabled;
                g_cfg.dofAutoFocus         = p.dofAutoFocus;
                g_cfg.dofStrength          = std::clamp(p.dofStrength, 0.0f, 1.0f);
                g_cfg.dofDirectorEnabled   = p.dofDirectorEnabled;
                g_cfg.photoModeRollStepDeg = std::clamp(p.photoModeRollStepDeg, 1.0f, 15.0f);
                // Keybinds (KEYBINDS_MENU) — copy then refresh the lock-free atomics used by onKey/kb_filter
                g_cfg.keyMenuStart    = p.keyMenuStart;
                g_cfg.keyEndScene     = p.keyEndScene;
                g_cfg.keyFreeCam      = p.keyFreeCam;
                g_cfg.keyCinematicCam = p.keyCinematicCam;
                g_cfg.keySpeedDown    = p.keySpeedDown;
                g_cfg.keySpeedUp      = p.keySpeedUp;
                g_cfg.keyAlignMenu    = p.keyAlignMenu;
                g_cfg.keySearchMenu   = p.keySearchMenu;
                g_cfg.keyAutoMode     = p.keyAutoMode;
                g_cfg.keyPullout      = p.keyPullout;
                g_cfg.keyToggleHud    = p.keyToggleHud;
                g_cfg.keyHideAllUi    = p.keyHideAllUi;
                g_cfg.keyPhotoMode    = p.keyPhotoMode;
                g_cfg.keyAutoLight    = p.keyAutoLight;

                applyAllConfigToEngines();

                const bool savedOk = g_cfg.saveToIni();
                if (cmd.type == ui::UiCommandType::SAVE_CONFIG) {
                    if (savedOk) {
                        setBanner(i18n::tr(i18n::Str::MsgConfigSaved), 3000ULL, true);
                    } else {
                        setBanner(i18n::tr(i18n::Str::MsgConfigSaveErr), 3000ULL, true);
                    }
                }
                g_viewDirty = true;
                break;
            }

            case ui::UiCommandType::DUMP_SKELETON:
                dumpPlayerSkeleton();
                break;

            case ui::UiCommandType::SET_ACTOR_APPEARANCE: {
                if (cmd.intValue >= 0) {
                    if (g_thread.isActive() && cmd.intValue < g_thread.actorCount()) {
                        const bool isFem = g_thread.actors()[static_cast<size_t>(cmd.intValue)].isFemale;
                        g_thread.setActorAppearance(cmd.intValue, cmd.femApp, cmd.maleApp, true);
                        if (g_cfg.rememberAppearance) {
                            if (isFem) {
                                g_cfg.defaultFemale = cmd.femApp;
                                g_cfg.defaultFemale.clamp();
                            } else {
                                g_cfg.defaultMale = cmd.maleApp;
                                g_cfg.defaultMale.clamp();
                            }
                            g_thread.applyConfig(g_cfg);
    g_skelMgr.setTransitionBlendSec(g_cfg.transitionBlendSec);
                            g_cfg.saveToIni();
                        }
                    }
                } else if (cmd.intValue == -1) {
                    g_cfg.defaultFemale = cmd.femApp;
                    g_cfg.defaultFemale.clamp();
                    g_thread.applyConfig(g_cfg);
    g_skelMgr.setTransitionBlendSec(g_cfg.transitionBlendSec);
                    if (g_cfg.rememberAppearance) {
                        g_cfg.saveToIni();
                    }
                } else if (cmd.intValue == -2) {
                    g_cfg.defaultMale = cmd.maleApp;
                    g_cfg.defaultMale.clamp();
                    g_thread.applyConfig(g_cfg);
    g_skelMgr.setTransitionBlendSec(g_cfg.transitionBlendSec);
                    if (g_cfg.rememberAppearance) {
                        g_cfg.saveToIni();
                    }
                }
                publishUiViewState();
                g_viewDirty = false;
                break;
            }

            case ui::UiCommandType::APPLY_APPEARANCE_TO_GENDER: {
                if (g_thread.isActive()) {
                    const int updated = g_thread.applyAppearanceToGender(cmd.boolValue, cmd.femApp, cmd.maleApp, true);
                    if (g_cfg.rememberAppearance) {
                        if (cmd.boolValue) {
                            g_cfg.defaultFemale = cmd.femApp;
                            g_cfg.defaultFemale.clamp();
                        } else {
                            g_cfg.defaultMale = cmd.maleApp;
                            g_cfg.defaultMale.clamp();
                        }
                        g_thread.applyConfig(g_cfg);
    g_skelMgr.setTransitionBlendSec(g_cfg.transitionBlendSec);
                        g_cfg.saveToIni();
                    }
                    char msg[128];
                    std::snprintf(msg, sizeof(msg), i18n::tr(i18n::Str::MsgAppAppliedAllFmt), updated);
                    setBanner(msg, 2800ULL, false);
                }
                publishUiViewState();
                g_viewDirty = false;
                break;
            }

            case ui::UiCommandType::SET_REMEMBER_APPEARANCE: {
                g_cfg.rememberAppearance = cmd.boolValue;
                g_thread.applyConfig(g_cfg);
    g_skelMgr.setTransitionBlendSec(g_cfg.transitionBlendSec);
                g_cfg.saveToIni();
                publishUiViewState();
                g_viewDirty = false;
                break;
            }

            case ui::UiCommandType::APPLY_APPEARANCE_PRESET: {
                const AppearancePreset* p = (cmd.intValue >= 0)
                                                ? g_appearancePresets.get(static_cast<size_t>(cmd.intValue))
                                                : nullptr;
                if (p) {
                    if (g_thread.isActive() && cmd.intValue2 >= 0 && cmd.intValue2 < g_thread.actorCount()) {
                        const bool isFem = g_thread.actors()[static_cast<size_t>(cmd.intValue2)].isFemale;
                        g_thread.setActorAppearance(cmd.intValue2, p->female, p->male, true);
                        if (g_cfg.rememberAppearance) {
                            if (isFem) g_cfg.defaultFemale = p->female;
                            else       g_cfg.defaultMale   = p->male;
                            g_cfg.defaultFemale.clamp();
                            g_cfg.defaultMale.clamp();
                            g_thread.applyConfig(g_cfg);
    g_skelMgr.setTransitionBlendSec(g_cfg.transitionBlendSec);
                            g_cfg.saveToIni();
                        }
                    } else {
                        if (cmd.intValue2 == -1) {
                            g_cfg.defaultFemale = p->female;
                        } else if (cmd.intValue2 == -2) {
                            g_cfg.defaultMale = p->male;
                        } else {
                            g_cfg.defaultFemale = p->female;
                            g_cfg.defaultMale   = p->male;
                        }
                        g_cfg.defaultFemale.clamp();
                        g_cfg.defaultMale.clamp();
                        g_thread.applyConfig(g_cfg);
    g_skelMgr.setTransitionBlendSec(g_cfg.transitionBlendSec);
                        if (g_cfg.rememberAppearance) {
                            g_cfg.saveToIni();
                        }
                    }
                    const char* pLbl = p->name.c_str();
                    if (p->builtin) {
                        switch (p->builtinId) {
                            case 0: pLbl = i18n::tr(i18n::Str::AppPresetDefault); break;
                            case 1: pLbl = i18n::tr(i18n::Str::AppPresetSmooth);  break;
                            case 2: pLbl = i18n::tr(i18n::Str::AppPresetNatural); break;
                            case 3: pLbl = i18n::tr(i18n::Str::AppPresetFull);    break;
                            default: break;
                        }
                    }
                    char msg[128];
                    std::snprintf(msg, sizeof(msg), i18n::tr(i18n::Str::MsgAppPresetAppliedFmt), pLbl);
                    setBanner(msg, 2600ULL, false);
                }
                publishUiViewState();
                g_viewDirty = false;
                break;
            }

            case ui::UiCommandType::SAVE_NEW_APPEARANCE_PRESET: {
                const int newIdx = g_appearancePresets.createUserPreset(cmd.femApp, cmd.maleApp);
                if (const AppearancePreset* created = g_appearancePresets.get(static_cast<size_t>(newIdx))) {
                    char msg[128];
                    std::snprintf(msg, sizeof(msg), i18n::tr(i18n::Str::MsgAppPresetSavedFmt), created->name.c_str());
                    setBanner(msg, 2800ULL, false);
                }
                publishUiViewState();
                g_viewDirty = false;
                break;
            }

            case ui::UiCommandType::OVERWRITE_APPEARANCE_PRESET: {
                if (cmd.intValue >= 0) {
                    const AppearancePreset* p = g_appearancePresets.get(static_cast<size_t>(cmd.intValue));
                    if (p && !p->builtin) {
                        const std::string pName = p->name;
                        if (g_appearancePresets.overwriteUserPreset(static_cast<size_t>(cmd.intValue), cmd.femApp, cmd.maleApp)) {
                            char msg[128];
                            std::snprintf(msg, sizeof(msg), i18n::tr(i18n::Str::MsgAppPresetOverwrittenFmt), pName.c_str());
                            setBanner(msg, 2800ULL, false);
                        }
                    }
                }
                publishUiViewState();
                g_viewDirty = false;
                break;
            }

            case ui::UiCommandType::DELETE_APPEARANCE_PRESET: {
                if (cmd.intValue >= 0) {
                    const AppearancePreset* p = g_appearancePresets.get(static_cast<size_t>(cmd.intValue));
                    if (p && !p->builtin) {
                        const std::string pName = p->name;
                        if (g_appearancePresets.deleteUserPreset(static_cast<size_t>(cmd.intValue))) {
                            char msg[128];
                            std::snprintf(msg, sizeof(msg), i18n::tr(i18n::Str::MsgAppPresetDeletedFmt), pName.c_str());
                            setBanner(msg, 2800ULL, false);
                        }
                    }
                }
                publishUiViewState();
                g_viewDirty = false;
                break;
            }

            case ui::UiCommandType::SAVE_ACTOR_CHARACTER: {
                SavedCharacter sc{};
                bool ok = false;
                if (cmd.intValue >= 0 && g_thread.isActive()) {
                    Ped ped{};
                    bool isPlayer = false;
                    bool isFemale = true;
                    std::string name;
                    FemaleAppearance femApp{};
                    MaleAppearance   maleApp{};
                    if (g_thread.getActorInfo(cmd.intValue, ped, isPlayer, isFemale, name, femApp, maleApp)) {
                        ok = capturePedCharacter1to1(ped, femApp, maleApp, name, sc);
                        if (ok && cmd.intValue < static_cast<int>(g_thread.actors().size())) {
                            sc.voiceVolumeOverride = g_thread.actors()[static_cast<size_t>(cmd.intValue)].voiceVolumeOverride;
                        }
                    }
                } else {
                    const Ped player = nat::playerPedId();
                    if (nat::doesEntityExist(player)) {
                        const std::string vpName = vicepeds::displayNameForPed(player);
                        const std::string pName = !vpName.empty()
                                                      ? vpName
                                                      : (vicepeds::isPedFemaleSmart(player) ? "Lucia" : "Jason");
                        ok = capturePedCharacter1to1(player, g_cfg.defaultFemale, g_cfg.defaultMale, pName, sc);
                    }
                }
                if (ok) {
                    const int newIdx = g_savedChars.add(std::move(sc));
                    const SavedCharacter* added = g_savedChars.get(static_cast<size_t>(newIdx));
                    char msg[160];
                    std::snprintf(msg, sizeof(msg), i18n::tr(i18n::Str::MsgCharSavedFmt),
                                  added ? added->name.c_str() : "");
                    setBanner(msg, 3000ULL, true);
                } else {
                    setBanner(i18n::tr(i18n::Str::MsgCharSaveErr), 3000ULL, true);
                }
                publishUiViewState();
                g_viewDirty = false;
                break;
            }

            case ui::UiCommandType::REPLACE_SCENE_ACTOR: {
                if (!g_thread.isActive()) break;
                const int slot = cmd.intValue;
                if (slot < 0 || slot >= g_thread.actorCount() || cmd.intValue2 < 0) break;
                if (!canBeginSavedSpawn()) break;
                SavedCharacter vpScratch{};
                const SavedCharacter* sc = resolveSelectableChar(cmd.intValue2, vpScratch);
                if (!sc) { endSavedSpawn(); break; }

                Ped newPed{};
                const Vector3 spawnPos = g_thread.anchorPos();
                const float   heading  = g_thread.anchorHeadingRad();
                if (!spawnSavedCharacter1to1(*sc, spawnPos, heading, newPed)) {
                    setBanner(i18n::tr(i18n::Str::MsgCharSpawnErr), 3200ULL, true);
                    endSavedSpawn();
                    publishUiViewState();
                    g_viewDirty = false;
                    break;
                }

                Ped     oldPed{};
                bool    oldWasPlayer = false;
                bool    oldSpawned   = false;
                Vector3 oldPos{};
                float   oldHead      = 0.0f;
                const bool replaced = g_thread.replaceActor(
                    slot, newPed, true, sc->name,
                    &sc->femaleApp, &sc->maleApp, &sc->exprs,
                    oldPed, oldWasPlayer, oldSpawned, oldPos, oldHead);
                if (!replaced) {
                    safeDeleteSpawnedPed(newPed);
                    setBanner(i18n::tr(i18n::Str::MsgCharSpawnErr), 3200ULL, true);
                } else {
                    refreshRecentAnatomy(newPed);
                    g_thread.setActorVoiceVolume(slot, sc->voiceVolumeOverride);
                    if (oldWasPlayer) {
                        hidePlayerAtSceneCenter(oldPed, oldPos, oldHead);
                        setBanner(i18n::tr(i18n::Str::MsgPlayerHiddenCenter), 3200ULL, true);
                    } else {
                        if (!oldSpawned && nat::doesEntityExist(oldPed)) {
                            trackHiddenSceneNpc(oldPed);
                        }
                        char msg[160];
                        std::snprintf(msg, sizeof(msg), i18n::tr(i18n::Str::MsgCharReplacedFmt), sc->name.c_str());
                        setBanner(msg, 3000ULL, true);
                    }
                }
                endSavedSpawn();
                publishUiViewState();
                g_viewDirty = false;
                break;
            }

            case ui::UiCommandType::ADD_SAVED_ACTOR_TO_SCENE: {
                if (!g_thread.isActive() || g_thread.actorCount() >= OStimThread::kMaxActors || cmd.intValue < 0) break;
                if (!canBeginSavedSpawn()) break;
                SavedCharacter vpScratch{};
                const SavedCharacter* sc = resolveSelectableChar(cmd.intValue, vpScratch);
                if (!sc) { endSavedSpawn(); break; }

                std::vector<bool> sexes;
                sexes.reserve(g_thread.actors().size() + 1);
                for (const auto& a : g_thread.actors()) {
                    sexes.push_back(a.isFemale);
                }
                sexes.push_back(sc->isFemale);

                const SceneNode* nextNode = pickBestStartNodeBySexes(sexes, g_thread.furniture().type);
                if (!nextNode) {
                    setBanner(i18n::tr(i18n::Str::MsgNoCompatScene), 3200ULL, true);
                    endSavedSpawn();
                    break;
                }

                Ped newPed{};
                if (!spawnSavedCharacter1to1(*sc, g_thread.anchorPos(), g_thread.anchorHeadingRad(), newPed)) {
                    setBanner(i18n::tr(i18n::Str::MsgCharSpawnErr), 3200ULL, true);
                    endSavedSpawn();
                    publishUiViewState();
                    g_viewDirty = false;
                    break;
                }

                const bool added = g_thread.addActor(
                    newPed, true, sc->name,
                    &sc->femaleApp, &sc->maleApp, &sc->exprs, nextNode);
                logf("ADD_SAVED_ACTOR_TO_SCENE: name=%s model=%016llX newPed=%llX:%llX added=%d actorCount=%d",
                     sc->name.c_str(), static_cast<unsigned long long>(sc->modelKey),
                     static_cast<unsigned long long>(newPed.a), static_cast<unsigned long long>(newPed.b),
                     added ? 1 : 0, g_thread.actorCount());
                if (!added) {
                    safeDeleteSpawnedPed(newPed);
                    setBanner(i18n::tr(i18n::Str::MsgCharSpawnErr), 3200ULL, true);
                } else {
                    refreshRecentAnatomy(newPed);
                    g_thread.setActorVoiceVolume(g_thread.actorCount() - 1, sc->voiceVolumeOverride);
                    char msg[160];
                    std::snprintf(msg, sizeof(msg), i18n::tr(i18n::Str::MsgCharAddedFmt), sc->name.c_str());
                    setBanner(msg, 3000ULL, true);
                }
                endSavedSpawn();
                publishUiViewState();
                g_viewDirty = false;
                break;
            }

            case ui::UiCommandType::SET_ACTOR_VOICE_VOLUME: {
                if (!g_thread.isActive()) break;
                g_thread.setActorVoiceVolume(cmd.intValue, cmd.floatArg);
                publishUiViewState();
                g_viewDirty = false;
                break;
            }

            case ui::UiCommandType::SET_ACTOR_ERECTION: {
                if (!g_thread.isActive()) break;
                g_thread.setActorErectionOverride(cmd.intValue, static_cast<int8_t>(cmd.intValue2));
                publishUiViewState();
                g_viewDirty = false;
                break;
            }

            case ui::UiCommandType::REMOVE_SCENE_ACTOR: {
                if (!g_thread.isActive() || g_thread.actorCount() <= 1) break;
                const int slot = cmd.intValue;
                if (slot < 0 || slot >= g_thread.actorCount()) break;

                const std::string removedName = g_thread.actors()[static_cast<size_t>(slot)].name;
                std::vector<bool> sexes;
                sexes.reserve(g_thread.actors().size() - 1);
                for (int i = 0; i < g_thread.actorCount(); ++i) {
                    if (i == slot) continue;
                    sexes.push_back(g_thread.actors()[static_cast<size_t>(i)].isFemale);
                }

                const SceneNode* nextNode = pickBestStartNodeBySexes(sexes, g_thread.furniture().type);
                if (!nextNode) {
                    setBanner(i18n::tr(i18n::Str::MsgNoCompatScene), 3200ULL, true);
                    break;
                }

                Ped     oldPed{};
                bool    oldWasPlayer = false;
                bool    oldSpawned   = false;
                Vector3 oldPos{};
                float   oldHead      = 0.0f;
                if (g_thread.removeActor(slot, nextNode, oldPed, oldWasPlayer, oldSpawned, oldPos, oldHead)) {
                    if (oldWasPlayer) {
                        hidePlayerAtSceneCenter(oldPed, oldPos, oldHead);
                        setBanner(i18n::tr(i18n::Str::MsgPlayerHiddenCenter), 3200ULL, true);
                    } else {
                        if (!oldSpawned && nat::doesEntityExist(oldPed)) {
                            trackHiddenSceneNpc(oldPed);
                        }
                        char msg[160];
                        std::snprintf(msg, sizeof(msg), i18n::tr(i18n::Str::MsgCharRemovedFmt), removedName.c_str());
                        setBanner(msg, 3000ULL, true);
                    }
                }
                publishUiViewState();
                g_viewDirty = false;
                break;
            }

            case ui::UiCommandType::RESTORE_PLAYER_TO_SCENE: {
                if (!g_thread.isActive() || !g_playerHiddenForScene) break;
                if (g_thread.actorCount() >= OStimThread::kMaxActors) break;
                const Ped player = nat::playerPedId();
                if (!safety::isAdultLivingHumanPed(player)) break;

                std::vector<bool> sexes;
                sexes.reserve(g_thread.actors().size() + 1);
                for (const auto& a : g_thread.actors()) {
                    sexes.push_back(a.isFemale);
                }
                sexes.push_back(vicepeds::isPedFemaleSmart(player));

                const SceneNode* nextNode = pickBestStartNodeBySexes(sexes, g_thread.furniture().type);
                if (!nextNode) {
                    setBanner(i18n::tr(i18n::Str::MsgNoCompatScene), 3200ULL, true);
                    break;
                }

                nat::setEntityVisible(player, true);
                g_playerHiddenForScene = false;
                if (g_thread.addActor(player, false, "", nullptr, nullptr, nullptr, nextNode)) {
                    refreshRecentAnatomy(player);
                    setBanner(i18n::tr(i18n::Str::MsgPlayerReturned), 3000ULL, true);
                } else {
                    hidePlayerAtSceneCenter(player, g_hiddenPlayerSavedPos, g_hiddenPlayerSavedHeading);
                }
                publishUiViewState();
                g_viewDirty = false;
                break;
            }

            case ui::UiCommandType::RENAME_SAVED_CHARACTER: {
                if (cmd.intValue >= 0 && g_savedChars.rename(static_cast<size_t>(cmd.intValue), cmd.strArg)) {
                    const SavedCharacter* sc = g_savedChars.get(static_cast<size_t>(cmd.intValue));
                    char msg[160];
                    std::snprintf(msg, sizeof(msg), i18n::tr(i18n::Str::MsgCharRenamedFmt),
                                  sc ? sc->name.c_str() : cmd.strArg.c_str());
                    setBanner(msg, 2800ULL, false);
                }
                publishUiViewState();
                g_viewDirty = false;
                break;
            }

            case ui::UiCommandType::DELETE_SAVED_CHARACTER: {
                if (cmd.intValue >= 0) {
                    const SavedCharacter* sc = g_savedChars.get(static_cast<size_t>(cmd.intValue));
                    if (sc) {
                        const std::string delName = sc->name;
                        if (g_savedChars.remove(static_cast<size_t>(cmd.intValue))) {
                            char msg[160];
                            std::snprintf(msg, sizeof(msg), i18n::tr(i18n::Str::MsgCharDeletedFmt), delName.c_str());
                            setBanner(msg, 2800ULL, false);
                        }
                    }
                }
                publishUiViewState();
                g_viewDirty = false;
                break;
            }

            case ui::UiCommandType::TOGGLE_SAVED_CHAR_GENDER: {
                if (cmd.intValue >= 0) {
                    const size_t idx = static_cast<size_t>(cmd.intValue);
                    const SavedCharacter* sc = g_savedChars.get(idx);
                    if (sc) {
                        const std::string label = sc->name;
                        const uint64_t    mk    = sc->modelKey;
                        bool              newFem = true;
                        if (g_savedChars.toggleGender(idx, &newFem)) {
                            if (vicepeds::isCustomModel(mk)) {
                                vicepeds::setGenderOverride(mk, newFem);
                            }
                            if (g_thread.isActive() && mk) {
                                g_thread.setActorGenderByModelKey(mk, newFem);
                            }
                            char msg[160];
                            const char* gStr = i18n::tr(newFem ? i18n::Str::GenderFemale : i18n::Str::GenderMale);
                            std::snprintf(msg, sizeof(msg), "%s: %s", label.c_str(), gStr);
                            setBanner(msg, 2800ULL, false);
                        }
                    }
                }
                publishUiViewState();
                g_viewDirty = false;
                break;
            }

            case ui::UiCommandType::SET_ACTOR_BODY_MORPH: {
                Ped targetPed{};
                std::vector<SavedCharacterExpr>* exprVec = nullptr;
                if (cmd.intValue >= 0 && g_thread.isActive() && cmd.intValue < g_thread.actorCount()) {
                    targetPed = g_thread.actors()[static_cast<size_t>(cmd.intValue)].ped;
                    exprVec   = g_thread.mutableActorSavedExprs(cmd.intValue);
                } else if (cmd.intValue == -1) {
                    targetPed = nat::playerPedId();
                }
                if (targetPed.valid() && nat::doesEntityExist(targetPed)) {
                    if (cmd.subArg < 0) {
                        resetBodyMorphs(targetPed, exprVec);
                        if (cmd.intValue >= 0) skel::setActorBreastLift(cmd.intValue, 0.0f);
                        setBanner((i18n::getLang() == i18n::Lang::RU) ? "Форма тела сброшена" : "Body morphs reset",
                                  2200ULL, false);
                    } else {
                        setBodyMorphChannel(targetPed, cmd.subArg, cmd.floatArg, exprVec);
                        if (cmd.intValue >= 0 && cmd.subArg == kBreastLiftChannelIdx) {
                            skel::setActorBreastLift(cmd.intValue, cmd.floatArg);
                        }
                    }
                    if (cmd.intValue >= 0 && cmd.subArg != kBreastLiftChannelIdx) {
                        skel::requestSoftMorphRecapture(cmd.intValue);
                    }
                }
                publishUiViewState();
                g_viewDirty = false;
                break;
            }

            case ui::UiCommandType::SAVE_CAST_PRESET: {
                if (!g_thread.isActive() || g_thread.actorCount() <= 0) break;
                SceneCastPreset pr{};
                const int nActors = g_thread.actorCount();
                pr.actors.reserve(static_cast<size_t>(nActors));
                for (int i = 0; i < nActors; ++i) {
                    Ped ped{};
                    bool isPlayer = false;
                    bool isFemale = true;
                    std::string name;
                    FemaleAppearance femApp{};
                    MaleAppearance   maleApp{};
                    if (g_thread.getActorInfo(i, ped, isPlayer, isFemale, name, femApp, maleApp)) {
                        SavedCharacter sc{};
                        if (capturePedCharacter1to1(ped, femApp, maleApp, name, sc)) {
                            sc.isPlayer = isPlayer;
                            sc.isFemale = isFemale;
                            if (i < static_cast<int>(g_thread.actors().size())) {
                                sc.voiceVolumeOverride = g_thread.actors()[static_cast<size_t>(i)].voiceVolumeOverride;
                            }
                            pr.actors.push_back(std::move(sc));
                        }
                    }
                }
                const bool ru = (i18n::getLang() == i18n::Lang::RU);
                if (!pr.actors.empty()) {
                    const int newIdx = g_castPresets.add(std::move(pr));
                    const SceneCastPreset* added = (newIdx >= 0) ? g_castPresets.get(static_cast<size_t>(newIdx)) : nullptr;
                    char msg[160];
                    std::snprintf(msg, sizeof(msg),
                                  ru ? "Пресет состава сохранён: %s" : "Cast preset saved: %s",
                                  added ? added->name.c_str() : "");
                    setBanner(msg, 3000ULL, true);
                } else {
                    setBanner(ru ? "Не удалось сохранить состав" : "Failed to save cast preset", 3000ULL, true);
                }
                publishUiViewState();
                g_viewDirty = false;
                break;
            }

            case ui::UiCommandType::APPLY_CAST_PRESET: {
                if (!g_thread.isActive() || cmd.intValue < 0) break;
                if (!canBeginSavedSpawn()) break;
                const SceneCastPreset* pr = g_castPresets.get(static_cast<size_t>(cmd.intValue));
                if (!pr || pr->actors.empty()) { endSavedSpawn(); break; }

                const bool ru = (i18n::getLang() == i18n::Lang::RU);
                std::vector<bool> sexes;
                sexes.reserve(pr->actors.size());
                for (const auto& sc : pr->actors) sexes.push_back(sc.isFemale);

                const SceneNode* nextNode = nullptr;
                if (static_cast<int>(pr->actors.size()) != g_thread.actorCount()) {
                    nextNode = pickBestStartNodeBySexes(sexes, g_thread.furniture().type);
                    if (!nextNode) {
                        setBanner(i18n::tr(i18n::Str::MsgNoCompatScene), 3200ULL, true);
                        endSavedSpawn();
                        break;
                    }
                }

                const Ped playerPed = nat::playerPedId();
                const Vector3 spawnPos = g_thread.anchorPos();
                const float   heading  = g_thread.anchorHeadingRad();

                std::vector<OStimThread::NewCastActorSpec> specs;
                specs.reserve(pr->actors.size());
                std::vector<Ped> newlySpawned;
                bool usedPlayer = false;
                bool spawnOk    = true;

                for (const SavedCharacter& sc : pr->actors) {
                    OStimThread::NewCastActorSpec sp{};
                    sp.customName          = sc.name;
                    sp.femaleApp           = sc.femaleApp;
                    sp.maleApp             = sc.maleApp;
                    sp.exprs               = sc.exprs;
                    sp.voiceVolumeOverride = sc.voiceVolumeOverride;

                    if (sc.isPlayer && !usedPlayer && safety::isAdultLivingHumanPed(playerPed)) {
                        sp.ped            = playerPed;
                        sp.spawnedByOStim = false;
                        usedPlayer        = true;
                    } else {
                        Ped newPed{};
                        if (!spawnSavedCharacter1to1(sc, spawnPos, heading, newPed)) {
                            spawnOk = false;
                            break;
                        }
                        sp.ped            = newPed;
                        sp.spawnedByOStim = true;
                        newlySpawned.push_back(newPed);
                    }
                    specs.push_back(std::move(sp));
                }

                if (!spawnOk) {
                    for (Ped p : newlySpawned) {
                        safeDeleteSpawnedPed(p);
                    }
                    setBanner(i18n::tr(i18n::Str::MsgCharSpawnErr), 3200ULL, true);
                    endSavedSpawn();
                    publishUiViewState();
                    g_viewDirty = false;
                    break;
                }

                if (usedPlayer && g_playerHiddenForScene) {
                    nat::setEntityVisible(playerPed, true);
                    g_playerHiddenForScene = false;
                }

                std::vector<OStimThread::ReplacedActorInfo> oldActors;
                if (!g_thread.replaceAllActors(specs, nextNode, oldActors)) {
                    for (Ped p : newlySpawned) {
                        safeDeleteSpawnedPed(p);
                    }
                    setBanner(i18n::tr(i18n::Str::MsgCharSpawnErr), 3200ULL, true);
                } else {
                    for (const auto& sp : specs) {
                        refreshRecentAnatomy(sp.ped);
                    }
                    for (const auto& old : oldActors) {
                        if (old.wasPlayer) {
                            hidePlayerAtSceneCenter(old.ped, old.savedPos, old.savedHeading);
                        } else if (!old.spawnedByOStim && nat::doesEntityExist(old.ped)) {
                            trackHiddenSceneNpc(old.ped);
                        }
                    }
                    char msg[160];
                    std::snprintf(msg, sizeof(msg),
                                  ru ? "Применён пресет состава: %s" : "Applied cast preset: %s",
                                  pr->name.c_str());
                    setBanner(msg, 3000ULL, true);
                }
                endSavedSpawn();
                publishUiViewState();
                g_viewDirty = false;
                break;
            }

            case ui::UiCommandType::RENAME_CAST_PRESET: {
                if (cmd.intValue >= 0 && g_castPresets.rename(static_cast<size_t>(cmd.intValue), cmd.strArg)) {
                    const SceneCastPreset* pr = g_castPresets.get(static_cast<size_t>(cmd.intValue));
                    const bool ru = (i18n::getLang() == i18n::Lang::RU);
                    char msg[160];
                    std::snprintf(msg, sizeof(msg),
                                  ru ? "Пресет переименован: %s" : "Cast preset renamed: %s",
                                  pr ? pr->name.c_str() : cmd.strArg.c_str());
                    setBanner(msg, 2800ULL, false);
                }
                publishUiViewState();
                g_viewDirty = false;
                break;
            }

            case ui::UiCommandType::DELETE_CAST_PRESET: {
                if (cmd.intValue >= 0) {
                    const SceneCastPreset* pr = g_castPresets.get(static_cast<size_t>(cmd.intValue));
                    if (pr) {
                        const std::string delName = pr->name;
                        if (g_castPresets.remove(static_cast<size_t>(cmd.intValue))) {
                            const bool ru = (i18n::getLang() == i18n::Lang::RU);
                            char msg[160];
                            std::snprintf(msg, sizeof(msg),
                                          ru ? "Пресет удалён: %s" : "Cast preset deleted: %s",
                                          delName.c_str());
                            setBanner(msg, 2800ULL, false);
                        }
                    }
                }
                publishUiViewState();
                g_viewDirty = false;
                break;
            }

            case ui::UiCommandType::TOGGLE_PHOTOMODE:
                togglePhotoModeFreeze();
                break;

            case ui::UiCommandType::PHOTO_STEP_FRAME:
                if (g_thread.isActive() && g_photoMode.isFrozen()) {
                    const float stepSec = std::clamp(cmd.floatArg, -0.5f, 0.5f);
                    g_skelMgr.stepAllActorsClipTime(stepSec);
                    g_thread.stepPausedTime(stepSec);
                    char msg[96];
                    const bool ru = (i18n::getLang() == i18n::Lang::RU);
                    std::snprintf(msg, sizeof(msg),
                                  ru ? "Шаг кадра: %+.2f с" : "Frame step: %+.2fs", stepSec);
                    setBanner(msg, 1200ULL, false);
                }
                break;

            case ui::UiCommandType::PHOTO_ADJUST_ROLL: {
                if (g_freeCam.isActive()) {
                    if (cmd.boolValue) {
                        if (cam_hook::isInstalled()) {
                            cam_hook::g_camHook.fcRollReset.store(true, std::memory_order_relaxed);
                        }
                        g_freeCam.resetRoll();
                    } else {
                        if (cam_hook::isInstalled()) {
                            const int centi = static_cast<int>(std::lround(cmd.floatArg * 100.0f));
                            cam_hook::g_camHook.fcRollDeltaCenti.fetch_add(centi, std::memory_order_relaxed);
                        }
                        g_freeCam.adjustRollDeg(cmd.floatArg);
                    }
                    char rb[64];
                    const bool ru = (i18n::getLang() == i18n::Lang::RU);
                    std::snprintf(rb, sizeof(rb),
                                  ru ? "Крен камеры: %+.0f°" : "Camera Roll: %+.0f°", g_freeCam.getRollDeg());
                    setBanner(rb, 1300ULL, false);
                } else {
                    const bool ru = (i18n::getLang() == i18n::Lang::RU);
                    setBanner(ru ? "Включите Стоп-кадр или FreeCam для крена камеры"
                                 : "Enable Freeze-Frame or FreeCam to adjust roll",
                              2200ULL, false);
                }
                g_viewDirty = true;
                break;
            }

            case ui::UiCommandType::PHOTO_SET_DOF: {
                switch (cmd.subArg) {
                    case 0: g_photoMode.setDofEnabled(!g_photoMode.dofEnabled()); break;
                    case 1: g_photoMode.setDofAutoFocus(!g_photoMode.dofAutoFocus()); break;
                    case 2:
                        g_photoMode.setDofAutoFocus(false);
                        g_photoMode.setDofManualDist(g_photoMode.dofManualDist() + cmd.floatArg);
                        break;
                    case 3:
                        g_photoMode.setDofStrength(g_photoMode.dofStrength() + cmd.floatArg);
                        break;
                    case 4:
                        g_photoMode.setDofDirectorEnabled(!g_photoMode.dofDirectorEnabled());
                        break;
                    default: break;
                }
                g_photoMode.writeToConfig(g_cfg);
                g_viewDirty = true;
                break;
            }

            case ui::UiCommandType::PHOTO_SET_FACIAL: {
                if (cmd.subArg == -99) {
                    g_photoMode.clearAllExprOverrides();
                    if (g_seqRecorder.active()) g_seqRecorder.recordEvent(seq::EventKind::FacialExpr, -1, -1, 0);
                } else {
                    g_photoMode.stepActorExpr(cmd.intArg, cmd.subArg);
                    if (g_seqRecorder.active()) {
                        g_seqRecorder.recordEvent(seq::EventKind::FacialExpr, cmd.intArg, -1,
                                                  static_cast<int>(g_photoMode.actorExpr(cmd.intArg)));
                    }
                }
                g_viewDirty = true;
                break;
            }

            case ui::UiCommandType::PHOTO_RESET_ALL: {
                if (cam_hook::isInstalled()) {
                    cam_hook::g_camHook.fcRollReset.store(true, std::memory_order_relaxed);
                }
                g_freeCam.resetRoll();
                g_photoMode.clearAllExprOverrides();
                const bool ru = (i18n::getLang() == i18n::Lang::RU);
                setBanner(ru ? "Крен и мимика сброшены" : "Roll & facial overrides reset", 1800ULL, false);
                g_viewDirty = true;
                break;
            }

            case ui::UiCommandType::LIGHT_SET_AUTO: {
                const bool ru = (i18n::getLang() == i18n::Lang::RU);
                switch (cmd.subArg) {
                    case 0: {
                        const int n = static_cast<int>(light_math::AutoLightMode::COUNT);
                        const int cur = static_cast<int>(g_lighting.mode());
                        const int delta = (cmd.intArg != 0) ? cmd.intArg : +1;
                        const auto next = static_cast<light_math::AutoLightMode>((cur + delta + n) % n);
                        g_lighting.setMode(next);
                        const char* lbl = (next == light_math::AutoLightMode::Off)
                                              ? (ru ? "Автосвет: ВЫКЛ" : "AutoLight: OFF")
                                              : (next == light_math::AutoLightMode::Auto
                                                     ? (ru ? "Автосвет: АВТО (Ночь/Интерьер)" : "AutoLight: AUTO (Night/Interior)")
                                                     : (ru ? "Автосвет: ВСЕГДА ВКЛ" : "AutoLight: ALWAYS ON"));
                        setBanner(lbl, 2000ULL, false);
                        break;
                    }
                    case 1:
                        g_lighting.stepPreset(cmd.intArg != 0 ? cmd.intArg : +1);
                        break;
                    case 2:
                        g_lighting.setIntensity(g_lighting.intensity() + cmd.floatArg);
                        break;
                    case 3:
                        g_lighting.setRange(g_lighting.range() + cmd.floatArg);
                        break;
                    case 4:
                        g_lighting.setRimStrength(g_lighting.rimStrength() + cmd.floatArg);
                        break;
                    case 5:
                        g_lighting.setCrotchFill(!g_lighting.crotchFill());
                        break;
                    default: break;
                }
                g_lighting.writeToConfig(g_cfg);
                g_viewDirty = true;
                break;
            }

            case ui::UiCommandType::LIGHT_CUSTOM_OP: {
                const int slot = std::clamp(cmd.intArg, 0, SceneLighting::kMaxCustomLights - 1);
                const bool ru = (i18n::getLang() == i18n::Lang::RU);
                switch (cmd.subArg) {
                    case 0:
                        g_lighting.toggleCustomLight(slot);
                        break;
                    case 1: {
                        const Vector3 cp = g_freeCam.isActive() ? g_freeCam.getCamPos() : nat::getFinalRenderedCamCoord();
                        g_lighting.placeCustomLightAt(slot, cp);
                        char lb[96];
                        std::snprintf(lb, sizeof(lb),
                                      ru ? "Лампа #%d установлена у камеры" : "Light #%d placed at camera",
                                      slot + 1);
                        setBanner(lb, 1800ULL, false);
                        break;
                    }
                    case 2: {
                        g_lighting.snapCustomLightToFace(slot, buildCineShotContext(), -1);
                        char lb[96];
                        std::snprintf(lb, sizeof(lb),
                                      ru ? "Лампа #%d привязана к лицу" : "Light #%d snapped to face",
                                      slot + 1);
                        setBanner(lb, 1800ULL, false);
                        break;
                    }
                    case 3: {
                        g_lighting.snapCustomLightToCenter(slot, buildCineShotContext());
                        char lb[96];
                        std::snprintf(lb, sizeof(lb),
                                      ru ? "Лампа #%d установлена в центре сцены" : "Light #%d snapped to scene center",
                                      slot + 1);
                        setBanner(lb, 1800ULL, false);
                        break;
                    }
                    case 4: {
                        auto& cl = g_lighting.customLightMut(slot);
                        const int n = static_cast<int>(light_math::LightColorPreset::COUNT);
                        const int d = (cmd.intValue != 0) ? cmd.intValue : +1;
                        cl.preset = static_cast<light_math::LightColorPreset>((static_cast<int>(cl.preset) + d + n) % n);
                        break;
                    }
                    case 5: {
                        auto& cl = g_lighting.customLightMut(slot);
                        cl.intensity = std::clamp(cl.intensity + cmd.floatArg, 0.2f, 5.0f);
                        break;
                    }
                    case 6: {
                        auto& cl = g_lighting.customLightMut(slot);
                        cl.range = std::clamp(cl.range + cmd.floatArg, 1.5f, 14.0f);
                        break;
                    }
                    case 7:
                        g_lighting.resetCustomLights();
                        setBanner(ru ? "Студийные лампы сброшены" : "Custom studio lights reset", 1800ULL, false);
                        break;
                    default: break;
                }
                g_viewDirty = true;
                break;
            }

            default:
                break;
        }
    }
}

// ============================================================================
//  Build & Push Decoupled UiViewState Snapshot
// ============================================================================
static void publishUiViewState() {
    ui::UiViewState v{};
    v.dataDir            = g_cfg.dataDir;
    v.sequences          = g_seqViews;
    v.seqDraft           = g_seqDraftView;
    v.seqPlayingIdx      = g_seqPlayer.active() ? g_seqPlayingIdx : -1;
    v.seqStep            = g_seqPlayer.step() + 1;
    v.seqStepCount       = g_seqPlayer.active() ? static_cast<int>(g_seqPlayer.sequence().steps.size()) : 0;
    v.seqPaused          = g_seqPlayer.paused();
    v.seqLoop            = g_seqPlayer.active() && g_seqPlayer.loop();
    v.seqStepElapsedSec  = g_seqPlayer.active() ? g_seqPlayer.elapsed() : 0.0f;
    v.seqStepDurationSec = g_seqPlayer.active() ? g_seqPlayer.currentStepDuration() : 0.0f;
    v.seqStepUntilClimax = g_seqPlayer.active() && g_seqPlayer.currentStepUntilClimax();
    v.seqRecording       = g_seqRecorder.active();
    v.seqRecArmed        = g_seqRecorder.armed();
    v.seqRecSteps        = g_seqRecorder.steps();
    v.seqRecEvents       = g_seqRecorder.eventCount();
    v.seqRecSec          = static_cast<int>(g_seqRecorder.totalSec());
    v.seqDurationScale   = g_seqPlayer.durationScale();
    if (g_thread.isActive()) {
        v.clipElapsedRealSec  = g_thread.sceneClipElapsedRealSec();
        v.clipDurationRealSec = g_thread.sceneClipRealSec();
        v.clipProgress        = g_thread.sceneClipProgress();
        v.clipLoopCount       = g_thread.stageLoopCount();
    }
    v.engineReady      = g_engineReady;
    v.poseHookActive   = g_poseHookInstalled;
    v.loadedSceneCount = static_cast<int>(g_graph.playableSceneCount());
    v.voicePacksFemale = g_audio.listVoicePacks(true);
    v.voicePacksMale   = g_audio.listVoicePacks(false);

    v.hasNearestNpc       = g_hasNearestNpc;
    v.nearestNpcDist      = g_nearestNpcDist;
    v.nearestNpcFemale    = g_nearestNpcFemale;
    v.nearestNpcName      = g_hasNearestNpc
                                ? i18n::tr(g_nearestNpcFemale ? i18n::Str::GenderFemale : i18n::Str::GenderMale)
                                : "";
    v.nearbyAdultNpcCount = g_nearbyAdultNpcCount;

    v.freeCamActive    = g_freeCam.isActive();
    v.cinematicCamMode = static_cast<int>(g_cineCam.mode());
    v.cinematicPovIdx  = g_cineCam.povActorIdx();
    v.cinematicShotTag = g_cineCam.currentShotLabel();
    v.edgingActive     = g_cfg.enableEdging;
    v.hudVisible       = g_hudVisible.load(std::memory_order_relaxed);

    // Block 2: PhotoMode & Studio Lighting live telemetry for UI overlay
    v.photoFrozen          = g_photoMode.isFrozen();
    v.cameraRollDeg        = g_freeCam.isActive() ? g_freeCam.getRollDeg() : 0.0f;
    v.dofEnabled           = g_photoMode.dofEnabled();
    v.dofAutoFocus         = g_photoMode.dofAutoFocus();
    v.dofFocusDist         = g_photoMode.lastFocusDist();
    v.dofManualDist        = g_photoMode.dofManualDist();
    v.dofStrength          = g_photoMode.dofStrength();
    v.dofDirectorEnabled   = g_photoMode.dofDirectorEnabled();
    for (int i = 0; i < 8; ++i) {
        v.actorFacialPreset[i] = static_cast<int>(g_photoMode.actorExpr(i));
    }
    v.autoLightMode        = static_cast<int>(g_lighting.mode());
    v.autoLightPreset      = static_cast<int>(g_lighting.preset());
    v.autoLightIntensity   = g_lighting.intensity();
    v.autoLightRange       = g_lighting.range();
    v.autoLightRimStrength = g_lighting.rimStrength();
    v.autoLightCrotchFill  = g_lighting.crotchFill();
    v.autoLightDarkness    = g_lighting.smoothedDarkness();
    v.autoLightInterior    = g_lighting.lastInterior();
    v.autoLightHour        = g_lighting.lastHour();
    v.activeLightCount     = g_lighting.activeLightCount();
    for (int i = 0; i < 3; ++i) {
        const auto& cl = g_lighting.customLight(i);
        v.customLights[i].enabled   = cl.enabled;
        v.customLights[i].preset    = static_cast<int>(cl.preset);
        v.customLights[i].intensity = cl.intensity;
        v.customLights[i].range     = cl.range;
    }

    v.settings         = g_cfg;
    v.keyHints         = ui::KeyHintLabels::fromConfig(g_cfg);
    v.allScenes        = g_sceneCatalog;
    v.availablePacks   = g_availablePacks;

    v.rememberAppearance = g_cfg.rememberAppearance;
    v.defaultFemale      = g_cfg.defaultFemale;
    v.defaultMale        = g_cfg.defaultMale;
    v.appearancePresets  = g_appearancePresets.presets();

    v.playerHiddenForScene = g_playerHiddenForScene;
    v.savedChars.reserve(g_savedChars.count());
    for (const SavedCharacter& sc : g_savedChars.entries()) {
        ui::UiViewState::SavedCharSummary sum{};
        sum.name        = sc.name;
        sum.isFemale    = sc.isFemale;
        sum.isVicePeds  = vicepeds::isCustomModel(sc.modelKey);
        sum.pieceCount  = static_cast<int>(sc.pieces.size());
        sum.pubicStyle  = sc.isFemale ? sc.femaleApp.pubicStyle : sc.maleApp.pubicStyle;
        sum.areolaStyle = sc.isFemale ? sc.femaleApp.areolaStyle : -1;
        v.savedChars.push_back(std::move(sum));
    }

    v.castPresets.reserve(g_castPresets.count());
    for (const SceneCastPreset& pr : g_castPresets.presets()) {
        ui::UiViewState::CastPresetSummary csum{};
        csum.name       = pr.name;
        csum.actorCount = static_cast<int>(pr.actors.size());
        for (size_t ai = 0; ai < pr.actors.size(); ++ai) {
            if (ai > 0) csum.actorsDesc += ", ";
            csum.actorsDesc += pr.actors[ai].name;
            csum.actorsDesc += " (";
            csum.actorsDesc += i18n::tr(pr.actors[ai].isFemale ? i18n::Str::GenderShortF : i18n::Str::GenderShortM);
            csum.actorsDesc += ")";
        }
        v.castPresets.push_back(std::move(csum));
    }

    v.statusBanner        = g_statusBanner;
    v.statusBannerUntilMs = g_statusBannerUntilMs;

    // Populate nearby furniture (skipping index 0 = Ground because FURNITURE_MENU adds Ground as Row 0)
    for (size_t i = 0; i < g_scannedFurniture.size(); ++i) {
        const FurnitureSpot& fs = g_scannedFurniture[i];
        if (!fs.valid || fs.type == "none") continue;
        ui::FurnitureSpotView fv{};
        fv.spotIndex      = static_cast<int>(i);
        fv.type           = fs.type;
        fv.label          = translateFurnitureTypeLoc(fs.type);
        fv.distanceMeters = fs.dist;
        v.nearbyFurniture.push_back(std::move(fv));
    }

    const ThreadSnapshot snap = g_thread.getSnapshot();
    v.sceneActive = snap.active;
    if (!snap.active) {
        readBodyMorphs(nat::playerPedId(), v.playerBodyMorphs);
    }
    if (snap.active) {
        v.sceneId         = snap.sceneId;
        v.sceneTitle      = snap.sceneName;
        v.furnitureLabel  = translateFurnitureTypeLoc(snap.furnitureType);
        v.actorCount      = static_cast<int>(snap.actors.size());
        v.speedIndex      = snap.speedIndex;
        v.speedCount      = snap.speedCount;
        v.rolePermIndex   = snap.rolePermIndex;
        v.rolePermTotal   = snap.rolePermTotal;
        v.speedMultiplier = snap.playbackSpeed;
        v.autoModeActive  = snap.autoMode;
        {
            float rx = 1.0f, ry = 0.0f, fx = 0.0f, fy = 1.0f;
            getActiveCamHorizontalBasis(rx, ry, fx, fy);
            v.sceneShiftX   = snap.sceneShiftWorld.x * rx + snap.sceneShiftWorld.y * ry;
            v.sceneShiftY   = snap.sceneShiftWorld.x * fx + snap.sceneShiftWorld.y * fy;
            v.sceneShiftZ   = snap.sceneShiftWorld.z;
            v.sceneShiftRot = snap.sceneShiftRotDeg;
        }

        bool anyUndressed = false;
        bool anyPartial   = false;
        v.actors.reserve(snap.actors.size());
        v.alignSlots.reserve(snap.actors.size());
        for (size_t i = 0; i < snap.actors.size(); ++i) {
            const ActorSnapshot& as = snap.actors[i];
            if (as.undressed) anyUndressed = true;

            ui::ActorHudView hv{};
            hv.slotIndex   = static_cast<int>(i);
            hv.label       = as.name + " (" +
                             i18n::tr(as.isFemale ? i18n::Str::GenderShortF : i18n::Str::GenderShortM) + ")";
            hv.isPlayer    = as.isPlayer;
            hv.isFemale    = as.isFemale;
            hv.excitement  = as.excitement;
            hv.isClimaxing = as.isClimaxing;
            hv.isAfterglow = as.isAfterglow;
            hv.isUndressed         = as.undressed;
            hv.voiceVolumeOverride = as.voiceVolumeOverride;
            hv.erectionOverride    = as.erectionOverride;
            hv.femaleApp   = as.femaleApp;
            hv.maleApp     = as.maleApp;
            if (i < g_thread.actors().size()) {
                readBodyMorphs(g_thread.actors()[i].ped, hv.bodyMorphs);
                skel::setActorBreastLift(static_cast<int>(i), hv.bodyMorphs[kBreastLiftChannelIdx]);
                queryPedSlotMasks(g_thread.actors()[i].ped, hv.wornSlotMask, hv.strippedSlotMask);
                if (hv.strippedSlotMask != 0u) anyPartial = true;
            }
            v.actors.push_back(std::move(hv));

            ui::AlignSlotView av{};
            av.label    = std::string(i18n::tr(i18n::Str::ActorLabel)) + " " +
                          std::to_string(i) + " (" + as.name + ")";
            av.offsetX  = as.align.x;
            av.offsetY  = as.align.y;
            av.offsetZ  = as.align.z;
            av.rotation = as.align.rotDeg;
            av.scale    = as.align.scale;
            av.tiltFwd  = as.align.tiltFwdDeg;
            av.tiltSide = as.align.tiltSideDeg;
            av.sosBend  = as.effectiveSosBend;
            v.alignSlots.push_back(std::move(av));
        }
        v.actorsUndressed        = anyUndressed;
        v.actorsPartialUndressed = !anyUndressed && anyPartial;

        {
            const bool ru = (i18n::getLang() == i18n::Lang::RU);
            const auto builtins = vsu::builtinUndressPresets(ru);
            v.undressPresets.reserve(builtins.size() + g_userUndressPresets.size());
            for (const auto& p : builtins) {
                v.undressPresets.push_back(ui::UiViewState::UndressPresetView{p.name, p.stripMask, true});
            }
            for (const auto& p : g_userUndressPresets) {
                v.undressPresets.push_back(ui::UiViewState::UndressPresetView{p.name, p.stripMask, false});
            }
        }

        v.navItems.reserve(snap.navigations.size());
        for (const NavSnapshot& ns : snap.navigations) {
            if (!ns.hasAnimation) continue;
            ui::NavItemView nv{};
            nv.destinationId = ns.destination;
            nv.label         = ns.label;
            nv.iconPath      = ns.icon;
            nv.isTransition  = false;
            v.navItems.push_back(std::move(nv));
        }
    }

    v.gamepadConnected  = g_cfg.gamepadEnabled && g_gamepad.isConnected();
    v.gamepadChordLabel = gamepad::menuChordLabel(g_cfg.gamepadMenuChord);

    g_ui.setViewState(std::move(v));
}

// ============================================================================
//  Keyboard Handler (ViceHook script thread callback)
// ============================================================================
// Nav keys that should auto-repeat (scroll) while held in a menu.
static inline bool isRepeatableNavKey(DWORD vk) {
    return vk == VK_UP || vk == VK_DOWN || vk == VK_LEFT || vk == VK_RIGHT ||
           vk == VK_PRIOR || vk == VK_NEXT;
}

static inline bool isRepeatableSearchTypingKey(DWORD vk) {
    return vk == VK_BACK || vk == VK_UP || vk == VK_DOWN || vk == VK_PRIOR || vk == VK_NEXT;
}

// Drives our own accelerated menu auto-repeat. Called every frame from uiScriptMain while a menu is open.
// Not a RAGE native call (GetAsyncKeyState + UI-state only), so it is safe on the render fiber.
static void pollNavAutoRepeat() {
    const DWORD rk = g_navRepeatKey.load(std::memory_order_relaxed);
    if (rk == 0) return;
    if (!g_ui.isMenuOpen()) {
        g_navRepeatKey.store(0, std::memory_order_relaxed);
        g_navRepeatRawKey.store(0, std::memory_order_relaxed);
        return;
    }
    // Never repeat Backspace once text input mode has ended (prevents accidental menu close).
    if (rk == VK_BACK && !g_ui.isTextInputActive()) {
        g_navRepeatKey.store(0, std::memory_order_relaxed);
        g_navRepeatRawKey.store(0, std::memory_order_relaxed);
        return;
    }
    // Key released (or we missed the key-up edge): stop repeating.
    const DWORD pollVk = g_navRepeatRawKey.load(std::memory_order_relaxed);
    const bool rawDown = (pollVk != 0) && ((GetAsyncKeyState(static_cast<int>(pollVk)) & 0x8000) != 0);
    const bool keyDown = (rk != 0) && ((GetAsyncKeyState(static_cast<int>(rk)) & 0x8000) != 0);
    if (!rawDown && !keyDown) {
        g_navRepeatKey.store(0, std::memory_order_relaxed);
        g_navRepeatRawKey.store(0, std::memory_order_relaxed);
        return;
    }
    const ULONGLONG now = GetTickCount64();
    if (now < g_navRepeatNextMs.load(std::memory_order_relaxed)) return;

    g_ui.handleMenuKey(rk, false);

    // Accelerate: longer hold -> faster scrolling (initial delay already elapsed when we got here).
    const ULONGLONG held = now - g_navRepeatStartMs.load(std::memory_order_relaxed);
    const ULONGLONG iv   = (rk == VK_BACK)
                               ? ((held < 500ULL) ? 75ULL : 42ULL)
                               : ((held < 550ULL) ? 95ULL : (held < 1400ULL) ? 55ULL : 28ULL);
    g_navRepeatNextMs.store(now + iv, std::memory_order_relaxed);
}

#ifdef OSTIM_DIAG
// Ctrl+Shift+F7: step through the parts of the mod, live, while the 3D picture is black.
static void tickDiag(uint64_t nowMs) {
    static const struct { uint32_t off; const char* text; } kSteps[] = {
        {0,             "ТЕСТ 0: всё включено"},
        {diag::kAll,    "ТЕСТ 1: всё выключено"},
        {diag::kBones,  "ТЕСТ 2: выключены кости"},
        {diag::kFrame,  "ТЕСТ 3: выключены копии для волос и одежды"},
        {diag::kHair,   "ТЕСТ 4: выключен пол для волос"},
        {diag::kFace,   "ТЕСТ 5: выключено лицо"},
        {diag::kIk,     "ТЕСТ 6: выключены руки, ноги, прицел"},
        {diag::kCam,    "ТЕСТ 7: выключен режим камеры сцены"},
    };
    static int      step = 0;
    static bool     wasDown = false;
    static uint64_t lastLog = 0;
    const bool down = (GetAsyncKeyState(VK_CONTROL) & 0x8000) && (GetAsyncKeyState(VK_SHIFT) & 0x8000) &&
                      (GetAsyncKeyState(VK_F7) & 0x8000);
    const bool pressed = down && !wasDown;
    wasDown = down;
    if (pressed) {
        step = (step + 1) % static_cast<int>(std::size(kSteps));
        const uint32_t m = kSteps[step].off;
        diag::g_off.store(m, std::memory_order_relaxed);
        const bool ik = (m & diag::kIk) == 0;
        skel::g_enablePenetrationAim.store(ik && g_cfg.enablePenetrationAim, std::memory_order_relaxed);
        skel::g_enableContactIK.store(ik && g_cfg.enableContactIK, std::memory_order_relaxed);
        if (g_scriptedSceneCamMode) nat::setScriptedSceneMode((m & diag::kCam) == 0);
        showNotification(kSteps[step].text);
    }
    if (pressed || (g_thread.isActive() && nowMs - lastLog >= 1000)) {
        lastLog = nowMs;
        const Vector3 c = nat::getFinalRenderedCamCoord();
        const Vector3 r = nat::getFinalRenderedCamRot();
        const Vector3 g = nat::getGameplayCamCoord();
        const Vector3 p = nat::getEntityCoords(nat::playerPedId());
        logf("DIAG%s step=%d off=%02X cam=(%.2f,%.2f,%.2f) rot=(%.3f,%.3f,%.3f) fov=%.2f gcam=(%.2f,%.2f,%.2f) player=(%.2f,%.2f,%.2f) scans=%u bad=%u/%u",
             pressed ? " KEY" : "", step, diag::g_off.load(), c.x, c.y, c.z, r.x, r.y, r.z, nat::getFinalRenderedCamFov(),
             g.x, g.y, g.z, p.x, p.y, p.z, diag::g_scans.load(), diag::g_bad[0].count.load(), diag::g_bad[1].count.load());
        for (int w = 0; w < 2; ++w) {
            diag::BadBone& b = diag::g_bad[w];
            if (b.state.load(std::memory_order_acquire) != 2) continue;
            logf("DIAG BADBONE %s actor=%d slot=%d/%d %s q=(%g,%g,%g,%g) t=(%g,%g,%g) s=(%g,%g,%g)", w ? "after" : "before",
                 b.actor, b.slot, b.n, b.space ? "object" : "local", b.v[0], b.v[1], b.v[2], b.v[3], b.v[4], b.v[5], b.v[6],
                 b.v[7], b.v[8], b.v[9]);
            b.state.store(0, std::memory_order_release);
        }
    }
}
#endif

static void onKey(DWORD key, WORD /*repeats*/, BYTE scanCode, BOOL isExtended,
                  BOOL isWithAlt, BOOL wasDownBefore, BOOL isUpNow) {
    if (g_stopping.load(std::memory_order_relaxed)) return;

    // Our dedicated GamepadController pipeline owns all controller input when enabled,
    // and when disabled controller input must stay ignored. Always drop ViceHook's raw
    // VK_GAMEPAD_* duplicates here.
    if (key >= 0xC3u && key <= 0xDAu) {
        return;
    }

    const DWORD rawKey  = key;
    const DWORD physKey = (scanCode != 0)
                              ? scancode::usVkFromScanCode(scanCode, isExtended != 0, rawKey)
                              : rawKey;

    if (isUpNow) {
        const DWORD rk = g_navRepeatKey.load(std::memory_order_relaxed);
        const DWORD rrk = g_navRepeatRawKey.load(std::memory_order_relaxed);
        if (rk != 0 && (rk == physKey || rk == rawKey || rrk == rawKey)) {
            g_navRepeatKey.store(0, std::memory_order_relaxed);
            g_navRepeatRawKey.store(0, std::memory_order_relaxed);
        }
    }

    const bool inScene  = g_sceneActive.load(std::memory_order_relaxed);
    const bool menuOpen = g_ui.isMenuOpen();

    // ---- 0. Active Text-Input Mode (SEARCH_MENU typing or ACTORS_MENU rename: blocks ALL hotkeys) ----
    // Uses the raw OS-layout VK so typing respects the user's active keyboard layout.
    if (menuOpen && g_ui.isTextInputActive()) {
        if (isUpNow) return;
        const bool rep = g_ui.isSearchTyping() ? isRepeatableSearchTypingKey(rawKey) : (rawKey == VK_BACK);
        if (wasDownBefore) return;  // Swallow OS repeat; rep keys use pollNavAutoRepeat()
        g_ui.handleMenuKey(rawKey, false);
        if (rep && g_ui.isTextInputActive()) {
            const ULONGLONG now = GetTickCount64();
            g_navRepeatKey.store(rawKey, std::memory_order_relaxed);
            g_navRepeatRawKey.store(rawKey, std::memory_order_relaxed);
            g_navRepeatStartMs.store(now, std::memory_order_relaxed);
            g_navRepeatNextMs.store(now + (rawKey == VK_BACK ? 280ULL : 250ULL), std::memory_order_relaxed);
        }
        syncKbFilterMode();
        return;
    }

    // All hotkeys, menu navigation, rebind capture, and camera controls use physical US-QWERTY
    // scancode positions so bindings work identically on AZERTY, QWERTZ, ABNT2, Cyrillic, etc.
    key = physKey;

    const DWORD kMenuStart  = g_keys.menuStart.load(std::memory_order_relaxed);
    const DWORD kEndScene   = g_keys.endScene.load(std::memory_order_relaxed);
    const DWORD kFreeCam    = g_keys.freeCam.load(std::memory_order_relaxed);
    const DWORD kSpeedDown  = g_keys.speedDown.load(std::memory_order_relaxed);
    const DWORD kSpeedUp    = g_keys.speedUp.load(std::memory_order_relaxed);
    const DWORD kAlignMenu  = g_keys.alignMenu.load(std::memory_order_relaxed);
    const DWORD kSearchMenu = g_keys.searchMenu.load(std::memory_order_relaxed);
    const DWORD kAutoMode   = g_keys.autoMode.load(std::memory_order_relaxed);
    const DWORD kPullout      = g_keys.pullout.load(std::memory_order_relaxed);
    const DWORD kToggleHud    = g_keys.toggleHud.load(std::memory_order_relaxed);
    const DWORD kCinematicCam = g_keys.cinematicCam.load(std::memory_order_relaxed);
    const DWORD kHideAllUi    = g_keys.hideAllUi.load(std::memory_order_relaxed);
    const DWORD kPhotoMode    = g_keys.photoMode.load(std::memory_order_relaxed);
    const DWORD kAutoLight    = g_keys.autoLight.load(std::memory_order_relaxed);

    // ---- 0b. Master Hide/Show ALL UI key (default 'H'; works even when a menu is open) ----
    if (!isUpNow && !wasDownBefore && kHideAllUi != 0 && key == kHideAllUi &&
        g_ui.rebindCaptureIndex() < 0) {
        g_ui.toggleAllUiHidden();
        syncKbFilterMode();
        return;
    }

    // ---- 1. Primary Menu / Start / Solo-Hold / RAlt+Dump key (default ';') ----
    if (kMenuStart != 0 && key == kMenuStart) {
        if (isUpNow) {
            const ULONGLONG downTick = g_menuKeyDownTick.exchange(0, std::memory_order_relaxed);
            const bool holdFired     = g_menuKeyHoldFired.exchange(false, std::memory_order_relaxed);
            if (downTick != 0 && !holdFired && !inScene && !g_ui.isMenuOpen()) {
                g_sigOpenStartMenu.store(true, std::memory_order_relaxed);
            }
            return;
        }
        if (wasDownBefore) return;

        // Right Alt + keyMenuStart -> Dump live player skeleton JSON
        const bool rAltDown = (GetAsyncKeyState(VK_RMENU) & 0x8000) != 0;
        if (isWithAlt || rAltDown) {
            g_ui.pushCommand({ui::UiCommandType::DUMP_SKELETON});
            return;
        }

        if (menuOpen || inScene) {
            const bool wasOpen = menuOpen;
            g_ui.toggleMainMenu();
            if (!wasOpen && g_ui.isMenuOpen()) {
                g_needLangRefresh.store(true, std::memory_order_release);
            }
            syncKbFilterMode();
        } else {
            // Start tap-vs-hold timer (1.0s hold -> immediate 1P Solo; release < 1.0s -> Start Menu)
            g_menuKeyHoldFired.store(false, std::memory_order_relaxed);
            g_menuKeyDownTick.store(GetTickCount64(), std::memory_order_relaxed);
        }
        return;
    }

    if (isUpNow) return;

    // ---- 1b. Blind scene-transition navigation while Hide-All-UI is active in a scene ----
    if (!menuOpen && inScene && g_ui.isAllUiHidden()) {
        if (g_ui.handleBlindSceneKey(key, false)) {
            return;
        }
    }

    // ---- 2. Active Menu Navigation (Arrows / Enter / Backspace / Esc / Gamepad) ----
    if (menuOpen) {
        // 2a. Keybind capture: while rebinding, the next fresh key press becomes the new bind.
        const int capIdx = g_ui.rebindCaptureIndex();
        if (capIdx >= 0) {
            if (!wasDownBefore) {
                if (key == VK_ESCAPE) {
                    g_ui.cancelRebindCapture();
                } else {
                    g_ui.applyRebindCapture(key);
                }
            }
            return;  // swallow all keys while capturing a bind
        }

        // 2b. OS auto-repeat of a nav key: swallow it ONLY while pollNavAutoRepeat() is already driving this key.
        // If g_navRepeatKey was cleared or never armed, let this press through and arm auto-repeat so holding works reliably.
        const bool navRepeatable = isRepeatableNavKey(key);
        if (navRepeatable && wasDownBefore && g_navRepeatKey.load(std::memory_order_relaxed) == key) return;

        if (g_ui.handleMenuKey(key, false)) {
            if (navRepeatable) {
                const ULONGLONG now = GetTickCount64();
                g_navRepeatKey.store(key, std::memory_order_relaxed);
                g_navRepeatRawKey.store(rawKey, std::memory_order_relaxed);
                g_navRepeatStartMs.store(now, std::memory_order_relaxed);
                g_navRepeatNextMs.store(now + 250ULL, std::memory_order_relaxed);  // initial hold delay
            }
            syncKbFilterMode();
            return;
        }
    }

    // ---- 3. In-Scene Hotkeys (STRICTLY active only while a scene is running!) ----
    if (!inScene) return;

    if (kEndScene != 0 && key == kEndScene && !wasDownBefore) {
        g_ui.pushCommand({ui::UiCommandType::END_SCENE});
        return;
    }
    if (kFreeCam != 0 && key == kFreeCam && !wasDownBefore) {
        g_ui.pushCommand({ui::UiCommandType::TOGGLE_FREECAM});
        return;
    }
    if (kCinematicCam != 0 && key == kCinematicCam && !wasDownBefore) {
        const bool shiftDown = (GetAsyncKeyState(VK_SHIFT) & 0x8000) != 0;
        ui::UiCommand cmd{};
        cmd.type     = ui::UiCommandType::TOGGLE_CINEMATIC_CAM;
        cmd.intValue = shiftDown ? -1 : +1;
        g_ui.pushCommand(std::move(cmd));
        return;
    }
    if (kPhotoMode != 0 && key == kPhotoMode && !wasDownBefore) {
        g_ui.pushCommand({ui::UiCommandType::TOGGLE_PHOTOMODE});
        return;
    }
    if (kAutoLight != 0 && key == kAutoLight && !wasDownBefore) {
        const bool shiftDown = (GetAsyncKeyState(VK_SHIFT) & 0x8000) != 0;
        if (shiftDown) {
            g_sigTogglePhotoStudio.store(true, std::memory_order_relaxed);
        } else {
            ui::UiCommand cmd{};
            cmd.type   = ui::UiCommandType::LIGHT_SET_AUTO;
            cmd.subArg = 0;
            cmd.intArg = +1;
            g_ui.pushCommand(std::move(cmd));
        }
        return;
    }
    if (kSpeedDown != 0 && key == kSpeedDown) {
        if (g_photoFrozen.load(std::memory_order_relaxed)) {
            ui::UiCommand cmd{};
            cmd.type     = ui::UiCommandType::PHOTO_STEP_FRAME;
            cmd.floatArg = -0.05f;
            g_ui.pushCommand(std::move(cmd));
        } else {
            g_ui.pushCommand({ui::UiCommandType::SPEED_DELTA, -1});
        }
        return;
    }
    if (kSpeedUp != 0 && key == kSpeedUp) {
        if (g_photoFrozen.load(std::memory_order_relaxed)) {
            ui::UiCommand cmd{};
            cmd.type     = ui::UiCommandType::PHOTO_STEP_FRAME;
            cmd.floatArg = +0.05f;
            g_ui.pushCommand(std::move(cmd));
        } else {
            g_ui.pushCommand({ui::UiCommandType::SPEED_DELTA, +1});
        }
        return;
    }
    if (kAlignMenu != 0 && key == kAlignMenu && !wasDownBefore) {
        g_sigToggleAlignMenu.store(true, std::memory_order_relaxed);
        return;
    }
    if (kSearchMenu != 0 && key == kSearchMenu && !wasDownBefore) {
        g_sigToggleSearchMenu.store(true, std::memory_order_relaxed);
        return;
    }
    if (kAutoMode != 0 && key == kAutoMode && !wasDownBefore) {
        g_ui.pushCommand({ui::UiCommandType::TOGGLE_AUTOMODE});
        return;
    }
    if (kPullout != 0 && key == kPullout && !wasDownBefore) {
        g_ui.pushCommand({ui::UiCommandType::TRIGGER_PULLOUT});
        return;
    }
    if (kToggleHud != 0 && key == kToggleHud && !wasDownBefore) {
        g_hudVisible.store(!g_hudVisible.load(std::memory_order_relaxed), std::memory_order_relaxed);
        g_ui.toggleHud();
        syncKbFilterMode();
        return;
    }

    // ---- 4. FreeCam & Cinematic/POV Extra Controls (ONLY when Menu CLOSED) ----
    if (g_freeCamActive.load(std::memory_order_relaxed) && !menuOpen) {
        if ((key == VK_TAB || key == 'O') && !wasDownBefore) {
            g_sigToggleFreeCamOrbit.store(true, std::memory_order_relaxed);
            return;
        }
        if (key == VK_OEM_4) {  // '[' -> zoom in (narrow FOV)
            g_sigFreeCamFovStep.fetch_sub(1, std::memory_order_relaxed);
            return;
        }
        if (key == VK_OEM_6) {  // ']' -> zoom out (widen FOV)
            g_sigFreeCamFovStep.fetch_add(1, std::memory_order_relaxed);
            return;
        }
        if (key == 'N') {       // 'N' -> Dutch angle roll left
            g_sigFreeCamRollStep.fetch_sub(1, std::memory_order_relaxed);
            return;
        }
        if (key == 'M') {       // 'M' -> Dutch angle roll right
            g_sigFreeCamRollStep.fetch_add(1, std::memory_order_relaxed);
            return;
        }
        if (key == '0' && !wasDownBefore) {  // '0' -> reset roll to 0°
            g_sigFreeCamRollReset.store(true, std::memory_order_relaxed);
            return;
        }
    } else if (g_cineCamActive.load(std::memory_order_relaxed) && !menuOpen) {
        if ((key == VK_TAB || key == 'O') && !wasDownBefore) {
            g_sigCineNextShot.store(true, std::memory_order_relaxed);
            return;
        }
        if (key == VK_OEM_4) {  // '[' -> narrow FOV
            g_sigCineFovStep.fetch_sub(1, std::memory_order_relaxed);
            return;
        }
        if (key == VK_OEM_6) {  // ']' -> widen FOV
            g_sigCineFovStep.fetch_add(1, std::memory_order_relaxed);
            return;
        }
    }
}

// Queries LOCALIZATION::GET_CURRENT_LANGUAGE() strictly on scriptMain (on startup and on menu open).
static void refreshDetectedLanguageFromGame() {
    uint32_t rawVal = 0u;
    const bool ok = nat::getCurrentLanguageSafe(rawVal);
    if (!g_hasLastGtaLang || rawVal != g_lastGtaLangVal) {
        g_hasLastGtaLang = true;
        g_lastGtaLangVal = rawVal;
        const i18n::Lang det = i18n::initDetectedLanguage(rawVal, ok);
        const i18n::Lang act = i18n::applyConfigLanguage(g_cfg.language);
        logf("Localization: gtaVal=0x%08X (ok=%d) detected=%s cfg='%s' active=%s",
             rawVal, ok ? 1 : 0, i18n::langCode(det), g_cfg.language, i18n::langCode(act));
        g_viewDirty = true;
    }
}

// ============================================================================
//  Gamepad / Controller Per-Tick Handler (runs strictly on scriptMain fiber)
// ============================================================================
static bool      g_wantedSuppressedActive = false;
static int       g_savedMaxWantedLevel    = 5;
static ULONGLONG g_lastWantedApplyMs      = 0;

static void tickWantedSuppression(bool sceneActive, ULONGLONG nowMs) {
    const bool wantSuppress = sceneActive && g_cfg.suppressWantedInScene;
    const Ped  player       = nat::playerPedId();
    if (wantSuppress) {
        if (!g_wantedSuppressedActive) {
            const int curMax = nat::getMaxWantedLevel();
            g_savedMaxWantedLevel    = (curMax >= 1 && curMax <= 5) ? curMax : 5;
            g_wantedSuppressedActive = true;
            g_lastWantedApplyMs      = 0;
        }
        if (g_lastWantedApplyMs == 0 || (nowMs - g_lastWantedApplyMs) >= 500ULL) {
            g_lastWantedApplyMs = nowMs;
            nat::setMaxWantedLevel(0);
            nat::setDisablePlayerWantedLevel(player, true);
            nat::setPoliceIgnorePlayer(player, true);
            nat::clearPlayerWantedLevel(player);
        }
    } else if (g_wantedSuppressedActive) {
        nat::setDisablePlayerWantedLevel(player, false);
        nat::setPoliceIgnorePlayer(player, false);
        nat::setMaxWantedLevel(g_savedMaxWantedLevel);
        g_wantedSuppressedActive = false;
        g_lastWantedApplyMs      = 0;
    }
}

static void tickGamepad(uint64_t nowMs) {
    g_gamepadCamAxes = {};
    const gamepad::GamepadFrame gf = g_gamepad.poll(
        nowMs, g_cfg.gamepadEnabled, g_cfg.gamepadMenuChord,
        g_cfg.gamepadDeadzone, g_cfg.gamepadInvertY, g_cfg.gamepadEndSceneBind);

    const bool menuOpen = g_ui.isMenuOpen();
    const bool inScene  = g_thread.isActive();

    // ---- 1. Suppress conflicting GTA native & launcher-layer controls when OStim UI or FreeCam is active ----
    // Must run even when no gamepad is connected: under LARP/LMB/VODKA, the layer translates keyboard
    // keys (e.g. Up Arrow -> DPAD_UP -> in-game phone, WASD -> move, Enter/B -> melee) into pad actions
    // outside game.exe/SDL3.dll IAT. Hold suppression for a brief 150ms grace window after menu close so
    // the closing key/button press cannot bleed into a punch or phone open on the exit frame.
    static bool s_wasMenuOpenForBlock = false;
    static uint64_t s_menuCloseBlockUntilMs = 0;
    if (menuOpen) {
        s_wasMenuOpenForBlock = true;
        s_menuCloseBlockUntilMs = 0;
    } else if (s_wasMenuOpenForBlock) {
        s_wasMenuOpenForBlock = false;
        s_menuCloseBlockUntilMs = nowMs + 150ULL;
    }
    const bool inCloseGrace = (!menuOpen && s_menuCloseBlockUntilMs != 0 && nowMs < s_menuCloseBlockUntilMs);

    const bool blockFullKeyboard = (menuOpen && (g_ui.isTextInputActive() || g_ui.rebindCaptureIndex() >= 0)) ||
                                   (inScene && g_freeCam.isActive());
    if (blockFullKeyboard) {
        g_gamepad.blockViceHookInput(1u | 2u);  // VH_BLOCK_KEYBOARD | VH_BLOCK_PAD_NAV
        nat::disableAllControlActions(0);
    } else if (menuOpen || inCloseGrace) {
        // Keep keyboard movement keys (WASD, sprint, jump, driving) free while browsing OStim menus;
        // only block pad-nav (phone/radar/HUD) + conflicting combat/interact actions (or full pad if a controller is connected).
        g_gamepad.blockViceHookInput(2u);  // VH_BLOCK_PAD_NAV only (do NOT set VH_BLOCK_KEYBOARD!)
        if (gf.connected) {
            nat::disableAllControlActions(0);
        } else {
            nat::disableMenuNavConflictActions(0);
        }
    }

    if (!gf.connected) {
        if (cam_hook::isInstalled()) {
            cam_hook::publishGamepadAxes(false, 0.0f, 0.0f, 0.0f, 0.0f, 0.0f, 0.0f, g_cfg.gamepadStickSensitivity);
        }
        return;
    }

    // ---- 2. Menu Open Chord (default LB+RB; configurable in OStimGTA.ini) ----
    if (gf.menuChordHoldFired && !inScene && !menuOpen) {
        start1PSolo(nullptr);
        g_viewDirty = true;
    } else if (gf.menuChordJustPressed && (menuOpen || inScene)) {
        const bool wasOpen = menuOpen;
        g_ui.toggleMainMenu();
        if (!wasOpen && g_ui.isMenuOpen()) {
            g_needLangRefresh.store(true, std::memory_order_release);
        }
        syncKbFilterMode();
        g_viewDirty = true;
        if (cam_hook::isInstalled()) {
            cam_hook::publishGamepadAxes(false, 0.0f, 0.0f, 0.0f, 0.0f, 0.0f, 0.0f, g_cfg.gamepadStickSensitivity);
        }
        return;
    } else if (gf.menuChordTap && !inScene && !menuOpen) {
        g_sigOpenStartMenu.store(true, std::memory_order_relaxed);
        g_viewDirty = true;
        return;
    }

    // ---- 3. Blind scene-transition navigation while Hide-All-UI is active in-scene ----
    if (!menuOpen && inScene && g_ui.isAllUiHidden()) {
        if (gf.navUp)   g_ui.handleBlindSceneKey(VK_GAMEPAD_DPAD_UP, false);
        if (gf.navDown) g_ui.handleBlindSceneKey(VK_GAMEPAD_DPAD_DOWN, false);
        if (gf.justPressed & gamepad::kBtnA) g_ui.handleBlindSceneKey(VK_GAMEPAD_A, false);
    }

    // ---- 4. Active Menu Navigation ----
    if (menuOpen) {
        static uint64_t s_lastGpMenuMs = 0;
        const float gpDtSec = (s_lastGpMenuMs > 0 && nowMs > s_lastGpMenuMs && (nowMs - s_lastGpMenuMs) < 250ULL)
                                  ? (static_cast<float>(nowMs - s_lastGpMenuMs) * 0.001f)
                                  : 0.016f;
        s_lastGpMenuMs = nowMs;

        bool consumed = false;
        const bool lbHeld = (gf.held & gamepad::kBtnLeftShoulder) != 0;
        const bool rbHeld = (gf.held & gamepad::kBtnRightShoulder) != 0;
        const bool inAlignMenu = (g_ui.currentPanel() == ui::UiPanel::ALIGN_MENU);

        // Smooth analog stick control for alignment & menu sliders (VISF-style)
        const bool analogConsumed = g_ui.handleGamepadAnalogMenu(gf.lx, gf.ly, gf.rx, gf.ry, gf.lt, gf.rt, lbHeld, rbHeld, gpDtSec);
        if (analogConsumed) {
            consumed = true;
        }

        auto sendNav = [&](DWORD vk) {
            if (g_ui.handleMenuKey(vk, false)) consumed = true;
        };
        if (gf.navUp)    sendNav(VK_GAMEPAD_DPAD_UP);
        if (gf.navDown)  sendNav(VK_GAMEPAD_DPAD_DOWN);
        // In ALIGN_MENU, suppress digital Left-Stick Left/Right while smooth analog Left Stick X is driving an axis
        const bool suppressStickLR = inAlignMenu && analogConsumed && (std::fabs(gf.lx) > 0.15f) &&
                                     ((gf.held & (gamepad::kBtnDpadLeft | gamepad::kBtnDpadRight)) == 0);
        if (!suppressStickLR) {
            if (gf.navLeft)  sendNav(VK_GAMEPAD_DPAD_LEFT);
            if (gf.navRight) sendNav(VK_GAMEPAD_DPAD_RIGHT);
        }

        if (gf.justPressed & gamepad::kBtnA) sendNav(VK_GAMEPAD_A);
        if (gf.justPressed & gamepad::kBtnB) sendNav(VK_GAMEPAD_B);
        if (gf.justPressed & gamepad::kBtnX) sendNav(VK_GAMEPAD_X);
        if (gf.justPressed & gamepad::kBtnY) sendNav(VK_GAMEPAD_Y);
        if (gf.justPressed & gamepad::kBtnLeftShoulder)  sendNav(VK_GAMEPAD_LEFT_SHOULDER);
        if (gf.justPressed & gamepad::kBtnRightShoulder) sendNav(VK_GAMEPAD_RIGHT_SHOULDER);

        if (gf.ltRepeat && !inAlignMenu) {
            if (g_ui.currentPanel() == ui::UiPanel::SEARCH_MENU) {
                sendNav(VK_GAMEPAD_LEFT_TRIGGER);
            } else if (inScene) {
                g_ui.pushCommand({ui::UiCommandType::SPEED_DELTA, -1});
                consumed = true;
            }
        }
        if (gf.rtRepeat && !inAlignMenu) {
            if (g_ui.currentPanel() == ui::UiPanel::SEARCH_MENU) {
                sendNav(VK_GAMEPAD_RIGHT_TRIGGER);
            } else if (inScene) {
                g_ui.pushCommand({ui::UiCommandType::SPEED_DELTA, +1});
                consumed = true;
            }
        }

        if (consumed) {
            syncKbFilterMode();
            g_viewDirty = true;
        }
        if (cam_hook::isInstalled()) {
            cam_hook::publishGamepadAxes(false, 0.0f, 0.0f, 0.0f, 0.0f, 0.0f, 0.0f, g_cfg.gamepadStickSensitivity);
        }
        return;
    }

    // ---- 5. Active Scene Controls (STRICTLY when menu is CLOSED) ----
    static bool     s_gpQuickAlignActive = false;
    static uint64_t s_lastGpQaMs         = 0;
    if (!inScene) {
        s_gpQuickAlignActive = false;
        if (cam_hook::isInstalled()) {
            cam_hook::publishGamepadAxes(false, 0.0f, 0.0f, 0.0f, 0.0f, 0.0f, 0.0f, g_cfg.gamepadStickSensitivity);
        }
        return;
    }

    // Deliberate End Scene: LB+B chord OR View/Back hold >= 0.8s
    if (gf.endSceneChordPressed || gf.backHoldFired) {
        s_gpQuickAlignActive = false;
        g_ui.pushCommand({ui::UiCommandType::END_SCENE});
        g_viewDirty = true;
        return;
    }

    const bool inFreeCam = g_freeCam.isActive();

    // ---- 5a. VISF-Style Quick-Alignment while OSD menu is closed ----
    if (inFreeCam || g_cfg.gamepadQuickAlignMode != gamepad::kQuickAlignToggle) {
        s_gpQuickAlignActive = false;
    }
    if (!inFreeCam && g_cfg.gamepadQuickAlignMode != gamepad::kQuickAlignOff) {
        const float qaDtSec = (s_lastGpQaMs > 0 && nowMs > s_lastGpQaMs && (nowMs - s_lastGpQaMs) < 250ULL)
                                  ? (static_cast<float>(nowMs - s_lastGpQaMs) * 0.001f)
                                  : 0.016f;
        s_lastGpQaMs = nowMs;

        if (g_cfg.gamepadQuickAlignMode == gamepad::kQuickAlignToggle) {
            if (gf.quickAlignChordPressed) {
                s_gpQuickAlignActive = !s_gpQuickAlignActive;
                const bool ru = (i18n::getLang() == i18n::Lang::RU);
                if (!s_gpQuickAlignActive) {
                    setBanner(ru ? "Быстрое выравнивание выкл." : "Quick Align OFF", 1600ULL, false);
                }
            } else if (s_gpQuickAlignActive && (gf.justPressed & gamepad::kBtnB)) {
                s_gpQuickAlignActive = false;
                const bool ru = (i18n::getLang() == i18n::Lang::RU);
                setBanner(ru ? "Быстрое выравнивание выкл." : "Quick Align OFF", 1600ULL, false);
                return;
            }
            if (s_gpQuickAlignActive) {
                g_gamepad.blockViceHookInput(2u);
                std::string status;
                const bool rbHeld = (gf.held & gamepad::kBtnRightShoulder) != 0;
                const bool dL = (gf.justPressed & gamepad::kBtnDpadLeft) != 0;
                const bool dR = (gf.justPressed & gamepad::kBtnDpadRight) != 0;
                const bool dU = (gf.justPressed & gamepad::kBtnDpadUp) != 0;
                const bool dD = (gf.justPressed & gamepad::kBtnDpadDown) != 0;
                const bool bA = (gf.justPressed & gamepad::kBtnA) != 0;
                const bool bY = (gf.justPressed & gamepad::kBtnY) != 0;
                if (g_ui.handleGamepadQuickAlign(gf.lx, gf.ly, gf.rx, gf.ry, gf.lt, gf.rt,
                                                 rbHeld, /*holdMode=*/false,
                                                 dL, dR, dU, dD, bA, bY, qaDtSec, status)) {
                    g_viewDirty = true;
                }
                if (!status.empty()) setBanner(status, 350ULL, false);
                if (cam_hook::isInstalled()) {
                    cam_hook::publishGamepadAxes(false, 0.0f, 0.0f, 0.0f, 0.0f, 0.0f, 0.0f, g_cfg.gamepadStickSensitivity);
                }
                return;
            }
        } else if (g_cfg.gamepadQuickAlignMode == gamepad::kQuickAlignHold) {
            const bool lbHeld = (gf.held & gamepad::kBtnLeftShoulder) != 0;
            if (lbHeld && !gf.menuChordHeld) {
                g_gamepad.blockViceHookInput(2u);
                std::string status;
                const bool rbHeld = (gf.held & gamepad::kBtnRightShoulder) != 0;
                const bool dL = (gf.justPressed & gamepad::kBtnDpadLeft) != 0;
                const bool dR = (gf.justPressed & gamepad::kBtnDpadRight) != 0;
                if (g_ui.handleGamepadQuickAlign(gf.lx, gf.ly, gf.rx, gf.ry, gf.lt, gf.rt,
                                                 rbHeld, /*holdMode=*/true,
                                                 dL, dR, false, false, false, false, qaDtSec, status)) {
                    g_viewDirty = true;
                }
                if (!status.empty()) setBanner(status, 350ULL, false);
                if (cam_hook::isInstalled()) {
                    cam_hook::publishGamepadAxes(false, 0.0f, 0.0f, 0.0f, 0.0f, 0.0f, 0.0f, g_cfg.gamepadStickSensitivity);
                }
                return;
            }
        }
    }

    // Speed Down / Up (or frame step in frozen PhotoMode)
    if (gamepad::isSpeedDownPressed(gf, g_cfg.gamepadBindSpeed, inFreeCam)) {
        if (g_photoFrozen.load(std::memory_order_relaxed)) {
            ui::UiCommand cmd{};
            cmd.type     = ui::UiCommandType::PHOTO_STEP_FRAME;
            cmd.floatArg = -0.05f;
            g_ui.pushCommand(std::move(cmd));
        } else {
            g_ui.pushCommand({ui::UiCommandType::SPEED_DELTA, -1});
        }
        g_viewDirty = true;
    }
    if (gamepad::isSpeedUpPressed(gf, g_cfg.gamepadBindSpeed, inFreeCam)) {
        if (g_photoFrozen.load(std::memory_order_relaxed)) {
            ui::UiCommand cmd{};
            cmd.type     = ui::UiCommandType::PHOTO_STEP_FRAME;
            cmd.floatArg = +0.05f;
            g_ui.pushCommand(std::move(cmd));
        } else {
            g_ui.pushCommand({ui::UiCommandType::SPEED_DELTA, +1});
        }
        g_viewDirty = true;
    }
    if (gamepad::isActionBindPressed(gf, g_cfg.gamepadBindAutoMode)) {
        g_ui.pushCommand({ui::UiCommandType::TOGGLE_AUTOMODE});
        g_viewDirty = true;
    }
    if (gamepad::isActionBindPressed(gf, g_cfg.gamepadBindPullout)) {
        g_ui.pushCommand({ui::UiCommandType::TRIGGER_PULLOUT});
        g_viewDirty = true;
    }
    if (gamepad::isActionBindPressed(gf, g_cfg.gamepadBindToggleHud)) {
        g_ui.toggleHud();
        g_viewDirty = true;
    }

    if (inFreeCam) {
        // FreeCam analog axes: Left Stick move/pan, Right Stick look/orbit, LT/RT down/up (LB+LT/RT FOV)
        const bool lbHeld = (gf.held & gamepad::kBtnLeftShoulder) != 0;
        g_gamepadCamAxes.active   = true;
        g_gamepadCamAxes.sens     = g_cfg.gamepadStickSensitivity;
        g_gamepadCamAxes.moveFwd  = gf.ly;
        g_gamepadCamAxes.moveSide = gf.lx;
        g_gamepadCamAxes.moveUp   = lbHeld ? 0.0f : (gf.rt - gf.lt);
        g_gamepadCamAxes.lookX    = gf.rx;
        g_gamepadCamAxes.lookY    = gf.ry;
        g_gamepadCamAxes.fovRate  = lbHeld ? (gf.rt - gf.lt) : 0.0f;

        if (gf.justPressed & gamepad::kBtnY) {
            g_sigToggleFreeCamOrbit.store(true, std::memory_order_relaxed);
            g_viewDirty = true;
        }
        if ((gf.justPressed & gamepad::kBtnB) ||
            gamepad::isActionBindPressed(gf, g_cfg.gamepadBindFreeCam)) {
            g_ui.pushCommand({ui::UiCommandType::TOGGLE_FREECAM});
            g_viewDirty = true;
        }
    } else {
        // Normal Scene / Cinematic / POV mode
        if (gamepad::isActionBindPressed(gf, g_cfg.gamepadBindFreeCam)) {
            g_ui.pushCommand({ui::UiCommandType::TOGGLE_FREECAM});
            g_viewDirty = true;
        }
        if (gamepad::isActionBindPressed(gf, g_cfg.gamepadBindCineCam)) {
            ui::UiCommand cmd{};
            cmd.type     = ui::UiCommandType::TOGGLE_CINEMATIC_CAM;
            cmd.intValue = +1;
            g_ui.pushCommand(std::move(cmd));
            g_viewDirty = true;
        }
        if (gamepad::isActionBindPressed(gf, g_cfg.gamepadBindSwapRoles)) {
            g_ui.pushCommand({ui::UiCommandType::SWAP_ROLES, +1});
            g_viewDirty = true;
        }
        if (gamepad::isActionBindPressed(gf, g_cfg.gamepadBindSearchMenu)) {
            g_sigToggleSearchMenu.store(true, std::memory_order_relaxed);
            g_viewDirty = true;
        }

        // Right Stick POV glance look when First-Person POV is active
        if (g_cineCam.isActive() && g_cineCam.mode() == CineMode::FirstPersonPOV) {
            g_gamepadCamAxes.active = true;
            g_gamepadCamAxes.sens   = g_cfg.gamepadStickSensitivity;
            g_gamepadCamAxes.lookX  = gf.rx;
            g_gamepadCamAxes.lookY  = gf.ry;
        }
    }

    if (cam_hook::isInstalled()) {
        cam_hook::publishGamepadAxes(g_gamepadCamAxes.active,
                                     g_gamepadCamAxes.moveFwd, g_gamepadCamAxes.moveSide, g_gamepadCamAxes.moveUp,
                                     g_gamepadCamAxes.lookX, g_gamepadCamAxes.lookY, g_gamepadCamAxes.fovRate,
                                     g_gamepadCamAxes.sens);
    }
}

// ============================================================================
//  Fiber 1: Core Game Logic, Native Calls & Simulation (scriptMain)
// ============================================================================
#include "external_api_engine.inc"

static void scriptMainImpl() {
    g_gameDir = dirOfModule(GetModuleHandleW(nullptr));
    g_dllDir  = normalizePluginDir(dirOfModule(g_module));

    // 1. Load / auto-create OStimGTA.ini & resolve asset root
    g_cfg.loadFromIni(g_dllDir, g_gameDir);
    {
        const std::string iniDir = !g_dllDir.empty() ? g_dllDir : g_gameDir;
        g_userUndressPresets = vsu::loadUserUndressPresets(iniDir + "\\OStimGTA_undress_presets.ini");
    }

    // 1b. Detect GTA VI language strictly on scriptMain fiber (fallback: Windows UI -> EN)
    g_hasLastGtaLang = false;
    g_lastGtaLangVal = 0u;
    refreshDetectedLanguageFromGame();

    applyAllConfigToEngines();

    // 2. Initialize skeleton engine (validates 1.0.2.1 fingerprint & signatures; pose hook stays lazy!)
    const uintptr_t gameBase = reinterpret_cast<uintptr_t>(getGameBase());
    g_engineReady            = skel::init(gameBase, g_cfg.allowSignatureResolve);
    if (!g_engineReady && addr::g_resolution.decision == addr::Decision::SignatureResolved) {
        addr::g_resolution.decision = addr::Decision::Refused;  // validation failed: trust none of the addresses
    }
#if !defined(OSTIM_PENGVIN)
    bool camHookAttempted = true;
    if (g_engineReady) {
        const bool camHookOk = cam_hook::install(gameBase);
        const uintptr_t updIdxAddr = cam_hook::getUpdateBufIdxAddr();
        const uintptr_t renIdxAddr = cam_hook::getRenderBufIdxAddr();
        const uintptr_t vpBufAddr  = cam_hook::getBufferedViewportsAddr();
        if (updIdxAddr) {
            skel::g_ocumUpdateBufIdxAddr.store(updIdxAddr, std::memory_order_release);
        }
        logf("CamPerFrameHook: installed=%d (rva=0x%08X) renderDl=%d (rva=0x%08X) vpBuf=0x%llX updIdx=0x%llX renIdx=0x%llX",
             camHookOk ? 1 : 0, cam_hook::kCamUpdateRva,
             cam_hook::isRenderDlInstalled() ? 1 : 0, cam_hook::kRenderDrawListRva,
             static_cast<unsigned long long>(vpBufAddr ? (vpBufAddr - gameBase) : 0u),
             static_cast<unsigned long long>(updIdxAddr ? (updIdxAddr - gameBase) : 0u),
             static_cast<unsigned long long>(renIdxAddr ? (renIdxAddr - gameBase) : 0u));
    }
    ocum_gfx::D3D12FluidRenderer::instance().install(&logLine);
    ocum_gfx::D3D12FluidRenderer::instance().setRenderFrameSeqCallback(&cam_hook::getLatestRenderFrameSeq);
    cam_hook::setPostSceneZoneCaptureCallback(
        [](double nowQpcSec, cam_hook::RenderFrameZonePod* outPods, int maxPods) -> int {
            return g_phys.capturePostSceneRenderZones(nowQpcSec, outPods, maxPods);
        });
    ocum_gfx::D3D12FluidRenderer::instance().setPresentSyncCallback(
        [](ocum_gfx::FluidFrameCB& cb, ocum_gfx::FluidCamState& ioCam,
           const ocum_gfx::FluidPrimSyncMeta* /*meta*/, int& count, uint64_t recordedRtSeq) {
            // 1. PRIMARY (v7.10+): Read EXACT Frame-K Render-Thread snapshot captured on entry to
            //    dlDrawListMgr::RenderDrawList (0x043C38A0) BEFORE FlipRenderBufIdx (0x023CF3E0) flips g_renderBufferIndex!
            //    Pairs gViewProj + exact Frame-K qpcSec + exact same-frame skeleton bones bit-for-bit with gSceneDepth!
            int renderBufSlot = -1;
            cam_hook::RenderedViewportState rvp{};
            cam_hook::RenderFrameZonePod rtActors[skel::kMaxActors]{};
            cam_hook::RenderFrameZonePod rtPostActors[cam_hook::kMaxPostSceneActors]{};
            int rtPostCount = 0;
            uint64_t usedRtSeq = 0u;
            double rtQpcSec = 0.0;
            bool haveRtSnap = cam_hook::readRenderFrameSnapshot(
                recordedRtSeq, rvp, rtActors, &usedRtSeq, &rtQpcSec, rtPostActors, &rtPostCount);
            bool haveVp = haveRtSnap;
            if (!haveVp) {
                haveVp = cam_hook::readRenderThreadViewport(rvp, /*preferRenderSlot=*/true);
            }
            if (haveVp) {
                std::memcpy(ioCam.pos,   rvp.pos,   12);
                std::memcpy(ioCam.right, rvp.right, 12);
                std::memcpy(ioCam.fwd,   rvp.fwd,   12);
                std::memcpy(ioCam.up,    rvp.up,    12);
                ioCam.fovDeg   = rvp.fovDeg;
                ioCam.aspect   = rvp.aspect;
                ioCam.nearClip = rvp.nearClip;
                ioCam.farClip  = rvp.farClip;
                ioCam.shearX   = rvp.shearX;
                ioCam.shearY   = rvp.shearY;
                ioCam.valid    = true;
                renderBufSlot  = rvp.bufSlot;

                // Concise diagnostic telemetry (init + first 4 active motion frames proving RenderDrawList vs live FlipRenderBufIdx delta!)
                static std::atomic<uint32_t> s_vpDiagCount{0u};
                static float s_prevPos[3] = {};
                static float s_prevFwd[3] = {};
                const uint32_t dCnt = s_vpDiagCount.load(std::memory_order_relaxed);
                if (dCnt < 5u) {
                    cam_hook::RenderedViewportState liveRvp{};
                    const bool haveLive = cam_hook::readRenderThreadViewport(liveRvp, /*preferRenderSlot=*/true);
                    float dSnapLiveRen = -1.0f;
                    float angSnapLiveDeg = 0.0f;
                    if (haveLive) {
                        const float dx = liveRvp.pos[0] - rvp.pos[0];
                        const float dy = liveRvp.pos[1] - rvp.pos[1];
                        const float dz = liveRvp.pos[2] - rvp.pos[2];
                        dSnapLiveRen = std::sqrt(dx*dx + dy*dy + dz*dz);
                        const float df = std::clamp(liveRvp.fwd[0]*rvp.fwd[0] + liveRvp.fwd[1]*rvp.fwd[1] + liveRvp.fwd[2]*rvp.fwd[2], -1.0f, 1.0f);
                        angSnapLiveDeg = std::acos(df) * (180.0f / 3.14159265358979323846f);
                    }
                    const float stepPos = (dCnt > 0u)
                        ? std::sqrt((rvp.pos[0]-s_prevPos[0])*(rvp.pos[0]-s_prevPos[0]) +
                                    (rvp.pos[1]-s_prevPos[1])*(rvp.pos[1]-s_prevPos[1]) +
                                    (rvp.pos[2]-s_prevPos[2])*(rvp.pos[2]-s_prevPos[2]))
                        : 0.0f;
                    const float stepAng = (dCnt > 0u)
                        ? std::acos(std::clamp(rvp.fwd[0]*s_prevFwd[0] + rvp.fwd[1]*s_prevFwd[1] + rvp.fwd[2]*s_prevFwd[2], -1.0f, 1.0f)) * (180.0f / 3.14159265358979323846f)
                        : 0.0f;
                    if (dCnt == 0u || dSnapLiveRen > 0.002f || angSnapLiveDeg > 0.15f || stepPos > 0.004f || stepAng > 0.25f) {
                        const uint32_t idx = s_vpDiagCount.fetch_add(1u, std::memory_order_acq_rel);
                        if (idx < 5u) {
                            std::memcpy(s_prevPos, rvp.pos, 12);
                            std::memcpy(s_prevFwd, rvp.fwd, 12);
                            logf("OCumSync[%u]: rtSnap=%d rtLatest=%llu clRec=%llu used=%llu snap(ren=%d,upd=%d) live(ren=%d,upd=%d) |dSnapLive|=%.4fm/%.2fdeg step=%.4fm/%.2fdeg asp=%.4f sh=(%.5f,%.5f) zMask=0x%X/0x%X",
                                 idx, haveRtSnap ? 1 : 0,
                                 static_cast<unsigned long long>(cam_hook::getLatestRenderFrameSeq()),
                                 static_cast<unsigned long long>(recordedRtSeq),
                                 static_cast<unsigned long long>(usedRtSeq),
                                 rvp.renSlot, rvp.updSlot,
                                 haveLive ? liveRvp.renSlot : -1, haveLive ? liveRvp.updSlot : -1,
                                 dSnapLiveRen, angSnapLiveDeg, stepPos, stepAng,
                                 rvp.aspect, rvp.shearX, rvp.shearY,
                                 haveRtSnap ? rtActors[0].validMask : 0u,
                                 haveRtSnap ? rtActors[1].validMask : 0u);
                        }
                    }
                }
            } else {
                // Fallback if buffered viewport globals could not be resolved
                float lPos[3] = {}, lRight[3] = {}, lFwd[3] = {}, lUp[3] = {};
                float lFov = 55.0f;
                if (cam_hook::readLiveRenderCamPose(lPos, lRight, lFwd, lUp, lFov)) {
                    std::memcpy(ioCam.pos,   lPos,   12);
                    std::memcpy(ioCam.right, lRight, 12);
                    std::memcpy(ioCam.fwd,   lFwd,   12);
                    std::memcpy(ioCam.up,    lUp,    12);
                    ioCam.fovDeg = lFov;
                    ioCam.valid  = true;
                }
            }

            // 2. FULL NATIVE RENDER-FPS FLUID SIMULATION + FRAME-K REPACK (v7.24):
            //    Steps falling ballistic drops, queued ejaculation stream segments, viscoelastic hanging
            //    creampie filaments/pendulum/pinch-off/recoil, floor puddle ripples, skin rivulets, and
            //    OSweat rollers on EVERY SINGLE GPU frame (30-120+ FPS instead of 11-16 Hz ViceHook ticks!),
            //    paired 1:1 with the EXACT Frame-K RenderDrawList skeleton snapshot (0-frame lag vs gSceneDepth)!
            const double frameQpcSec = (haveRtSnap && rtQpcSec > 0.0) ? rtQpcSec : skel::math::qpcSeconds();
            const bool frozen = g_photoFrozen.load(std::memory_order_relaxed);
            auto queryZoneBySlot = [&](int slotIdx, int zIdx, phys_rt::ZonePoseInfo& out) -> bool {
                if (slotIdx < 0 || slotIdx >= skel::kMaxActors ||
                    zIdx < 0 || zIdx >= skel::kOcumZoneCount) return false;
                if (haveRtSnap &&
                    (rtActors[slotIdx].validMask & (1u << zIdx)) != 0u) {
                    const auto& za = rtActors[slotIdx];
                    out.pos           = Vector3{za.pos[zIdx][0],   za.pos[zIdx][1],   za.pos[zIdx][2]};
                    out.fwd           = Vector3{za.fwd[zIdx][0],   za.fwd[zIdx][1],   za.fwd[zIdx][2]};
                    out.right         = Vector3{za.right[zIdx][0], za.right[zIdx][1], za.right[zIdx][2]};
                    out.up            = Vector3{za.up[zIdx][0],    za.up[zIdx][1],    za.up[zIdx][2]};
                    out.faceFwdDist   = za.faceFwdDist;
                    out.mouthOpen01   = za.mouthOpen01;
                    out.mouthLocalU   = za.mouthLocalU;
                    out.mouthLocalV   = za.mouthLocalV;
                    out.mouthHalfW    = za.mouthHalfW;
                    out.mouthHalfH    = za.mouthHalfH;
                    out.mouthWorldPos = Vector3{za.mouthWorldPos[0], za.mouthWorldPos[1], za.mouthWorldPos[2]};
                    out.mouthOpenRadM = za.mouthOpenRadM;
                    return true;
                }
                float pos[3] = {}, fwd[3] = {}, right[3] = {}, up[3] = {};
                float faceFwd = 0.074f, mOpen = 0.0f, mU = 0.0f, mV = -0.34f, mHW = 0.0f, mHH = 0.0f;
                float mWorldPos[3] = {}, mOpenRadM = 0.0f;
                if (skel::readLiveOcumZonePose(slotIdx, zIdx, pos, fwd, right, up,
                                               faceFwd, mOpen, mU, mV, mHW, mHH, mWorldPos, &mOpenRadM,
                                               renderBufSlot)) {
                    out.pos           = Vector3{pos[0],   pos[1],   pos[2]};
                    out.fwd           = Vector3{fwd[0],   fwd[1],   fwd[2]};
                    out.right         = Vector3{right[0], right[1], right[2]};
                    out.up            = Vector3{up[0],    up[1],    up[2]};
                    out.faceFwdDist   = faceFwd;
                    out.mouthOpen01   = mOpen;
                    out.mouthLocalU   = mU;
                    out.mouthLocalV   = mV;
                    out.mouthHalfW    = mHW;
                    out.mouthHalfH    = mHH;
                    out.mouthWorldPos = Vector3{mWorldPos[0], mWorldPos[1], mWorldPos[2]};
                    out.mouthOpenRadM = mOpenRadM;
                    return true;
                }
                return false;
            };
            auto queryPostZoneByKey = [&](uint64_t pedKey, int zIdx, phys_rt::ZonePoseInfo& out) -> bool {
                if (!haveRtSnap || rtPostCount <= 0 || zIdx < 0 || zIdx >= skel::kOcumZoneCount) return false;
                for (int pi = 0; pi < rtPostCount; ++pi) {
                    const auto& za = rtPostActors[pi];
                    if (za.pedKey != pedKey) continue;
                    if ((za.validMask & (1u << zIdx)) == 0u) return false;
                    out.pos           = Vector3{za.pos[zIdx][0],   za.pos[zIdx][1],   za.pos[zIdx][2]};
                    out.fwd           = Vector3{za.fwd[zIdx][0],   za.fwd[zIdx][1],   za.fwd[zIdx][2]};
                    out.right         = Vector3{za.right[zIdx][0], za.right[zIdx][1], za.right[zIdx][2]};
                    out.up            = Vector3{za.up[zIdx][0],    za.up[zIdx][1],    za.up[zIdx][2]};
                    out.faceFwdDist   = za.faceFwdDist;
                    out.mouthOpen01   = za.mouthOpen01;
                    out.mouthLocalU   = za.mouthLocalU;
                    out.mouthLocalV   = za.mouthLocalV;
                    out.mouthHalfW    = za.mouthHalfW;
                    out.mouthHalfH    = za.mouthHalfH;
                    out.mouthWorldPos = Vector3{za.mouthWorldPos[0], za.mouthWorldPos[1], za.mouthWorldPos[2]};
                    out.mouthOpenRadM = za.mouthOpenRadM;
                    return true;
                }
                return false;
            };
            g_phys.stepAndPackRenderFrame(frameQpcSec, frozen, ioCam, cb, count,
                                          queryZoneBySlot, queryPostZoneByKey);
        });
#else
    bool camHookAttempted = false;
#endif
    if (g_cfg.dumpSignatureBytes && !g_dllDir.empty()) {
        addr::dumpKnownBytes(gameBase, pjoin(g_dllDir, "OStimGTA_signature_bytes.txt"), &skel::skelLog);
    }

    // 3. Install persistent reload-safe IAT keyboard filter
    const int kbHooked = hooks::kb_filter::install(g_cfg.keyMenuStart);
    hooks::kb_filter::setCustomPredicate(&kbFilterCustomPred);
    hooks::kb_filter::setMode(hooks::kb_filter::FilterMode::None);
    setSceneActiveEnv(false);

    // 4. Configure .oanim LRU cache
    g_animCache.setBaseDirs(g_gameDir, g_dllDir);
    if (!g_cfg.dataDir.empty()) {
        g_animCache.addSearchDir(pjoin(g_cfg.dataDir, "animations"));
    }

    // 5. Load OStim scene graph, actions, translations & animation manifest
    const bool graphOk = g_graph.load(g_cfg.dataDir);
    buildSceneCatalog();

    // 5b. Load OStim facial expressions (needs the graph's action aliases)
    if (!g_cfg.dataDir.empty()) {
        g_exprLib.load(
            pjoin(g_cfg.dataDir, "data/facial expressions"),
            [](const std::string& t) { const ActionDef* ad = g_graph.findAction(t); return ad ? ad->id : t; },
            [](const std::string& msg) { logf("%s", msg.c_str()); });
    }

    // 5c. Baked hand contacts (optional)
    if (!g_cfg.dataDir.empty()) {
        const bool ok = contacts::load(pjoin(g_cfg.dataDir, "data/contact_tracks.bin"));
        logf("Contact tracks: %s", ok ? "loaded" : "not available, hands use per-frame detection only");
    }

    // 6. Load persistent per-(combo, scene, actor) alignment database & appearance presets
    if (!g_cfg.dataDir.empty()) {
        g_seqDir = pjoin(g_cfg.dataDir, "data/sequences");
        reloadSequences();
    }
    g_alignPath = (!g_cfg.dataDir.empty() ? pjoin(g_cfg.dataDir, "alignment.json")
                                          : pjoin(g_dllDir, "OStimGTA_alignment.json"));
    g_alignDB.load(g_alignPath);

    const std::string presetsPath = (!g_cfg.dataDir.empty() ? pjoin(g_cfg.dataDir, "appearance_presets.ini")
                                                            : pjoin(g_dllDir, "appearance_presets.ini"));
    g_appearancePresets.loadPresets(presetsPath);

    const std::string savedCharsPath = (!g_cfg.dataDir.empty() ? pjoin(g_cfg.dataDir, "saved_characters.ini")
                                                               : pjoin(g_dllDir, "saved_characters.ini"));
    g_savedChars.load(savedCharsPath);

    const std::string castPresetsPath = (!g_cfg.dataDir.empty() ? pjoin(g_cfg.dataDir, "scene_cast_presets.ini")
                                                                : pjoin(g_dllDir, "scene_cast_presets.ini"));
    g_castPresets.load(castPresetsPath);

    // 6b. Detect VicePeds custom imported characters (carrier-garment protection + Actors Menu)
    const std::string vpGendersPath = (!g_cfg.dataDir.empty() ? pjoin(g_cfg.dataDir, "vicepeds_genders.ini")
                                                              : pjoin(g_dllDir, "vicepeds_genders.ini"));
    vicepeds::loadGenderOverrides(vpGendersPath);
    if (vicepeds::reload(g_dllDir, g_gameDir)) {
        logf("VicePeds detected: loaded=%zu adultMenu=%zu jasonReplaced=%d luciaReplaced=%d",
             vicepeds::totalLoadedCount(),
             vicepeds::adultCharacters().size(),
             vicepeds::jasonReplaced() ? 1 : 0,
             vicepeds::luciaReplaced() ? 1 : 0);
    }

    // 7. Initialize zero-external-lib XAudio2 3D WAV engine & push full config to all engines
    const bool audioOk = g_audio.init(g_cfg.dataDir);
    g_gamepad.init(pjoin(g_dllDir, "OStimGTA_gamepad_inject.json"),
                   [](const char* msg) { logf("%s", msg); });
    applyAllConfigToEngines();

    const auto& ls = g_graph.loadStats();
    logf("OStimGTA v5.8.0.1 initialized: host=%s hookVer=0x%06X ver=%u base=0x%llX engineOk=%d kbFilter=%d llMouse=%d forceFallback=%d dllDir='%s' dataDir='%s' "
         "scenes=%zu(playable=%zu) actions=%zu anims=%zu(manifest=%zu disk=%zu missing=%zu) trans=%zu audio=%d(%zu wavs, %zu voicepacks)",
         detectModLoaderHost(),
         getHookVersion(),
         getGameVersion(),
         static_cast<unsigned long long>(gameBase),
         g_engineReady ? 1 : 0,
         kbHooked,
         hooks::kb_filter::isLlMouseInstalled() ? 1 : 0,
         hooks::kb_filter::g_forceInputFallback.load(std::memory_order_relaxed) ? 1 : 0,
         g_dllDir.c_str(),
         g_cfg.dataDir.c_str(),
         g_graph.sceneCount(),
         g_graph.playableSceneCount(),
         g_graph.actionCount(),
         g_graph.animCount(),
         ls.manifestClips,
         ls.diskOnlyClips,
         ls.missingManifestClips,
         g_graph.translationCount(),
         audioOk ? 1 : 0,
         g_audio.totalClipsLoaded(),
         g_audio.customVoicePackCount());
    logf("Graph startup timing: total=%.1fms (trans=%.1fms anim=%.1fms act=%.1fms scenes=%.1fms link=%.1fms)",
         ls.totalMs, ls.translationsMs, ls.animManifestMs, ls.actionsMs, ls.scenesMs, ls.linkMs);
    if (g_availablePacks && g_availablePacks->size() > 1) {
        std::string packSummary;
        packSummary.reserve(256);
        for (size_t i = 1; i < g_availablePacks->size(); ++i) {
            if (i > 1) packSummary += ", ";
            packSummary += (*g_availablePacks)[i].label;
            packSummary += "=";
            packSummary += std::to_string((*g_availablePacks)[i].sceneCount);
        }
        const std::string line = "[OStimGTA] Packs (" +
                                 std::to_string(g_availablePacks->size() - 1) + "): " + packSummary;
        logLine(line.c_str());
    }

    if (g_engineReady && graphOk) {
        char msg[192];
        std::snprintf(msg, sizeof(msg), i18n::tr(i18n::Str::MsgLoadedFmt),
                      g_graph.playableSceneCount(),
                      OStimConfig::vkToShortLabel(g_cfg.keyMenuStart).c_str());
        showNotification(msg);
    } else if (!g_engineReady) {
        showNotification(i18n::tr(i18n::Str::MsgEngineRequired));
    } else {
        showNotification(i18n::tr(i18n::Str::MsgAssetsNotFound));
    }

    publishUiViewState();
    extapi_engine::onLoaded();

#if !defined(OSTIM_PENGVIN)
    bool dupModuleWarned = false;
    auto checkDuplicateOStimModules = [&dupModuleWarned]() {
        if (dupModuleWarned) return;
        HANDLE snap = CreateToolhelp32Snapshot(TH32CS_SNAPMODULE, GetCurrentProcessId());
        if (snap == INVALID_HANDLE_VALUE) return;
        MODULEENTRY32W me{};
        me.dwSize = sizeof(me);
        auto wideToUtf8 = [](const wchar_t* ws) -> std::string {
            if (!ws || !*ws) return {};
            const int need = WideCharToMultiByte(CP_UTF8, 0, ws, -1, nullptr, 0, nullptr, nullptr);
            if (need <= 1) return {};
            std::string out(static_cast<size_t>(need - 1), '\0');
            WideCharToMultiByte(CP_UTF8, 0, ws, -1, out.data(), need, nullptr, nullptr);
            return out;
        };
        std::string selfPath, dupPath;
        if (Module32FirstW(snap, &me)) {
            do {
                if (me.hModule == g_module) {
                    selfPath = wideToUtf8(me.szExePath);
                    continue;
                }
                std::wstring nm = me.szModule;
                for (wchar_t& ch : nm) ch = static_cast<wchar_t>(std::towlower(ch));
                if (nm.rfind(L"ostimgta", 0) == 0 && nm.size() >= 4 &&
                    nm.compare(nm.size() - 4, 4, L".asi") == 0) {
                    dupPath = wideToUtf8(me.szExePath);
                    break;
                }
            } while (Module32NextW(snap, &me));
        }
        CloseHandle(snap);
        if (!dupPath.empty()) {
            dupModuleWarned = true;
            logf("WARNING: Duplicate OStimGTA.asi loaded in this process! Active='%s', Duplicate='%s' "
                 "-- delete the extra copy (check both mods\\ and plugins\\) to prevent camera glitches, double scenes & stutter!",
                 selfPath.c_str(), dupPath.c_str());
            showNotification("OStimGTA: Duplicate OStimGTA.asi detected (mods/ + plugins/)! Delete the old copy.");
        }
    };
    const ULONGLONG dupRecheckAtMs = GetTickCount64() + 4000ULL;
    checkDuplicateOStimModules();
#endif

    double    lastTickSec    = skel::math::qpcSeconds();
    ULONGLONG lastNpcScanMs  = 0;
    ULONGLONG lastUiPushMs   = 0;
    ULONGLONG lastDiagLogMs  = 0;

    while (!g_stopping.load(std::memory_order_relaxed)) {
        WAIT(0);
        hair_fix::g_frameStamp.fetch_add(1u, std::memory_order_relaxed);

        const double    nowSec = skel::math::qpcSeconds();
        const float     dtSec  = std::clamp(static_cast<float>(nowSec - lastTickSec), 0.0005f, 0.10f);
        lastTickSec = nowSec;
        const ULONGLONG nowMs  = GetTickCount64();
#if !defined(OSTIM_PENGVIN)
        if (!dupModuleWarned && nowMs >= dupRecheckAtMs) {
            checkDuplicateOStimModules();
            dupModuleWarned = true;
        }
#endif

        // ---- 0. On-demand GTA VI language refresh when menu opens (zero background polling) ----
        if (g_needLangRefresh.exchange(false, std::memory_order_acq_rel)) {
            refreshDetectedLanguageFromGame();
        }

        // ---- 1. Check hold >= 1.0s on keyMenuStart (';') for instant 1P Solo ----
        const ULONGLONG downTick = g_menuKeyDownTick.load(std::memory_order_relaxed);
        if (downTick != 0 && !g_menuKeyHoldFired.load(std::memory_order_relaxed)) {
            if (!g_thread.isActive() && !g_ui.isMenuOpen() && (nowMs - downTick) >= 1000ULL) {
                g_menuKeyHoldFired.store(true, std::memory_order_relaxed);
                g_menuKeyDownTick.store(0, std::memory_order_relaxed);
                start1PSolo(nullptr);
            }
        }

        // ---- 1b. Poll Gamepad / Controller (dynamic XInput + ViceHook + synthetic inject) ----
        tickGamepad(nowMs);

        // ---- 2. Process lightweight hotkey signals ----
        if (g_sigOpenStartMenu.exchange(false, std::memory_order_relaxed)) {
            refreshDetectedLanguageFromGame();
            refreshNearestAdultNpc(g_cfg.npcSearchRadius);
            if (g_scannedFurniture.empty()) {
                rescanFurniture(false);
            }
            g_ui.openPanel(ui::UiPanel::START_MENU);
            syncKbFilterMode();
            g_viewDirty = true;
        }

        if (g_sigToggleAlignMenu.exchange(false, std::memory_order_relaxed)) {
            if (g_ui.currentPanel() == ui::UiPanel::ALIGN_MENU) {
                g_ui.closeMenu();
            } else {
                refreshDetectedLanguageFromGame();
                g_ui.openPanel(ui::UiPanel::ALIGN_MENU);
            }
            syncKbFilterMode();
            g_viewDirty = true;
        }

        if (g_sigToggleSearchMenu.exchange(false, std::memory_order_relaxed)) {
            if (g_ui.currentPanel() == ui::UiPanel::SEARCH_MENU) {
                g_ui.closeMenu();
            } else {
                refreshDetectedLanguageFromGame();
                g_ui.openPanel(ui::UiPanel::SEARCH_MENU);
            }
            syncKbFilterMode();
            g_viewDirty = true;
        }

        if (g_sigTogglePhotoStudio.exchange(false, std::memory_order_relaxed)) {
            if (g_thread.isActive()) {
                refreshDetectedLanguageFromGame();
                g_ui.togglePhotoStudio(0);
                syncKbFilterMode();
                g_viewDirty = true;
            }
        }

        if (g_sigToggleFreeCamOrbit.exchange(false, std::memory_order_relaxed)) {
            if (g_freeCam.isActive()) {
                g_freeCam.toggleOrbit();
                setBanner(g_freeCam.isOrbit() ? "FreeCam: Orbit" : "FreeCam: FreeFly", 2000ULL, false);
            }
        }

        const int fovSteps = g_sigFreeCamFovStep.exchange(0, std::memory_order_relaxed);
        if (fovSteps != 0 && g_freeCam.isActive()) {
            if (cam_hook::isInstalled()) {
                cam_hook::g_camHook.fcFovDeltaCenti.fetch_add(fovSteps * 500, std::memory_order_relaxed);
            }
            g_freeCam.adjustFov(static_cast<float>(fovSteps) * 5.0f);
            char fb[48];
            std::snprintf(fb, sizeof(fb), "FreeCam FOV: %.0f°", g_freeCam.getFov());
            setBanner(fb, 1400ULL, false);
        }

        if (g_sigFreeCamRollReset.exchange(false, std::memory_order_relaxed)) {
            if (g_freeCam.isActive()) {
                if (cam_hook::isInstalled()) {
                    cam_hook::g_camHook.fcRollReset.store(true, std::memory_order_relaxed);
                }
                g_freeCam.resetRoll();
                const bool ru = (i18n::getLang() == i18n::Lang::RU);
                setBanner(ru ? "Крен камеры: 0°" : "Camera Roll: 0°", 1200ULL, false);
                g_viewDirty = true;
            }
        }

        const int rollSteps = g_sigFreeCamRollStep.exchange(0, std::memory_order_relaxed);
        if (rollSteps != 0 && g_freeCam.isActive()) {
            const float stepDeg = std::clamp(g_cfg.photoModeRollStepDeg, 1.0f, 15.0f);
            const float deltaDeg = static_cast<float>(rollSteps) * stepDeg;
            if (cam_hook::isInstalled()) {
                const int centi = static_cast<int>(std::lround(deltaDeg * 100.0f));
                cam_hook::g_camHook.fcRollDeltaCenti.fetch_add(centi, std::memory_order_relaxed);
            }
            g_freeCam.adjustRollDeg(deltaDeg);
            char rb[64];
            const bool ru = (i18n::getLang() == i18n::Lang::RU);
            std::snprintf(rb, sizeof(rb),
                          ru ? "Крен камеры: %+.0f°" : "Camera Roll: %+.0f°", g_freeCam.getRollDeg());
            setBanner(rb, 1300ULL, false);
            g_viewDirty = true;
        }

        if (g_sigCineNextShot.exchange(false, std::memory_order_relaxed)) {
            if (g_cineCam.isActive() && g_thread.isActive()) {
                g_cineCam.nextShot(buildCineShotContext());
                char cb[96];
                std::snprintf(cb, sizeof(cb), i18n::tr(i18n::Str::MsgCineNextShot), g_cineCam.currentShotLabel());
                setBanner(cb, 1600ULL, false);
                g_viewDirty = true;
            }
        }

        const int cineFovSteps = g_sigCineFovStep.exchange(0, std::memory_order_relaxed);
        if (cineFovSteps != 0 && g_cineCam.isActive()) {
            g_cineCam.adjustFov(static_cast<float>(cineFovSteps) * 4.0f);
        }

        // ---- 3. Drain UI Commands FIRST (prevents overwriting fresh settings) ----
        processUiCommands();
        extapi_engine::processCommands();

        // ---- 4. Tick active OStim scene simulation + dynamic skeleton rebind + AFK cam guard ----
        if (g_thread.isActive()) {
            g_skelMgr.syncActorSkeletons();
            if (g_exprHookOk) {
                const auto& actors = g_thread.actors();
                for (int i = 0; i < static_cast<int>(actors.size()) && i < face_driver::kMaxActors; ++i) {
                    face_driver::updateActorSkelPtr(i, g_skelMgr.getActorSkelObj(actors[static_cast<size_t>(i)].ped));
                }
            }
            if (nat::isCinematicIdleCamRendering() || nat::isCinematicCamRendering()) {
                nat::triggerCinematicCamExit();
            }
            g_thread.setExternalSequenceActive(g_seqPlayer.active());
            g_thread.tick(dtSec);
            tickSequences(dtSec);
            g_audio.tick();
            if (!g_thread.isActive()) {
                // Scene stopped internally (e.g., an actor died/despawned)
                stopActiveScene(g_cfg.redressOnEnd);
            } else if (g_playerHiddenForScene) {
                const Ped player = nat::playerPedId();
                if (nat::doesEntityExist(player)) {
                    nat::setEntityVisible(player, false);
                    nat::freezeEntityPosition(player, true);
                    nat::setEntityCollision(player, false, false, false);
                    nat::setEntityCoords(player, g_thread.anchorPos(), false, false, false, false, -1.0f);
                }
            }
        }

        if (!g_thread.isActive() && (g_seqPlayer.active() || g_seqRecorder.active())) tickSequences(0.0f);

        extapi_engine::publish(nowMs);

#ifdef OSTIM_DIAG
        tickDiag(nowMs);
#endif

        // ---- 4b. Lightweight CopyJob/FrameSync telemetry (every 5s while scene active) ----
        if (g_thread.isActive() && (nowMs - lastDiagLogMs) >= 5000ULL) {
            lastDiagLogMs = nowMs;
            logf("FrameSync: wf0=%u wf1=%u copyTot=%u out=%u in=%u map=%u(hits=%u) otherSk=%u authQ=%u/%u pF=%d jF=%u",
                 skel::g_frameSync[0].workFrameNext.load(std::memory_order_relaxed),
                 skel::g_frameSync[1].workFrameNext.load(std::memory_order_relaxed),
                 skel::g_copyJobTotal.load(std::memory_order_relaxed),
                 skel::g_copyJobSynced.load(std::memory_order_relaxed),
                 skel::g_copyJobSkippedIn.load(std::memory_order_relaxed),
                 skel::g_copyJobMapped.load(std::memory_order_relaxed),
                 skel::g_copyJobMappedHits.load(std::memory_order_relaxed),
                 skel::g_otherSkelSameFrame.load(std::memory_order_relaxed),
                 skel::g_frameAuthoredLast.load(std::memory_order_relaxed),
                 skel::g_frameMappedLast.load(std::memory_order_relaxed),
                 skel::g_poseFaults.load(std::memory_order_relaxed),
                 skel::g_jobFaults.load(std::memory_order_relaxed));
            const bool hasTmpl = (hair::g_diag.tmplCaptured.load(std::memory_order_acquire) == 2);
            logf("HairFloor: bodyDropped=%u calls=%u match=%u add=%u res=%d sp=%d cnt=%d faults=%u tmpl=(%.2f,%.2f,%.2f)",
                 hair::g_diag.bodyDropped.load(std::memory_order_relaxed),
                 hair::g_diag.calls.load(std::memory_order_relaxed),
                 hair::g_diag.matched.load(std::memory_order_relaxed),
                 hair::g_diag.added.load(std::memory_order_relaxed),
                 hair::g_diag.lastResult.load(std::memory_order_relaxed),
                 hair::g_diag.lastSpaceMode.load(std::memory_order_relaxed),
                 hair::g_diag.lastCount.load(std::memory_order_relaxed),
                 hair::g_diag.faults.load(std::memory_order_relaxed),
                 hasTmpl ? hair::g_diag.firstTmplPos[0] : 0.0f,
                 hasTmpl ? hair::g_diag.firstTmplPos[1] : 0.0f,
                 hasTmpl ? hair::g_diag.firstTmplPos[2] : 0.0f);
            cloth::logDiagnostics([](const char* line) { logf("%s", line); });
            smh::logDiagnostics([](const char* line) { logf("%s", line); });
            hair_fix::logDiagnostics([](const char* line) { logf("%s", line); });
            logf("LegAvoid: calls=%u pen=%u hits=%u maxPenMm=%d maxExcessMm=%d maxPushMm=%d | contactWin=%u maxGainPct=%d",
                 skel::bodyik::g_legAvoidCalls.load(), skel::bodyik::g_legAvoidPen.load(), skel::bodyik::g_legAvoidHits.load(),
                 skel::bodyik::g_legAvoidMaxPenMm.exchange(0), skel::bodyik::g_legAvoidMaxExcessMm.exchange(0),
                 skel::bodyik::g_legAvoidMaxPushMm.exchange(0), skel::bodyik::g_legContactWin.load(),
                 skel::bodyik::g_legContactMaxGainPct.exchange(0));
            logf("ForearmTwist: applied=%u maxDeg=%d | HelperRules: applied=%u clampedInputs=%u frameWrites=%u copyHits=%u",
                 skel::g_forearmTwistApplied.load(std::memory_order_relaxed),
                 skel::g_forearmTwistMaxDeg.exchange(0, std::memory_order_relaxed),
                 skel::g_helperRuleApplied.load(std::memory_order_relaxed),
                 skel::g_helperRuleClamped.load(std::memory_order_relaxed),
                 skel::g_helperFrameWrites.load(std::memory_order_relaxed),
                 skel::g_copyJobMappedHits.load(std::memory_order_relaxed));
            std::string faceHits, faceDofs;
            for (int i = 0; i < face_driver::kMaxActors; ++i) {
                const char* sep = (i > 0) ? "," : "";
                faceHits += sep + std::to_string(face_driver::g_slots[i].hits.load(std::memory_order_relaxed));
                faceDofs += sep + std::to_string(face_driver::g_slots[i].lastDofs.load(std::memory_order_relaxed));
            }
            logf("FaceEngine: hook=%d hits=(%s) dofs=(%s) faults=%u | CamHook: inst=%d calls=%u writes=%u faults=%u fbLook=%u llWheel=%u",
                 g_exprHookOk ? 1 : 0,
                 faceHits.c_str(),
                 faceDofs.c_str(),
                 face_driver::g_faults.load(std::memory_order_relaxed),
                 cam_hook::isInstalled() ? 1 : 0,
                 cam_hook::g_camHook.calls.load(std::memory_order_relaxed),
                 cam_hook::g_camHook.writes.load(std::memory_order_relaxed),
                 cam_hook::g_camHook.faults.load(std::memory_order_relaxed),
                 cam_hook::g_camHook.fbLookUses.load(std::memory_order_relaxed),
                 hooks::kb_filter::g_llWheelCount.load(std::memory_order_relaxed));
#if !defined(OSTIM_PENGVIN)
            {
                const auto& fr = ocum_gfx::D3D12FluidRenderer::instance();
                if (fr.hdrDrawCalls() > 0u || fr.hdrSkipDepthCount() > 0u || fr.hdrSavedLayoutMismatchCount() > 0u) {
                    logf("OCumD3D12Stats: hdrDraws=%u (t1=%u t1b=%u t1c=%u t1d=%u) dofCycles=%u missed=%u savedLay=%u skipDepth=%u dupSkip=%u clEvict=%u recVtFix=%u simSteps=%u dropF=%u hangF=%u fbSteps=%u rtSeq=%llu",
                         fr.hdrDrawCalls(), fr.hdrTier1Count(), fr.hdrTier1bCount(),
                         fr.hdrTier1cCount(), fr.hdrTier1dCount(),
                         fr.hdrDofCycleCount(), fr.hdrMissedDofCycleCount(),
                         fr.hdrSavedLayoutMismatchCount(), fr.hdrSkipDepthCount(),
                         fr.hdrDupSeqSkipCount(), fr.hdrClEvictActiveCount(),
                         fr.hdrPatchedRecVtCount(),
                         g_phys.renderFluidSteps(), g_phys.renderDropSteps(),
                         g_phys.renderHangSteps(), g_phys.scriptFallbackSteps(),
                         static_cast<unsigned long long>(cam_hook::getLatestRenderFrameSeq()));
                }
            }
#endif
            int expReady = 2;
            if (skel::g_authDiag.ready.compare_exchange_strong(expReady, 3, std::memory_order_acq_rel)) {
                std::string unauthStr;
                for (int u = 0; u < skel::g_authDiag.unauthCount; ++u) {
                    char ub[32];
                    std::snprintf(ub, sizeof(ub), "b%d(s%u) ",
                                  skel::g_authDiag.unauthBoneIdx[u],
                                  static_cast<unsigned>(skel::g_authDiag.unauthSlot[u]));
                    unauthStr += ub;
                }
                std::string evStr;
                const int ec = std::min(skel::g_authDiag.evCount.load(std::memory_order_relaxed), 16);
                for (int e = 0; e < ec; ++e) {
                    char eb[24];
                    std::snprintf(eb, sizeof(eb), "%c:%u ", skel::g_authDiag.evKind[e], skel::g_authDiag.evLim[e]);
                    evStr += eb;
                }
                logf("FrameAuth[1]: root(T=%d,Q=%d) spRoot(T=%d,Q=%d) pelv(T=%d,Q=%d) sp0=%d sp1=%d sp6=%d head=%d unauth=[%s] ev=[%s]",
                     skel::g_authDiag.rootTAuth, skel::g_authDiag.rootQAuth,
                     skel::g_authDiag.spRootTAuth, skel::g_authDiag.spRootQAuth,
                     skel::g_authDiag.pelvTAuth, skel::g_authDiag.pelvQAuth,
                     skel::g_authDiag.sp0QAuth, skel::g_authDiag.sp1QAuth,
                     skel::g_authDiag.sp6QAuth, skel::g_authDiag.headQAuth,
                     unauthStr.c_str(), evStr.c_str());
            }
            int expM1584 = 2;
            if (skel::g_authDiag.m1584Captured.compare_exchange_strong(expM1584, 3, std::memory_order_acq_rel)) {
                logf("M1584[1]: v4=%u sc=%u fWf=%d tWf=%d p0=(%u->%u) p1=(%u->%u) p2=(%u->%u)",
                     static_cast<unsigned>(skel::g_authDiag.m1584.v4Groups),
                     static_cast<unsigned>(skel::g_authDiag.m1584.scGroups),
                     skel::g_authDiag.m1584FromWf,
                     skel::g_authDiag.m1584ToWf,
                     static_cast<unsigned>(skel::g_authDiag.m1584.pSrc[0]),
                     static_cast<unsigned>(skel::g_authDiag.m1584.pDst[0]),
                     static_cast<unsigned>(skel::g_authDiag.m1584.pSrc[1]),
                     static_cast<unsigned>(skel::g_authDiag.m1584.pDst[1]),
                     static_cast<unsigned>(skel::g_authDiag.m1584.pSrc[2]),
                     static_cast<unsigned>(skel::g_authDiag.m1584.pDst[2]));
            }
        }

        // ---- 4c. One-time automatic skeleton dump (only while the file is missing) ----
        tickAutoSkeletonDump(nowMs);
        tickPoseRecorder(nowMs);
        tickBoneProbe();
        {   // Ctrl+Shift+F10: A/B switch for the stale body hair colliders in scenes
            static bool was = false;
            const bool d = (GetAsyncKeyState(VK_CONTROL) & 0x8000) && (GetAsyncKeyState(VK_SHIFT) & 0x8000) &&
                           (GetAsyncKeyState(VK_F10) & 0x8000);
            if (d && !was) {
                const bool on = !smh::g_enabled.load(std::memory_order_relaxed);
                smh::g_enabled.store(on, std::memory_order_relaxed);
                showNotification(on ? "Фикс волос-прядей: ВКЛ" : "Фикс волос-прядей: ВЫКЛ (как в игре)");
                logf("SmhFix: enabled=%d", on ? 1 : 0);
            }
            was = d;
        }

        // ---- 4d. Hold user-edited CrExpressions body morphs (keeps Lucia/Jason from reverting) ----
        {
            static ULONGLONG lastMorphHoldMs = 0;
            if (nowMs - lastMorphHoldMs >= 100ULL) {
                lastMorphHoldMs = nowMs;
                if (g_thread.isActive()) {
                    const auto& acts = g_thread.actors();
                    for (size_t i = 0; i < acts.size(); ++i) {
                        if (holdBodyMorphsForPed(acts[i].ped)) {
                            skel::requestSoftMorphRecapture(static_cast<int>(i), 300ULL);
                        }
                    }
                } else {
                    holdBodyMorphsForPed(nat::playerPedId());
                }
            }
        }

        // ---- 4e. Block 1 Physiology tick (OCum PTFX/decals, OSweat, OBlush, OInflation, water wash) ----
        // Runs both in-scene and post-scene so sweat/blush/stains/belly inflation decay smoothly.
        {
            std::vector<phys_rt::ActiveActorPhysInput> physInputs;
            if (g_thread.isActive()) {
                const auto& acts = g_thread.actors();
                const float dispSpd = g_thread.displaySpeed();
                physInputs.reserve(acts.size());
                constexpr uint32_t kTorsoBit      = (1u << (32 - 30)) | (1u << (56 - 30));
                constexpr uint32_t kLowerSlotMask = (1u << (32 - 30)) | (1u << (52 - 30)) |
                                                    (1u << (53 - 30)) | (1u << (54 - 30));
                for (size_t i = 0; i < acts.size(); ++i) {
                    phys_rt::ActiveActorPhysInput in{};
                    in.slotIdx        = static_cast<int>(i);
                    in.ped            = acts[i].ped;
                    in.isFemale       = acts[i].isFemale;
                    in.isClimaxing    = acts[i].isClimaxing;
                    in.isAfterglow    = acts[i].isAfterglow;
                    in.isIdlePose     = acts[i].isIdlePose;
                    in.upperUndressed = acts[i].undressed ||
                                        ((acts[i].strippedMask & kTorsoBit) != 0u) ||
                                        (acts[i].vsu.currentStage >= 2u && g_cfg.vsuMode != 2);
                    in.outerStripped  = in.upperUndressed || acts[i].vsu.currentStage >= 1u;
                    in.lowerUndressed = acts[i].undressed ||
                                        ((acts[i].strippedMask & kLowerSlotMask) != 0u) ||
                                        (acts[i].vsu.currentStage >= 2u) ||
                                        ostim::isPedLowerUndressedCached(acts[i].ped);
                    in.excitement01   = std::clamp(acts[i].excitement * 0.01f, 0.0f, 1.0f);
                    in.stamina01      = std::clamp(acts[i].stamina, 0.0f, 1.0f);
                    in.displaySpeed   = dispSpd;
                    physInputs.push_back(in);
                }
            }
            auto queryZoneTransform = [](Ped ped, int zoneIdx, phys_rt::ZonePoseInfo& out) -> bool {
                return g_skelMgr.getActorZoneWorldTransform(
                    ped, zoneIdx,
                    out.pos, out.fwd, out.right, out.up,
                    out.faceFwdDist,
                    out.mouthOpen01, out.mouthLocalU, out.mouthLocalV,
                    out.mouthHalfW, out.mouthHalfH,
                    &out.mouthWorldPos, &out.mouthOpenRadM);
            };
            auto queryActorSlot = [](Ped ped) -> int {
                return static_cast<int>(g_skelMgr.getActorSlotIdx(ped));
            };
            bool bellyChanged = false;
            int  changedSlot  = -1;
            const bool waterWashed = g_phys.tick(dtSec, physInputs, &bellyChanged, &changedSlot,
                                                 queryZoneTransform, nowSec,
                                                 g_photoFrozen.load(std::memory_order_relaxed),
                                                 queryActorSlot);
            if (bellyChanged && changedSlot >= 0) {
                skel::requestSoftMorphRecapture(changedSlot, 300ULL);
            }
            if (waterWashed) {
                setBanner(i18n::tr(i18n::Str::MsgWaterWashed), 2800ULL, false);
            }
#if !defined(OSTIM_PENGVIN)
            const bool has3DFluid = g_phys.hasActive3DFluidVisuals();
            skel::g_ocumZoneCacheActive.store(has3DFluid, std::memory_order_release);
            if (has3DFluid) {
                g_freeCam.ensureRotationUnits();
                const Vector3 cPos  = nat::getFinalRenderedCamCoord();
                const Vector3 cRot  = nat::getFinalRenderedCamRot(2);
                const float   cFov  = nat::getFinalRenderedCamFov();
                const float   cNear = nat::getFinalRenderedCamNearClip(0.15f);
                const float   cFar  = nat::getFinalRenderedCamFarClip(10000.0f);
                int cHr = 12, cMin = 0;
                if (!nat::getClockTimeSafe(cHr, cMin)) {
                    cHr = nat::getClockHours();
                }
                const Ped refPed = (g_thread.isActive() && g_thread.actors().size() > 0)
                                       ? g_thread.actors()[0].ped
                                       : nat::playerPedId();
                const bool isInterior = (nat::getInteriorFromEntity(refPed) != 0);
                const Vector3 slPos = g_thread.isActive() ? g_thread.anchorPos() : cPos;
                const float   slRng = (g_lighting.activeLightCount() > 0) ? 4.5f : 0.0f;
                const float   slBst = (g_lighting.activeLightCount() > 0) ? 1.25f : 0.0f;
                g_phys.publishD3D12Frame(cPos, cRot, cFov, g_freeCam.rotIsDegrees(),
                                         cNear, cFar,
                                         cHr, cMin, isInterior,
                                         &slPos, slRng, slBst, static_cast<float>(nowMs) * 0.001f,
                                         queryZoneTransform, queryActorSlot);
            } else {
                ocum_gfx::D3D12FluidRenderer::instance().clearFrame();
            }
#endif
        }

        // ---- 5. Tick FreeCam / Normal-Mode Scene Zoom Camera ----
        const Ped curPlayerPed = nat::playerPedId();
        if (g_thread.isActive() && curPlayerPed.valid() && nat::doesEntityExist(curPlayerPed)) {
            nat::forcePedUnarmed(curPlayerPed);
            nat::hidePedWeaponForCutscene(curPlayerPed, true);
        }
        const Vector3 camCenter = g_thread.isActive()
                                      ? g_thread.anchorPos()
                                      : nat::getEntityCoords(curPlayerPed);
        const ui::UiPanel curPanel = g_ui.currentPanel();
        const bool menuOpen        = (curPanel != ui::UiPanel::NONE && curPanel != ui::UiPanel::HUD_ONLY);
        const bool typingOrRebind  = g_ui.isTextInputActive() || (g_ui.rebindCaptureIndex() >= 0);
        const int  wheelDelta      = hooks::kb_filter::consumeWheelDelta();
        if (g_engineReady && !camHookAttempted && (g_freeCam.isActive() || g_cineCam.isActive())) {
            camHookAttempted = true;
            const bool ok = cam_hook::install(gameBase);
            logf("CamPerFrameHook: installed=%d (rva=0x%08X)", ok ? 1 : 0, cam_hook::kCamUpdateRva);
        }
        const bool camHookActive = cam_hook::isInstalled();

        // Feed gameplay-camera rotation deltas as a resilient look fallback for CamPerFrameHook
        // (active automatically if Raw Input IAT hooks are bypassed by another mod or when using gamepad).
        {
            const bool wantGpFallback = camHookActive &&
                (g_freeCam.isActive() ||
                 (g_cineCam.isActive() && g_cineCam.mode() == CineMode::FirstPersonPOV));
            static bool    s_haveGpFb = false;
            static int     s_gpFbKey  = -1;
            static Vector3 s_lastGpFb{};
            if (wantGpFallback) {
                const int curKey = g_freeCam.isActive()
                                       ? (1000 + static_cast<int>(g_freeCam.initSerial() & 0xFFFFu))
                                       : (2000 + g_cineCam.povActorIdx());
                g_freeCam.ensureRotationUnits();
                const Vector3 gpRot = nat::getGameplayCamRot(2);
                if (std::isfinite(gpRot.x + gpRot.z)) {
                    if (s_haveGpFb && s_gpFbKey == curKey) {
                        const float toDeg     = g_freeCam.rotIsDegrees() ? 1.0f : FreeCam::kRad2Deg;
                        const float dYawDeg   = cine_math::wrap180(gpRot.z * toDeg - s_lastGpFb.z * toDeg);
                        const float dPitchDeg = gpRot.x * toDeg - s_lastGpFb.x * toDeg;
                        const float dYawRad   = dYawDeg * cine_math::kDeg2Rad;
                        const float dPitchRad = dPitchDeg * cine_math::kDeg2Rad;
                        if (std::isfinite(dYawRad + dPitchRad) &&
                            std::fabs(dYawRad) < 1.8f && std::fabs(dPitchRad) < 1.8f) {
                            const int32_t yMicro = (std::fabs(dYawDeg) > 1e-4f)
                                                       ? static_cast<int32_t>(std::lround(dYawRad * 1000000.0f))
                                                       : 0;
                            const int32_t pMicro = (std::fabs(dPitchDeg) > 1e-4f)
                                                       ? static_cast<int32_t>(std::lround(dPitchRad * 1000000.0f))
                                                       : 0;
                            if (yMicro != 0) cam_hook::g_camHook.fbLookYawMicro.fetch_add(yMicro, std::memory_order_relaxed);
                            if (pMicro != 0) cam_hook::g_camHook.fbLookPitchMicro.fetch_add(pMicro, std::memory_order_relaxed);
                        }
                    }
                    s_lastGpFb = gpRot;
                    s_gpFbKey  = curKey;
                    s_haveGpFb = true;
                }
            } else {
                s_haveGpFb = false;
                s_gpFbKey  = -1;
            }
        }
        if (g_freeCam.isActive()) {
            if (g_cineCam.isActive()) {
                g_cineCam.stop();
                g_cineCamActive.store(false, std::memory_order_relaxed);
            }
            g_skelMgr.clearPovHideHead();
            hair_fix::setPovHideHairSkelObj(0);
            if (g_sceneZoomCam.isActive()) {
                g_sceneZoomCam.disable();
            }
            if (wheelDelta != 0) {
                if (camHookActive) {
                    cam_hook::g_camHook.fcWheelDelta.fetch_add(wheelDelta, std::memory_order_relaxed);
                } else {
                    g_freeCam.onWheelDelta(wheelDelta);
                }
            }
            if (camHookActive &&
                cam_hook::g_camHook.fcOutValid.load(std::memory_order_acquire) &&
                cam_hook::g_camHook.fcOutSerial.load(std::memory_order_acquire) == g_freeCam.initSerial()) {
                g_freeCam.syncFromPerFrameHook(
                    Vector3{cam_hook::g_camHook.fcOutPosX.load(std::memory_order_relaxed),
                            cam_hook::g_camHook.fcOutPosY.load(std::memory_order_relaxed),
                            cam_hook::g_camHook.fcOutPosZ.load(std::memory_order_relaxed)},
                    cam_hook::g_camHook.fcOutYaw.load(std::memory_order_relaxed),
                    cam_hook::g_camHook.fcOutPitch.load(std::memory_order_relaxed),
                    cam_hook::g_camHook.fcOutFov.load(std::memory_order_relaxed),
                    cam_hook::g_camHook.fcOutRoll.load(std::memory_order_relaxed));
            }
            const bool allowQE = !menuOpen || (curPanel != ui::UiPanel::SEARCH_MENU &&
                                               curPanel != ui::UiPanel::SETTINGS_MENU &&
                                               curPanel != ui::UiPanel::APPEARANCE_MENU &&
                                               curPanel != ui::UiPanel::ACTORS_MENU &&
                                               curPanel != ui::UiPanel::PHOTO_STUDIO_MENU);
            g_freeCam.tick(dtSec, camCenter, /*allowLookInput=*/true,
                           /*allowMoveInput=*/!typingOrRebind,
                           /*allowArrowLook=*/!menuOpen, allowQE, camHookActive,
                           g_gamepadCamAxes.active ? &g_gamepadCamAxes : nullptr);
            if (camHookActive && g_freeCam.isActive()) {
                const Vector3 fp = g_freeCam.getCamPos();
                cam_hook::publishFreeCam(
                    g_freeCam.camHandle(), g_freeCam.initSerial(), g_freeCam.isOrbit(),
                    g_freeCam.getSpeed(), g_freeCam.getFov(),
                    cine_math::Vec3{camCenter.x, camCenter.y, camCenter.z},
                    /*allowLook=*/true, /*allowMove=*/!typingOrRebind, /*allowArrow=*/!menuOpen, allowQE,
                    cine_math::Vec3{fp.x, fp.y, fp.z},
                    g_freeCam.getCamYawRad(), g_freeCam.getCamPitchRad(),
                    g_freeCam.orbitAzimuth(), g_freeCam.orbitElevation(), g_freeCam.orbitRadius(),
                    g_freeCam.orbitPivotZ(),
                    g_freeCam.getRollRad());
            } else if (camHookActive) {
                cam_hook::publishOff();
            }
        } else if (g_cineCam.isActive()) {
            if (g_sceneZoomCam.isActive()) {
                g_sceneZoomCam.disable();
            }
            if (!g_thread.isActive()) {
                g_cineCam.stop();
                g_skelMgr.clearPovHideHead();
    hair_fix::setPovHideHairSkelObj(0);
                if (camHookActive) cam_hook::publishOff();
            } else {
                if (wheelDelta != 0) {
                    g_cineCam.onWheelDelta(wheelDelta);
                }
                const cine_math::ShotContext shotCtx = buildCineShotContext();
                g_cineCam.tick(dtSec, shotCtx, g_freeCam.rotIsDegrees(),
                               /*allowLookInput=*/true, nat::playerPedId(), camHookActive);
                const auto& actors = g_thread.actors();
                if (g_cineCam.isActive() && g_cineCam.mode() == CineMode::FirstPersonPOV &&
                    g_cineCam.povActorIdx() >= 0 && g_cineCam.povActorIdx() < static_cast<int>(actors.size())) {
                    const Ped povPed = actors[static_cast<size_t>(g_cineCam.povActorIdx())].ped;
                    g_skelMgr.setPovHideHeadPed(povPed);
                    hair_fix::setPovHideHairSkelObj(g_skelMgr.getActorSkelObj(povPed));
                } else {
                    g_skelMgr.clearPovHideHead();
    hair_fix::setPovHideHairSkelObj(0);
                }
                if (camHookActive && g_cineCam.isActive()) {
                    int8_t skelSlots[8] = {-1, -1, -1, -1, -1, -1, -1, -1};
                    for (int i = 0; i < static_cast<int>(actors.size()) && i < 8; ++i) {
                        skelSlots[i] = g_skelMgr.getActorSlotIdx(actors[static_cast<size_t>(i)].ped);
                    }
                    cam_hook::publishCinematic(
                        g_cineCam.camHandle(), g_cineCam.mode(), g_cineCam.currentShot(),
                        g_cineCam.shotStartQpcSec(), g_cineCam.shotSerial(), g_cineCam.shotHardCut(),
                        g_cineCam.povActorIdx(), g_cineCam.povFovDeg(), g_cineCam.fovOffsetDeg(),
                        g_cineCam.distMult(), g_cineCam.handheldStrength(), g_cineCam.lastWallMaxDist(),
                        /*allowLookInput=*/true, shotCtx, skelSlots);
                } else if (camHookActive) {
                    cam_hook::publishOff();
                }
            }
        } else {
            g_skelMgr.clearPovHideHead();
    hair_fix::setPovHideHairSkelObj(0);
            if (camHookActive) {
                cam_hook::publishOff();
            }
            if (!g_sceneZoomCam.isActive()) {
                g_freeCam.learnRotationUnits();
            }
            if (g_thread.isActive()) {
                if (wheelDelta != 0) {
                    g_freeCam.ensureRotationUnits();
                    g_sceneZoomCam.onWheelDelta(wheelDelta, camCenter, g_freeCam.rotIsDegrees());
                }
                if (g_sceneZoomCam.isActive()) {
                    g_sceneZoomCam.tick(dtSec, camCenter, g_freeCam.rotIsDegrees(), /*allowLookInput=*/true);
                }
            } else if (g_sceneZoomCam.isActive()) {
                g_sceneZoomCam.disable();
            }
        }
        g_freeCamActive.store(g_freeCam.isActive(), std::memory_order_relaxed);
        g_cineCamActive.store(g_cineCam.isActive(), std::memory_order_relaxed);

        // ---- 5a. Block 2: AutoLight / Studio Lighting Rig + PhotoMode DoF, FreeCam Gaze & POV Partner Autofocus ----
        if (g_thread.isActive() || g_freeCam.isActive()) {
            const cine_math::ShotContext studioCtx = g_thread.isActive()
                                                         ? buildCineShotContext()
                                                         : cine_math::ShotContext{};
            g_freeCam.ensureRotationUnits();
            Vector3 liveCamPos = g_freeCam.isActive()
                                     ? g_freeCam.getCamPos()
                                     : nat::getFinalRenderedCamCoord();
            const Vector3 liveCamRot = nat::getFinalRenderedCamRot(2);
            const float   rotScale   = g_freeCam.rotIsDegrees() ? FreeCam::kDeg2Rad : 1.0f;
            const float   cPitch     = g_freeCam.isActive() ? g_freeCam.getCamPitchRad() : (liveCamRot.x * rotScale);
            const float   cYaw       = g_freeCam.isActive() ? g_freeCam.getCamYawRad()   : (liveCamRot.z * rotScale);
            Vector3 liveCamFwd{-std::sin(cYaw) * std::cos(cPitch),
                               std::cos(cYaw) * std::cos(cPitch),
                               std::sin(cPitch)};
            float   liveCamFov = g_freeCam.isActive()
                                     ? g_freeCam.getFov()
                                     : nat::getFinalRenderedCamFov();
            if ((g_cineCam.isActive() || g_freeCam.isActive()) && camHookActive) {
                float hPos[3] = {}, hRight[3] = {}, hFwd[3] = {}, hUp[3] = {};
                float hFov = liveCamFov;
                if (cam_hook::readLiveRenderCamPose(hPos, hRight, hFwd, hUp, hFov)) {
                    liveCamPos = Vector3{hPos[0], hPos[1], hPos[2]};
                    liveCamFwd = Vector3{hFwd[0], hFwd[1], hFwd[2]};
                    liveCamFov = hFov;
                }
            }

            if (g_thread.isActive()) {
                const auto& sceneActors = g_thread.actors();
                const Ped   focusPed    = !sceneActors.empty() ? sceneActors[0].ped : curPlayerPed;
                g_lighting.tick(dtSec, studioCtx, liveCamPos, liveCamFwd, true, focusPed, -1);
            }

            // Build exact live skeletal body capsules for FreeCam center-gaze autofocus during OStim scenes
            constexpr int kMaxFocusCapsules = 96;
            photo_math::FocusCapsule focusCaps[kMaxFocusCapsules]{};
            int focusCapCount = 0;
            if (g_freeCam.isActive() && g_thread.isActive()) {
                auto addCap = [&](const Vector3& a, const Vector3& b, float r) {
                    if (focusCapCount >= kMaxFocusCapsules) return;
                    if (!std::isfinite(a.x + a.y + a.z + b.x + b.y + b.z)) return;
                    focusCaps[focusCapCount++] = {
                        photo_math::Vec3{a.x, a.y, a.z},
                        photo_math::Vec3{b.x, b.y, b.z},
                        r
                    };
                };
                const auto& sceneActors = g_thread.actors();
                for (size_t ai = 0; ai < sceneActors.size(); ++ai) {
                    const Ped aped = sceneActors[ai].ped;
                    if (!aped.valid()) continue;
                    Vector3 bHead{}, bNeck{}, bSpine2{}, bSpine1{}, bPelvis{};
                    const bool hHead   = g_skelMgr.getActorBoneWorldPos(aped, SLOT_HEAD,   bHead);
                    const bool hNeck   = g_skelMgr.getActorBoneWorldPos(aped, SLOT_NECK,   bNeck);
                    const bool hSpine2 = g_skelMgr.getActorBoneWorldPos(aped, SLOT_SPINE2, bSpine2);
                    const bool hSpine1 = g_skelMgr.getActorBoneWorldPos(aped, SLOT_SPINE1, bSpine1);
                    const bool hPelvis = g_skelMgr.getActorBoneWorldPos(aped, SLOT_PELVIS, bPelvis);
                    if (hHead) addCap(bHead, hNeck ? bNeck : bHead, 0.115f);
                    if (hNeck && hSpine2) addCap(bNeck, bSpine2, 0.085f);
                    if (hSpine2 && hSpine1) addCap(bSpine2, bSpine1, 0.155f);
                    else if (hSpine2 && hPelvis) addCap(bSpine2, bPelvis, 0.155f);
                    if (hSpine1 && hPelvis) addCap(bSpine1, bPelvis, 0.155f);
                    else if (hPelvis) addCap(bPelvis, bPelvis, 0.155f);

                    Vector3 lt{}, lc{}, lf{}, rt{}, rc{}, rf{};
                    const bool hLT = g_skelMgr.getActorBoneWorldPos(aped, SLOT_L_THIGH, lt);
                    const bool hLC = g_skelMgr.getActorBoneWorldPos(aped, SLOT_L_CALF,  lc);
                    const bool hLF = g_skelMgr.getActorBoneWorldPos(aped, SLOT_L_FOOT,  lf);
                    if (hLT && hLC) addCap(lt, lc, 0.095f);
                    if (hLC && hLF) addCap(lc, lf, 0.065f);
                    const bool hRT = g_skelMgr.getActorBoneWorldPos(aped, SLOT_R_THIGH, rt);
                    const bool hRC = g_skelMgr.getActorBoneWorldPos(aped, SLOT_R_CALF,  rc);
                    const bool hRF = g_skelMgr.getActorBoneWorldPos(aped, SLOT_R_FOOT,  rf);
                    if (hRT && hRC) addCap(rt, rc, 0.095f);
                    if (hRC && hRF) addCap(rc, rf, 0.065f);

                    Vector3 lu{}, lfa{}, lh{}, ru{}, rfa{}, rh{};
                    const bool hLU  = g_skelMgr.getActorBoneWorldPos(aped, SLOT_L_UPPERARM, lu);
                    const bool hLFA = g_skelMgr.getActorBoneWorldPos(aped, SLOT_L_FOREARM,  lfa);
                    const bool hLH  = g_skelMgr.getActorBoneWorldPos(aped, SLOT_L_HAND,     lh);
                    if (hLU  && hLFA) addCap(lu,  lfa, 0.060f);
                    if (hLFA && hLH)  addCap(lfa, lh,  0.050f);
                    const bool hRU  = g_skelMgr.getActorBoneWorldPos(aped, SLOT_R_UPPERARM, ru);
                    const bool hRFA = g_skelMgr.getActorBoneWorldPos(aped, SLOT_R_FOREARM,  rfa);
                    const bool hRH  = g_skelMgr.getActorBoneWorldPos(aped, SLOT_R_HAND,     rh);
                    if (hRU  && hRFA) addCap(ru,  rfa, 0.060f);
                    if (hRFA && hRH)  addCap(rfa, rh,  0.050f);
                }
            }

            const Cam activeCamHandle = g_freeCam.isActive()
                                            ? g_freeCam.camHandle()
                                            : (g_cineCam.isActive() ? g_cineCam.camHandle() : Cam{0});
            const bool isDirectorCam = g_cineCam.isActive() && g_cineCam.mode() == CineMode::Director;
            const bool isPovCam      = g_cineCam.isActive() && g_cineCam.mode() == CineMode::FirstPersonPOV;
            g_photoMode.applyToActiveCam(activeCamHandle, g_freeCam.isActive(),
                                         isDirectorCam, isPovCam,
                                         g_cineCam.povActorIdx(),
                                         g_cineCam.currentShot().focusActor,
                                         liveCamPos, liveCamFwd, liveCamFov, dtSec, studioCtx,
                                         focusCaps, focusCapCount);
        }

        // ---- 5b. Update 3D -> 2D head pointer over currently highlighted actor ----
        if (g_thread.isActive()) {
            updateHeadMarker();
        } else {
            g_ui.setHeadMarker({});
        }

        // ---- 6. Keep keyboard filter mode synchronized ----
        syncKbFilterMode();

        // ---- 7. Maintain MetaPed donor pins, active-scene undress & wanted suppression ----
        tickDonorPins();
        tickUndressEnforcement(g_thread.isActive());
        tickWantedSuppression(g_thread.isActive(), nowMs);

        // ---- 8. Refresh nearby NPC distance & count while START_MENU is open ----
        if (!g_thread.isActive() && g_ui.currentPanel() == ui::UiPanel::START_MENU &&
            (nowMs - lastNpcScanMs) >= 500ULL) {
            refreshNearestAdultNpc(g_cfg.npcSearchRadius);
            lastNpcScanMs = nowMs;
            g_viewDirty   = true;
        }

        // ---- 9. Publish thread-safe UiViewState to uiScriptMain (20 Hz active / 4 Hz idle) ----
        const ULONGLONG uiInterval = (g_thread.isActive() || g_ui.isMenuOpen()) ? 50ULL : 250ULL;
        if (g_viewDirty || (nowMs - lastUiPushMs) >= uiInterval) {
            publishUiViewState();
            lastUiPushMs = nowMs;
            g_viewDirty  = false;
        }
    }

    // Graceful fiber-side cleanup if loop exits before DLL_PROCESS_DETACH
    stopActiveScene(g_cfg.redressOnEnd);
    tickWantedSuppression(false, 0);
    if (g_scriptedSceneCamMode) {
        nat::setScriptedSceneMode(false);
        g_scriptedSceneCamMode = false;
    }
    g_phys.shutdown();
    g_gamepad.shutdown();
    g_audio.stopAll();
    g_audio.shutdown(false);
}

static void scriptMain() {
    try {
        scriptMainImpl();
    } catch (const std::exception& e) {
        logf("FATAL C++ exception in scriptMain: %s", e.what());
    } catch (...) {
        logf("FATAL unknown C++ exception in scriptMain");
    }
}

// ============================================================================
//  Fiber 2: 2D Overlay Rendering ONLY (uiScriptMain — ZERO game native calls!)
// ============================================================================
static void uiScriptMain() {
    bool active = true;
    while (!g_stopping.load(std::memory_order_relaxed)) {
        WAIT(active ? 0 : 25);
        if (g_stopping.load(std::memory_order_relaxed)) break;
        pollNavAutoRepeat();  // own accelerated menu scroll while a key is held
        active = g_ui.renderFrame() || g_sceneActive.load(std::memory_order_relaxed);
#ifdef OSTIM_PENGVIN
        pv_commit_ui_frame();
#endif
    }
}

}  // namespace

// ============================================================================
//  Entry Points (Windows DllMain / PengVIn Native Linux attach & detach)
// ============================================================================
// External integration API (sdk/ostim_external_api.h). Null when this build doesn't have the wanted version.
#if defined(_WIN32)
extern "C" __declspec(dllexport) const OStimExternalApi* OSTIM_API_CALL OStimGTA_GetExternalApi(uint32_t wantedVersion) {
#else
extern "C" __attribute__((visibility("default"))) const OStimExternalApi* OStimGTA_GetExternalApi(uint32_t wantedVersion) {
#endif
    return wantedVersion == OSTIM_EXTERNAL_API_VERSION ? ostim::extapi::table() : nullptr;
}

#ifdef OSTIM_PENGVIN
extern "C" void ostim_pengvin_attach(void* modHandle) {
    HMODULE hModule = static_cast<HMODULE>(modHandle);
    g_module = hModule;
    g_stopping.store(false, std::memory_order_relaxed);
    scriptRegister(hModule, scriptMain);
    scriptRegister(hModule, uiScriptMain);
    keyboardHandlerRegister(onKey);
}

extern "C" void ostim_pengvin_detach(void* modHandle, bool processTerminating) {
    HMODULE hModule = static_cast<HMODULE>(modHandle);
    g_stopping.store(true, std::memory_order_release);
    if (!processTerminating) ostim::extapi::hub().shutdown();
    SetEnvironmentVariableA("__OSTIMGTA_MENU_OPEN", "0");
    SetEnvironmentVariableA("__OSTIMGTA_SCENE_ACTIVE", "0");
    if (ostim::cam_hook::isInstalled()) ostim::cam_hook::shutdown(ostim::skel::g_base, processTerminating);
    ostim::cloth::shutdown(ostim::skel::g_base, processTerminating);
    ostim::hair_fix::shutdown(ostim::skel::g_base, processTerminating);
    ostim::smh::shutdown(ostim::skel::g_base, processTerminating);
    ostim::skel::shutdown(processTerminating);
    ostim::face_driver::resetHardForUnload();
    ostim::hooks::kb_filter::uninstall(!processTerminating);
    ostim::shutdownUndresser(processTerminating);
    if (!processTerminating) {
        keyboardHandlerUnregister(onKey);
        scriptUnregister(hModule);
    }
}
#else
static HANDLE g_instanceMutex    = nullptr;
static bool   g_duplicateAborted = false;

BOOL APIENTRY DllMain(HMODULE hModule, DWORD reason, LPVOID lpReserved) {
    if (reason == DLL_PROCESS_ATTACH) {
        DisableThreadLibraryCalls(hModule);
        wchar_t mtxName[64] = {};
        std::swprintf(mtxName, 64, L"Local\\OStimGTA_Instance_%lu", GetCurrentProcessId());
        HANDLE hMtx = CreateMutexW(nullptr, FALSE, mtxName);
        if (hMtx && GetLastError() == ERROR_ALREADY_EXISTS) {
            CloseHandle(hMtx);
            g_duplicateAborted = true;
            return TRUE;
        }
        g_instanceMutex    = hMtx;
        g_duplicateAborted = false;
        g_module = hModule;
        g_stopping.store(false, std::memory_order_relaxed);
        scriptRegister(hModule, scriptMain);
        scriptRegister(hModule, uiScriptMain);
        keyboardHandlerRegister(onKey);
    } else if (reason == DLL_PROCESS_DETACH) {
        if (g_duplicateAborted) {
            return TRUE;
        }
        const bool processTerminating = (lpReserved != nullptr);
        g_stopping.store(true, std::memory_order_release);
        if (!processTerminating) ostim::extapi::hub().shutdown();

        // Atomically detach persistent trampoline callbacks & wait for inFlight == 0
        SetEnvironmentVariableA("__OSTIMGTA_MENU_OPEN", "0");
        SetEnvironmentVariableA("__OSTIMGTA_SCENE_ACTIVE", "0");
        ostim::cam_hook::shutdown(ostim::skel::g_base, processTerminating);
#if !defined(OSTIM_PENGVIN)
        ostim::ocum_gfx::D3D12FluidRenderer::instance().shutdown(processTerminating);
#endif
        ostim::cloth::shutdown(ostim::skel::g_base, processTerminating);
        ostim::hair_fix::shutdown(ostim::skel::g_base, processTerminating);
        ostim::smh::shutdown(ostim::skel::g_base, processTerminating);
        ostim::skel::shutdown(processTerminating);
        ostim::face_driver::resetHardForUnload();
        ostim::hooks::kb_filter::uninstall(!processTerminating);

        // Do NOT call g_audio.shutdown() or touch XAudio2/COM under Loader Lock:
        // PersistentXAudioCtx & activePcm live in process heap across ViceHook reloads.
        // Also do NOT unpatch the intimate gate (0x03E49960) without suspending threads.
        ostim::shutdownUndresser(processTerminating);

        if (!processTerminating) {
            keyboardHandlerUnregister(onKey);
            scriptUnregister(hModule);
        }
        if (g_instanceMutex) {
            CloseHandle(g_instanceMutex);
            g_instanceMutex = nullptr;
        }
    }
    return TRUE;
}
#endif
