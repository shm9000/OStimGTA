// Run this test with an empty temporary folder as its only argument.
#define main upstream_main
#include "test_external_api.cpp"
#undef main
int main(int argc, char** argv) {
    assert(argc == 2);
    auto dir = std::filesystem::path(argv[1]);
    auto sc = dir / "data" / "scenes";
    std::filesystem::create_directories(sc);
    std::filesystem::create_directories(dir / "data" / "actions");
    std::ofstream(dir / "data" / "actions" / "impact.json") << R"({"tags":["intercourse"]})";
    scene(sc, "Demo", 2, R"(,"actions":[{"type":"impact"}],"navigations":[{"destination":"Prelude","description":"Next"}])");
    scene(sc, "Prelude", 2, R"(,"tags":["foreplay"],"actions":[{"type":"impact"}])");
    scene(sc, "Hug", 2, R"(,"actions":[{"type":"kissing"}])");
    scene(sc, "Warmup", 2, R"(,"actions":[{"type":"grinding"}])");
    scene(sc, "Idle", 2, R"(,"tags":["idle"],"actions":[{"type":"impact"}])");
    scene(sc, "Mystery", 2, "");
    scene(sc, "Combo", 2, R"(,"actions":[{"type":"vaginalsex"},{"type":"kissing"}])");
    std::ofstream(dir / "data" / "actions" / "grinding.json") << R"({"tags":["grinding"]})";
    W[1].player = true;
    W[2].pos = {1, 0, 0};
    assert(g_graph.load(dir.string()));
    auto node = g_graph.findNode("demo");
    assert(node);
    auto x = std::make_shared<OAnimClip>();
    auto y = std::make_shared<OAnimClip>();
    for (auto clip : {x, y}) {
        clip->header.numFrames = 60;
        clip->header.duration = 1;
        clip->header.fps = 60;
        clip->rootPos.resize(180);
        clip->rootRotDelta.resize(240);
        for (int i = 0; i < 60; ++i) clip->rootRotDelta[4 * i + 3] = 1;
        assert(clip->valid());
    }
    for (int i = 0; i < 60; ++i) x->rootPos[i * 3] = .25f + .08f * std::cos(i * 4.f * 3.14159265f / 60);
    float phase = 0;
    ThreadCallbacks cb;
    auto lead = g_graph.animFileFor(*node, 0, 0);
    cb.impactClip = [&](const std::string& id) { return id == lead ? x : y; };
    cb.impactClock = [&](Ped) { return phase; };
    int hits = 0, slaps = 0;
    cb.onPlaySound = [&](const std::string& kind, Vector3, bool) {
        hits += kind == "thrust";
        slaps += kind == "spank";
    };
    auto start = [&]() {
        hits = slaps = 0;
        phase = 0;
        assert(g_thread.start({P(1), P(2)}, nullptr, node, g_graph, g_alignDB, cb));
    };
    auto tick = [&](float p) {
        phase = p;
        g_thread.tick(.016f);
    };
    start();
    tick(.22f);
    assert(!hits);
    tick(.27f);
    assert(hits == 1);
    for (int i = 0; i < 30; i++) tick(.27f + .51f * (i + 1) / 30);
    assert(hits == 2);
    g_thread.stop();
    x->annotations = {{.41f, "OStimPeak"}, {.7f, "OStimEvent.slap"}};
    y->annotations = {{.41f, "OStimPeak"}, {.705f, "OStimEvent.spank"}};
    start();
    tick(.38f);
    assert(!hits);
    tick(.43f);
    assert(hits == 1);
    tick(.72f);
    assert(slaps == 1);
    for (int i = 0; i < 150; i++) tick(.72f);
    assert(hits == 1 && slaps == 1);
    tick(.05f);
    tick(.45f);
    assert(hits == 2);
    g_thread.stop();
    start();
    for (auto id : {"prelude", "hug", "warmup", "idle", "mystery"}) {
        assert(g_thread.changeNode(g_graph.findNode(id)));
        hits = slaps = 0;
        for (int i = 0; i < 200; ++i) tick(float(i % 50) / 50);
        assert(!hits && !slaps);
    }
    assert(g_thread.changeNode(g_graph.findNode("combo")));
    tick(.72f);
    assert(slaps == 1);
    hits = slaps = 0;
    assert(g_thread.changeNode(node));
    tick(.45f);
    tick(.72f);
    assert(hits == 1 && slaps == 1);
    g_thread.stop();
    OStimConfig cfg;
    x->annotations = {{.10f, "OStimPeak"}, {.38f, "OStimPeak"}, {.9f, "OStimPeak"}};
    y->annotations = {{.20f, "OStimPeak"}};
    start();
    for (int loop = 0; loop < 10; loop++) {
        for (int frame = 0; frame < 100; frame++) {
            phase = frame * .01f;
            g_thread.tick(.01f);
        }
        assert(hits == 3 * (loop + 1));
    }
    g_thread.stop();
    cfg.thrustMinGapMs = 0;
    g_thread.applyConfig(cfg);
    start();
    tick(.11f);
    tick(.21f);
    assert(hits == 2);
    tick(.20f);
    tick(.21f);
    assert(hits == 2);
    tick(-1.f);
    tick(.22f);
    assert(hits == 2);
    g_thread.stop();
    cfg.thrustMinGapMs = 160;
    g_thread.applyConfig(cfg);
    x->annotations = {{.05f, "OStimPeak"}, {.36f, "OStimPeak"}, {.94f, "OStimPeak"}};
    y->annotations.clear();
    start();
    for (int frame = 0; frame < 110; frame++) {
        phase = (frame % 100) * .01f;
        g_thread.tick(.01f);
    }
    assert(hits == 3);
    g_thread.stop();
    std::cout << "Delayed duplicate, ten loops, seam, clock jitter, clock loss and gap override passed\n";
    x->annotations = {{.41f, "OStimPeak"}, {.7f, "OStimEvent.slap"}};
    y->annotations = {{.41f, "OStimPeak"}, {.705f, "OStimEvent.spank"}};
    cfg.impactIntercourseOnly = false;
    g_thread.applyConfig(cfg);
    start();
    assert(g_thread.changeNode(g_graph.findNode("prelude")));
    tick(.45f);
    tick(.72f);
    assert(hits == 1 && slaps == 1);
    g_thread.stop();
    cfg.impactIntercourseOnly = true;
    cfg.impactSync = false;
    g_thread.applyConfig(cfg);
    start();
    assert(g_thread.changeNode(g_graph.findNode("warmup")));
    for (int i = 0; i < 200; ++i) tick(float(i % 50) / 50);
    assert(hits == 0 && slaps == 0);
    g_thread.stop();
    std::cout << "Foreplay, idle, unknown, mixed, stage changes, opt-out and fallback passed\n";
    impact::Track tr;
    tr.add(.98f, 1, true);
    tr.add(.01f, 1, true);
    assert(tr.times.size() == 1);
    assert(tr.crossed(.99f, .05f, 1, true, .05f));
    assert(tr.crossed(.81f, .9f, 1, true, -.1f));
    assert(!tr.crossed(.81f, .9f, 1, true, .1f));
    std::cout << "Motion, peaks, slaps, duplicate markers, frozen clock, loop and offset checks passed\n";

    // Automatic Next must retire the previous stage's impact track.
    cfg.impactSync = true;
    cfg.autoNextStage = true;
    cfg.autoNextLoops = 1;
    g_thread.applyConfig(cfg);
    start();
    for (int i = 0; i < 240 && g_thread.currentNode() == node; ++i) tick(float(i % 60) / 60);
    assert(hits > 0 && g_thread.currentNode() == g_graph.findNode("prelude"));
    hits = slaps = 0;
    for (int i = 0; i < 120; ++i) tick(float(i % 60) / 60);
    assert(!hits && !slaps);
    g_thread.stop();
    cfg.autoNextStage = false;
    std::cout << "Automatic Next stage filter passed\n";

    // Without a clip provider, stock scheduling remains available.
    cfg.impactSync = true;
    g_thread.applyConfig(cfg);
    cb.impactClip = {};
    start();
    for (int i = 0; i < 180; ++i) tick(float(i % 60) / 60);
    assert(hits > 0);
    g_thread.stop();
    std::cout << "Missing clip fallback passed\n";
}
