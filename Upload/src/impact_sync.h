// Impact timing for OStimGTA 5.8.0.1. GPL-3.0.
#pragma once
#include <algorithm>
#include <cmath>
#include <vector>
namespace ostim::impact {
inline float wrap(float x, float d) { return x - d * std::floor(x / d); }
struct Track {
    std::vector<float> times;
    void add(float t, float d, bool loop) {
        if (!std::isfinite(t) || t < 0 || t > d + .002f) return;
        t = loop ? wrap(t, d) : std::min(d, t);
        for (float x : times) {
            float gap = std::fabs(t - x);
            if (gap < .065f || (loop && d - gap < .065f)) return;
        }
        times.push_back(t);
    }
    // (previous, current] includes the seam once. Collapse missed hits to one per tick.
    bool crossed(float prev, float now, float d, bool loop, float offset) const {
        if (!(d > .05f) || prev == now) return false;
        for (float x : times) {
            float t = loop ? wrap(x + offset, d) : std::clamp(x + offset, 0.f, d);
            if (now < prev ? (loop && (t > prev || t <= now)) : (t > prev && t <= now)) return true;
        }
        return false;
    }
};
// Approximate closest approach from paired pelvis positions in common clip space.
// Smooth high-frequency jitter and require measurable motion on both sides.
inline void valleys(Track& out, const std::vector<float>& dist, float d, bool loop) {
    int n = int(dist.size());
    if (n < 12 || !(d > .1f)) return;
    auto at = [&](int i) { return dist[loop ? (i % n + n) % n : std::clamp(i, 0, n - 1)]; };
    auto smooth = [&](int i) { return (at(i - 1) + 2 * at(i) + at(i + 1)) * .25f; };
    int span = std::clamp(int(.24f * n / d), 2, n / 2);
    for (int i = 0; i < n; ++i) {
        float v = smooth(i);
        if (!(v < smooth(i - 1) && v <= smooth(i + 1))) continue;
        float l = v, r = v;
        for (int k = 1; k <= span; ++k) {
            l = std::max(l, smooth(i - k));
            r = std::max(r, smooth(i + k));
        }
        if (std::min(l, r) - v > .014f) out.add(d * i / n, d, loop);
    }
}
} // namespace ostim::impact
