#include <bits/stdc++.h>
using namespace std;

// Exhaustive check of V1D-SQK across ALL 3^15 = 14,348,907 oriented digraphs of order 6.
// Uses early-exit QK enumeration of size <= 3 (only 1+6+15+20 = 42 subsets max, pruned by independence).
int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);

    int pairs[15][2];
    int idx = 0;
    for (int u = 0; u < 6; ++u)
        for (int v = u + 1; v < 6; ++v) {
            pairs[idx][0] = u;
            pairs[idx][1] = v;
            idx++;
        }

    // Precompute all subsets of {0..5} of size 1..3
    uint8_t subs[41];
    int nsub = 0;
    for (int m = 1; m < 64; ++m) {
        if (__builtin_popcount(m) <= 3) subs[nsub++] = (uint8_t)m;
    }

    uint64_t total_sf = 0;
    uint64_t fails_v1d = 0;
    uint64_t fails_vavoid = 0;
    uint64_t non_cycle_tight = 0;

    uint8_t out[6], inn[6];
    function<void(int)> rec = [&](int e) {
        if (e == 15) {
            for (int i = 0; i < 6; ++i) if (inn[i] == 0) return;
            total_sf++;
            uint8_t reach2[6];
            for (int i = 0; i < 6; ++i) {
                uint8_t r = (1u << i) | out[i];
                uint8_t o = out[i];
                while (o) { int j = __builtin_ctz(o); o &= o - 1; r |= out[j]; }
                reach2[i] = r;
            }
            uint8_t v1d_m = 0, vav_m = 0;
            int min_sz = 4;
            for (int s = 0; s < nsub; ++s) {
                uint8_t q = subs[s];
                uint8_t oq = 0, r2 = 0;
                uint8_t t = q;
                while (t) {
                    int u = __builtin_ctz(t); t &= t - 1;
                    oq |= out[u];
                    r2 |= reach2[u];
                }
                if ((oq & q) == 0 && r2 == 63) {
                    int sz = __builtin_popcount(q);
                    if (sz < min_sz) min_sz = sz;
                    v1d_m |= (q | oq);
                    vav_m |= ((~q) & 63);
                    if (v1d_m == 63 && vav_m == 63 && min_sz <= 2) return;
                }
            }
            if (v1d_m != 63) fails_v1d++;
            if (vav_m != 63) fails_vavoid++;
            if (min_sz >= 3) {
                bool cyc = true;
                for (int i = 0; i < 6; ++i)
                    if (__builtin_popcount(inn[i]) != 1 || __builtin_popcount(out[i]) != 1) cyc = false;
                if (!cyc) non_cycle_tight++;
            }
            return;
        }
        int u = pairs[e][0], v = pairs[e][1];
        // 0: no arc
        rec(e + 1);
        // 1: u -> v
        out[u] |= (1u << v); inn[v] |= (1u << u);
        rec(e + 1);
        out[u] &= ~(1u << v); inn[v] &= ~(1u << u);
        // 2: v -> u
        out[v] |= (1u << u); inn[u] |= (1u << v);
        rec(e + 1);
        out[v] &= ~(1u << u); inn[u] &= ~(1u << v);
    };

    memset(out, 0, sizeof(out));
    memset(inn, 0, sizeof(inn));
    rec(0);
    cout << "EXHAUSTIVE n=6 ORIENTED: total_sf=" << total_sf
         << " V1D_fails=" << fails_v1d
         << " V-Avoid_fails=" << fails_vavoid
         << " non_cycle_tight_even=" << non_cycle_tight << "\n";
    return 0;
}
