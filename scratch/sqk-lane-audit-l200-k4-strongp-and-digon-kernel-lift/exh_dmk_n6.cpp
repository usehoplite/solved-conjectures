#include <iostream>
#include <vector>
#include <cstdint>
#include <chrono>

using namespace std;

static inline bool has_out_kernel(int n, const uint8_t adj[6]) {
    int full = (1 << n) - 1;
    for (int mask = 1; mask <= full; ++mask) {
        int cov = mask;
        bool indep = true;
        for (int u = 0; u < n; ++u) {
            if (mask & (1 << u)) {
                if (adj[u] & mask) { indep = false; break; }
                cov |= adj[u];
            }
        }
        if (indep && cov == full) return true;
    }
    return false;
}

static inline bool weak_2_is_cover(int n, const uint8_t adj[6]) {
    int full = (1 << n) - 1;
    int is_mask[64], is_cov[64];
    int cnt = 0;
    for (int mask = 0; mask <= full; ++mask) {
        int cov = mask;
        bool indep = true;
        for (int u = 0; u < n; ++u) {
            if (mask & (1 << u)) {
                if (adj[u] & mask) { indep = false; break; }
                cov |= adj[u];
            }
        }
        if (indep) {
            if (cov == full) return true;
            is_mask[cnt] = mask;
            is_cov[cnt] = cov;
            ++cnt;
        }
    }
    for (int i = 0; i < cnt; ++i) {
        for (int j = i + 1; j < cnt; ++j) {
            if ((is_mask[i] & is_mask[j]) == 0 && (is_cov[i] | is_cov[j]) == full) {
                return true;
            }
        }
    }
    return false;
}

int main() {
    auto t0 = chrono::steady_clock::now();

    // n = 4: all 4096 loopless digraphs
    {
        int n = 4;
        uint8_t masks[4][8];
        for (int u = 0; u < n; ++u) {
            int c = 0;
            for (int m = 0; m < (1 << n); ++m) {
                if (m & (1 << u)) continue;
                masks[u][c++] = (uint8_t)m;
            }
        }
        long long total = 0, kless = 0, fails = 0;
        uint8_t adj[6] = {0};
        for (int i0 = 0; i0 < 8; ++i0) { adj[0] = masks[0][i0];
        for (int i1 = 0; i1 < 8; ++i1) { adj[1] = masks[1][i1];
        for (int i2 = 0; i2 < 8; ++i2) { adj[2] = masks[2][i2];
        for (int i3 = 0; i3 < 8; ++i3) { adj[3] = masks[3][i3];
            ++total;
            if (!has_out_kernel(n, adj)) {
                ++kless;
                if (!weak_2_is_cover(n, adj)) ++fails;
            }
        }}}}
        cout << "n=4 ALL: total=" << total << " kernel_less=" << kless << " weak2is_fails=" << fails << "\n";
    }

    // n = 5: all 1,048,576 loopless digraphs
    {
        int n = 5;
        uint8_t masks[5][16];
        for (int u = 0; u < n; ++u) {
            int c = 0;
            for (int m = 0; m < (1 << n); ++m) {
                if (m & (1 << u)) continue;
                masks[u][c++] = (uint8_t)m;
            }
        }
        long long total = 0, kless = 0, fails = 0;
        uint8_t adj[6] = {0};
        for (int i0 = 0; i0 < 16; ++i0) { adj[0] = masks[0][i0];
        for (int i1 = 0; i1 < 16; ++i1) { adj[1] = masks[1][i1];
        for (int i2 = 0; i2 < 16; ++i2) { adj[2] = masks[2][i2];
        for (int i3 = 0; i3 < 16; ++i3) { adj[3] = masks[3][i3];
        for (int i4 = 0; i4 < 16; ++i4) { adj[4] = masks[4][i4];
            ++total;
            if (!has_out_kernel(n, adj)) {
                ++kless;
                if (!weak_2_is_cover(n, adj)) ++fails;
            }
        }}}}}
        cout << "n=5 ALL: total=" << total << " kernel_less=" << kless << " weak2is_fails=" << fails << "\n";
    }

    // n = 6: all 16,777,216 loopless digraphs with Delta+ <= 2
    {
        int n = 6;
        uint8_t masks[6][16];
        for (int u = 0; u < n; ++u) {
            int c = 0;
            for (int m = 0; m < (1 << n); ++m) {
                if (m & (1 << u)) continue;
                if (__builtin_popcount(m) <= 2) masks[u][c++] = (uint8_t)m;
            }
            if (c != 16) { cerr << "Error count\n"; return 1; }
        }
        long long total = 0, kless = 0, fails = 0;
        uint8_t adj[6] = {0};
        for (int i0 = 0; i0 < 16; ++i0) { adj[0] = masks[0][i0];
        for (int i1 = 0; i1 < 16; ++i1) { adj[1] = masks[1][i1];
        for (int i2 = 0; i2 < 16; ++i2) { adj[2] = masks[2][i2];
        for (int i3 = 0; i3 < 16; ++i3) { adj[3] = masks[3][i3];
        for (int i4 = 0; i4 < 16; ++i4) { adj[4] = masks[4][i4];
        for (int i5 = 0; i5 < 16; ++i5) { adj[5] = masks[5][i5];
            ++total;
            if (!has_out_kernel(n, adj)) {
                ++kless;
                if (!weak_2_is_cover(n, adj)) ++fails;
            }
        }}}}}}
        cout << "n=6 Delta+<=2: total=" << total << " kernel_less=" << kless << " weak2is_fails=" << fails << "\n";
    }

    auto t1 = chrono::steady_clock::now();
    cout << "Elapsed ms: " << chrono::duration_cast<chrono::milliseconds>(t1 - t0).count() << "\n";
    return 0;
}
