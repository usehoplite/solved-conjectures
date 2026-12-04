#include <iostream>
#include <vector>
#include <cstdint>
#include <chrono>

// Exhaustive verification of V1D-SQK on all source-free digraphs (incl. digons) for n = 2..5.
// By the Non-Essential Vertex Theorem, V1D-SQK at n=5 proves Strict Even-Order SQK at n=6
// for ALL 2^30 digraphs (incl. digons).

static bool check_v1d_n(int n, const uint8_t out[5]) {
    const int full = (1 << n) - 1;
    const int max_q = n / 2;
    uint8_t covered_targets = 0;

    // Enumerate all subsets Q of size 1..max_q
    for (int mask = 1; mask <= full; ++mask) {
        int sz = __builtin_popcount(mask);
        if (sz > max_q) continue;
        // Check independence and compute N^+[Q]
        int n1 = mask;
        bool indep = true;
        int m = mask;
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            if (out[u] & mask) { indep = false; break; }
            n1 |= out[u];
        }
        if (!indep) continue;
        // Compute N^{++}[Q]
        int n2 = n1;
        int m1 = n1 & ~mask;
        while (m1) {
            int u = __builtin_ctz(m1);
            m1 &= m1 - 1;
            n2 |= out[u];
        }
        if (n2 == full) {
            covered_targets |= (uint8_t)n1;
            if (covered_targets == full) return true;
        }
    }
    return covered_targets == full;
}

int main() {
    auto t0 = std::chrono::steady_clock::now();
    for (int n = 2; n <= 5; ++n) {
        // Generate all source-free digraphs on n vertices by choosing in-neighborhood of each vertex
        // Wait: choosing in-neighborhood of v from {0..n-1}\{v} non-empty => (2^{n-1}-1)^n digraphs!
        int choices = (1 << (n - 1)) - 1;
        std::vector<uint8_t> in_masks[5];
        for (int v = 0; v < n; ++v) {
            for (int c = 1; c <= choices; ++c) {
                uint8_t mask = 0;
                int bit = 0;
                for (int u = 0; u < n; ++u) {
                    if (u == v) continue;
                    if (c & (1 << bit)) mask |= (1 << u);
                    ++bit;
                }
                in_masks[v].push_back(mask);
            }
        }
        long long total = 0, fails = 0;
        uint8_t in_sel[5] = {0};
        auto dfs = [&](auto& self, int v) -> void {
            if (v == n) {
                ++total;
                uint8_t out[5] = {0};
                for (int y = 0; y < n; ++y) {
                    uint8_t im = in_sel[y];
                    while (im) {
                        int x = __builtin_ctz(im);
                        im &= im - 1;
                        out[x] |= (1 << y);
                    }
                }
                if (!check_v1d_n(n, out)) ++fails;
                return;
            }
            for (uint8_t im : in_masks[v]) {
                in_sel[v] = im;
                self(self, v + 1);
            }
        };
        dfs(dfs, 0);
        std::cout << "n=" << n << ": sf_digraphs=" << total << ", v1d_fails=" << fails << "\n";
    }
    auto t1 = std::chrono::steady_clock::now();
    double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    std::cout << "Elapsed: " << ms << " ms\n";
    return 0;
}
