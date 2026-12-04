#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[20], in[20];
    Digraph(int n=0) : n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    void add(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    bool source_free() const { for (int i = 0; i < n; ++i) if (!in[i]) return false; return true; }
    bool has_ok(uint32_t mask) const {
        if (!mask) return true;
        function<bool(uint32_t, uint32_t)> dfs = [&](uint32_t need, uint32_t allow) -> bool {
            if (!need) return true;
            int bv = -1, bd = 100;
            for (uint32_t t = need; t; t &= t - 1) {
                int v = __builtin_ctz(t);
                uint32_t doms = ((1u << v) | in[v]) & allow;
                int d = __builtin_popcount(doms);
                if (d == 0) return false;
                if (d < bd) { bd = d; bv = v; if (d == 1) break; }
            }
            for (uint32_t doms = ((1u << bv) | in[bv]) & allow; doms; doms &= doms - 1) {
                int u = __builtin_ctz(doms);
                if (dfs(need & ~((1u << u) | out[u]), allow & ~((1u << u) | out[u] | in[u]))) return true;
            }
            return false;
        };
        return dfs(mask, mask);
    }
    // Exact 2-KP check via DP over all 2^n subsets (works up to n=11 easily!)
    bool is_2kp() const {
        int N = 1 << n;
        vector<uint8_t> okp(N, 1);
        for (int m = 1; m < N; ++m) {
            bool sub_ok = true;
            for (int i = 0; i < n; ++i) {
                if ((m >> i) & 1) {
                    if (!okp[m ^ (1 << i)]) { sub_ok = false; break; }
                }
            }
            if (!sub_ok) { okp[m] = 0; continue; }
            if (!has_ok(m)) okp[m] = 0;
        }
        int full = N - 1;
        for (int m = 0; m < N; ++m) {
            if (okp[m] && okp[full ^ m]) return true;
        }
        return false;
    }
};

int main() {
    mt19937_64 rng(12345);
    cout << "=== Exact 2-KP Check on 4-Colorable + 1 Vertex (n=6..10) ===\n";
    for (int n = 6; n <= 10; ++n) {
        int tested = 0, not_2kp = 0;
        int trials = (n <= 8 ? 10000 : (n == 9 ? 4000 : 1500));
        for (int t = 0; t < trials; ++t) {
            vector<int> col(n);
            col[0] = 4;
            for (int i = 1; i < 5; ++i) col[i] = i - 1;
            for (int i = 5; i < n; ++i) col[i] = rng() % 4;
            Digraph D(n);
            double p = 0.70 + 0.30 * ((double)(rng() % 100) / 100.0);
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (col[i] != col[j] && ((double)(rng() % 10000) / 10000.0) < p) {
                        if (rng() & 1) D.add(i, j); else D.add(j, i);
                    }
            if (!D.source_free() || D.has_ok((1u << n) - 1)) continue;
            tested++;
            if (!D.is_2kp()) {
                not_2kp++;
                if (not_2kp == 1) {
                    cout << "  FOUND non-2-KP 4-col+1v at n=" << n << "!\n";
                }
            }
        }
        cout << "n=" << n << " (4col+1v, ok=0): tested=" << tested << " not_2kp=" << not_2kp << "\n";
    }

    cout << "\n=== Exact 2-KP Check on General 5-Colorable (n=7..10) ===\n";
    for (int n = 7; n <= 10; ++n) {
        int tested = 0, not_2kp = 0;
        int trials = (n <= 8 ? 10000 : (n == 9 ? 4000 : 1500));
        for (int t = 0; t < trials; ++t) {
            vector<int> col(n);
            for (int i = 0; i < 5; ++i) col[i] = i;
            for (int i = 5; i < n; ++i) col[i] = rng() % 5;
            Digraph D(n);
            double p = 0.70 + 0.30 * ((double)(rng() % 100) / 100.0);
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (col[i] != col[j] && ((double)(rng() % 10000) / 10000.0) < p) {
                        if (rng() & 1) D.add(i, j); else D.add(j, i);
                    }
            if (!D.source_free() || D.has_ok((1u << n) - 1)) continue;
            tested++;
            if (!D.is_2kp()) {
                not_2kp++;
                if (not_2kp == 1) {
                    cout << "  FOUND non-2-KP 5-col at n=" << n << "!\n";
                }
            }
        }
        cout << "n=" << n << " (5-col, ok=0): tested=" << tested << " not_2kp=" << not_2kp << "\n";
    }
    return 0;
}
