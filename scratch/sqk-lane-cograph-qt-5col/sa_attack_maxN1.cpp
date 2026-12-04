#include <bits/stdc++.h>
using namespace std;

// Test if a 5-colorable digraph can have EVERY max-|N^+[S]| QK fail Out-Kernel Remainder!
struct Digraph {
    int n;
    uint32_t out[24], in[24];
    int col[24];
    Digraph(int n=0) : n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); memset(col, 0, sizeof(col)); }
    void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    void rem_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    uint32_t out_closed(uint32_t S) const {
        uint32_t res = S, m = S;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; res |= out[u]; }
        return res;
    }
    bool solve_ok(uint32_t uncov, uint32_t cand) const {
        if (uncov == 0) return true;
        int best_cnt = 100; uint32_t best_cov = 0;
        uint32_t m = uncov;
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            uint32_t cov = (in[v] | (1u << v)) & cand;
            int cnt = __builtin_popcount(cov);
            if (cnt == 0) return false;
            if (cnt < best_cnt) { best_cnt = cnt; best_cov = cov; if (cnt == 1) break; }
        }
        uint32_t c = best_cov;
        while (c) {
            int u = __builtin_ctz(c); c &= c - 1;
            if (solve_ok(uncov & ~(out[u] | (1u << u)), cand & ~(out[u] | in[u] | (1u << u)))) return true;
        }
        return false;
    }
    bool has_out_kernel(uint32_t M) const { return M == 0 || solve_ok(M, M); }
    void find_all_qks(vector<uint32_t>& qks) const {
        qks.clear();
        uint32_t full = (1u << n) - 1u;
        uint32_t reach2[24];
        for (int u = 0; u < n; u++) reach2[u] = (1u << u) | out[u] | out_closed(out[u]);
        function<void(uint32_t, uint32_t, uint32_t)> dfs = [&](uint32_t S, uint32_t cand, uint32_t n2) {
            if (n2 == full) qks.push_back(S);
            if (cand == 0) return;
            uint32_t c = cand;
            while (c) {
                int u = __builtin_ctz(c); c &= c - 1;
                dfs(S | (1u << u), c & ~(out[u] | in[u]), n2 | reach2[u]);
            }
        };
        dfs(0, full, 0);
    }
};

int main() {
    mt19937 rng(777);
    int n = 13;
    for (int trial = 0; trial < 2000; trial++) {
        Digraph D(n);
        for (int i = 0; i < n; i++) D.col[i] = i % 5;
        double p = 0.4 + 0.5 * (trial % 5) / 4.0;
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if (D.col[i] != D.col[j] && uniform_real_distribution<>(0,1)(rng) < p) {
                    if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                }
        vector<uint32_t> qks; D.find_all_qks(qks);
        uint32_t full = (1u << n) - 1u;
        int max_n1 = -1;
        for (uint32_t S : qks) max_n1 = max(max_n1, __builtin_popcount(D.out_closed(S)));
        bool any_ok = false;
        for (uint32_t S : qks) {
            if (__builtin_popcount(D.out_closed(S)) == max_n1) {
                if (D.has_out_kernel(full & ~D.out_closed(S))) { any_ok = true; break; }
            }
        }
        if (!any_ok) {
            cout << "REFUTED max-|N^+[S]| Out-Kernel Remainder on 5-col at trial=" << trial << " (n=" << n << ", max_n1=" << max_n1 << ")!\n";
            return 0;
        }
    }
    cout << "0/2000 random 5-col n=13 failures for max-|N^+[S]| Out-Kernel Remainder.\n";
    return 0;
}
