#include <bits/stdc++.h>
using namespace std;

// Check if ANY 10-pair 2-color-kernel QK works on 5-colorable digraphs (trying ALL out-kernels K_ab of C_a U C_b,
// and trying ALL extensions to Q(H)), AND also test if we can construct a 5-colorable counterexample
// to Bipartite Remainder using a C5-blowup / G13-inspired seed!
struct Digraph {
    int n;
    uint32_t out[24], in[24];
    int col[24];
    Digraph(int n=0) : n(n) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
        memset(col, 0, sizeof(col));
    }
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
            if (solve_ok(uncov & ~(out[u] | (1u << u)), cand & ~(out[u] | in[u] | (1u << u))))
                return true;
        }
        return false;
    }
    bool has_out_kernel(uint32_t M) const { return M == 0 || solve_ok(M, M); }
    bool is_bipartite(uint32_t M) const {
        int c[24]; memset(c, -1, sizeof(c));
        for (int i = 0; i < n; i++) {
            if (!(M & (1u << i)) || c[i] != -1) continue;
            int q[24], h = 0, t = 0;
            c[i] = 0; q[t++] = i;
            while (h < t) {
                int u = q[h++];
                uint32_t adj = (out[u] | in[u]) & M;
                while (adj) {
                    int v = __builtin_ctz(adj); adj &= adj - 1;
                    if (c[v] == -1) { c[v] = c[u] ^ 1; q[t++] = v; }
                    else if (c[v] == c[u]) return false;
                }
            }
        }
        return true;
    }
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
    // Check if S has N^+[S] covering ALL of C_a U C_b for some pair (a,b)
    bool covers_two_colors(uint32_t S, const uint32_t cmask[5]) const {
        uint32_t n1 = out_closed(S);
        int cov = 0;
        for (int c = 0; c < 5; c++) if ((cmask[c] & ~n1) == 0) cov++;
        return cov >= 2;
    }
};

int main() {
    mt19937 rng(5555);
    // Test: in a 5-colorable digraph, does there ALWAYS exist a QK S whose N^+[S] covers at least 2 color classes?
    // (Wait: if N^+[S] covers 2 color classes, then H - N^+[S] is 3-colorable; if it covers 3 color classes, H - N^+[S] is bipartite!)
    int tested = 0, no_2col_qk = 0, no_3col_qk = 0;
    for (int trial = 0; trial < 5000; trial++) {
        int n = 10 + (trial % 6);
        Digraph D(n);
        uint32_t cmask[5] = {0,0,0,0,0};
        for (int i = 0; i < n; i++) { D.col[i] = i % 5; cmask[D.col[i]] |= (1u << i); }
        double p = 0.5 + 0.5 * (trial % 5) / 4.0;
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if (D.col[i] != D.col[j] && uniform_real_distribution<>(0,1)(rng) < p) {
                    if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                }
        vector<uint32_t> qks;
        D.find_all_qks(qks);
        tested++;
        bool has2 = false, has3 = false;
        for (uint32_t S : qks) {
            uint32_t n1 = D.out_closed(S);
            int cov = 0;
            for (int c = 0; c < 5; c++) if ((cmask[c] & ~n1) == 0) cov++;
            if (cov >= 2) has2 = true;
            if (cov >= 3) has3 = true;
        }
        if (!has2) no_2col_qk++;
        if (!has3) no_3col_qk++;
    }
    cout << "Random 5-col (" << tested << "): no QK covering >=2 colors = " << no_2col_qk
         << ", no QK covering >=3 colors = " << no_3col_qk << "\n";
    return 0;
}
