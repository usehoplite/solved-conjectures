#include <bits/stdc++.h>
using namespace std;

// On hard 5-colorable digraphs (found by SA minimizing bip_qks), test which canonical QKs
// have bipartite / out-kernel remainders:
// 1. max |N^+[S]| QK
// 2. min |S| QK
// 3. max |S| QK
// 4. CL with vertex order sorted by descending out-degree / ascending in-degree / color-grouped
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
};

int main() {
    mt19937 rng(12345);
    int n = 15;
    int maxN1_bip_fail = 0, maxN1_ok_fail = 0, tested_hard = 0;
    for (int trial = 0; trial < 30; trial++) {
        Digraph D(n);
        for (int i = 0; i < n; i++) D.col[i] = i % 5;
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if (D.col[i] != D.col[j] && rng() % 5 != 0) {
                    if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                }
        auto eval = [&](const Digraph& G) -> int {
            vector<uint32_t> qks; G.find_all_qks(qks);
            uint32_t full = (1u << G.n) - 1u;
            int cnt = 0;
            for (uint32_t S : qks) if (G.is_bipartite(full & ~G.out_closed(S))) cnt++;
            int pen = (qks.size() < 10) ? (10 - (int)qks.size()) * 50 : 0;
            return cnt * 10 + pen;
        };
        int cur = eval(D);
        for (int step = 0; step < 600; step++) {
            int u = rng() % n, v = rng() % n;
            if (u == v || D.col[u] == D.col[v]) continue;
            bool uv = (D.out[u] >> v) & 1, vu = (D.out[v] >> u) & 1;
            D.rem_arc(u, v); D.rem_arc(v, u);
            int st = rng() % 3;
            if (st == 1) D.add_arc(u, v); else if (st == 2) D.add_arc(v, u);
            int nxt = eval(D);
            if (nxt <= cur || uniform_real_distribution<>(0,1)(rng) < exp((cur - nxt) / 3.0)) cur = nxt;
            else { D.rem_arc(u, v); D.rem_arc(v, u); if (uv) D.add_arc(u, v); if (vu) D.add_arc(v, u); }
        }
        vector<uint32_t> qks; D.find_all_qks(qks);
        uint32_t full = (1u << n) - 1u;
        int max_n1 = -1;
        for (uint32_t S : qks) max_n1 = max(max_n1, __builtin_popcount(D.out_closed(S)));
        bool any_maxN1_bip = false, any_maxN1_ok = false;
        for (uint32_t S : qks) {
            if (__builtin_popcount(D.out_closed(S)) == max_n1) {
                uint32_t rem = full & ~D.out_closed(S);
                if (D.is_bipartite(rem)) any_maxN1_bip = true;
                if (D.has_out_kernel(rem)) any_maxN1_ok = true;
            }
        }
        tested_hard++;
        if (!any_maxN1_bip) maxN1_bip_fail++;
        if (!any_maxN1_ok) maxN1_ok_fail++;
    }
    cout << "Hard 5-col n=15 (" << tested_hard << " trials): max-|N^+[S]| fails bip=" << maxN1_bip_fail
         << ", fails out-kernel=" << maxN1_ok_fail << "\n";
    return 0;
}
