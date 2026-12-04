#include <bits/stdc++.h>
using namespace std;

// Adversarial SA attacking max-|N^+[S]| QK Out-Kernel Remainder on 5-colorable digraphs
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
    // Direct construction test: take a 3-colorable C_3 = {0->1->2->0}, plus a vertex 3 (color 3)
    // beating a giant independent set I of color 4 (size 5) and having arcs to beat C_3?
    // Wait: if 3 beats I and C_3 beats 3? Then 3 is NOT a QK unless 3 reaches C_3 in 2 steps via I!
    // Put 3 -> I -> {0,1,2} (all of I beats all of C_3), and C_3 -> 3!
    // Check:
    //   - Colors: 0:c0, 1:c1, 2:c2, 3:c3, I={4,5,6,7,8}:c4 (5-colorable! n=9!)
    //   - S = {3}: independent! N^+[3] = {3} U I (size 6), N^+(N^+(3)) = C_3!
    //     SO {3} IS A QK OF H!!
    //     Its remainder H - N^+[{3}] = C_3 = {0,1,2} HAS NO OUT-KERNEL!!
    //   - What are ALL OTHER QKs of H?
    //     Any QK not containing 3 must reach 3 in <=2 steps:
    //     e.g., {0} has N^+[0] = {0, 1, 3} (size 3), reaches I via 3 -> I (2 steps), reaches 2 via 0 -> 1 -> 2 (2 steps)!
    //     So {0}, {1}, {2} are QKs with |N^+| = 3 < 6!
    //     What about I? I -> C_3 -> 3, so I is a QK with N^+[I] = I U C_3 (size 8 > 6!!)!
    //     OH! I has |N^+[I]| = 8 > 6!
    //     To make {3} have the UNIQUE max |N^+[S]|, just make I NOT independent? No, I is color 4.
    //     Make I have size 2 ({4,5}), and 3 -> {4,5} -> C_3, wait then |N^+[I]| = 5 vs |N^+[{3}]| = 3.
    //     So let's test SA on n=11, 13, 15 to see if max-|N^+[S]| can be broken!
    mt19937 rng(42);
    for (int n : {10, 12, 14}) {
        for (int trial = 0; trial < 30; trial++) {
            Digraph D(n);
            for (int i = 0; i < n; i++) D.col[i] = i % 5;
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++)
                    if (D.col[i] != D.col[j] && rng() % 3 != 0) {
                        if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                    }
            auto score = [&](const Digraph& G) -> int {
                vector<uint32_t> qks; G.find_all_qks(qks);
                uint32_t full = (1u << G.n) - 1u;
                int max_good = -1, max_bad = -1;
                for (uint32_t S : qks) {
                    int sz = __builtin_popcount(G.out_closed(S));
                    if (G.has_out_kernel(full & ~G.out_closed(S))) max_good = max(max_good, sz);
                    else max_bad = max(max_bad, sz);
                }
                if (max_bad > max_good) return -1;
                return (max_good - max_bad + 1);
            };
            int cur = score(D);
            for (int step = 0; step < 600; step++) {
                if (cur == -1) {
                    cout << "REFUTED max-|N^+[S]| Out-Kernel Remainder on 5-col at n=" << n << "!\n";
                    goto next_n;
                }
                int u = rng() % n, v = rng() % n;
                if (u == v || D.col[u] == D.col[v]) continue;
                bool uv = (D.out[u] >> v) & 1, vu = (D.out[v] >> u) & 1;
                D.rem_arc(u, v); D.rem_arc(v, u);
                int st = rng() % 3;
                if (st == 1) D.add_arc(u, v); else if (st == 2) D.add_arc(v, u);
                int nxt = score(D);
                if (nxt <= cur || uniform_real_distribution<>(0,1)(rng) < exp((cur - nxt) / 1.5)) cur = nxt;
                else { D.rem_arc(u, v); D.rem_arc(v, u); if (uv) D.add_arc(u, v); if (vu) D.add_arc(v, u); }
            }
        }
        cout << "n=" << n << ": max-|N^+[S]| NOT refuted.\n";
        next_n:;
    }
    return 0;
}
