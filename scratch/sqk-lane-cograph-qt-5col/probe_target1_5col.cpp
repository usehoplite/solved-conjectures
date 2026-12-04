#include <bits/stdc++.h>
using namespace std;

// Fast bitset digraph up to n=24
struct Digraph {
    int n;
    uint32_t out[24];
    uint32_t in[24];
    int col[24];
    Digraph(int n=0) : n(n) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
        memset(col, 0, sizeof(col));
    }
    void add_arc(int u, int v) {
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void rem_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool is_indep(uint32_t S) const {
        uint32_t m = S;
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            if (out[u] & S) return false;
        }
        return true;
    }
    uint32_t out_closed(uint32_t S) const {
        uint32_t res = S, m = S;
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            res |= out[u];
        }
        return res;
    }
    bool is_qk(uint32_t S) const {
        if (!is_indep(S)) return false;
        uint32_t n1 = out_closed(S);
        uint32_t n2 = out_closed(n1);
        return n2 == ((1u << n) - 1u);
    }
    // Check if induced subdigraph on mask M has an out-kernel
    bool has_out_kernel(uint32_t M) const {
        if (M == 0) return true;
        // Backtracking search for independent set K <= M with out_closed(K) >= M
        return dfs_kernel(M, 0, 0);
    }
    bool dfs_kernel(uint32_t rem, uint32_t avail_mask, uint32_t K) const {
        // rem: vertices in M not yet covered by K
        // Wait: better to pass (uncovered, allowed_to_pick)
        return false;
    }
    bool has_out_kernel_fast(uint32_t M) const {
        if (M == 0) return true;
        return solve_ok(M, M);
    }
    bool solve_ok(uint32_t uncov, uint32_t cand) const {
        if (uncov == 0) return true;
        // Pick an uncovered vertex v with fewest options in cand that cover it (itself or in-neighbors in cand)
        int best_v = -1, best_cnt = 100;
        uint32_t best_cov = 0;
        uint32_t m = uncov;
        while (m) {
            int v = __builtin_ctz(m);
            m &= m - 1;
            uint32_t cov = (in[v] | (1u << v)) & cand;
            int cnt = __builtin_popcount(cov);
            if (cnt == 0) return false;
            if (cnt < best_cnt) {
                best_cnt = cnt;
                best_v = v;
                best_cov = cov;
                if (cnt == 1) break;
            }
        }
        // Branch on u in best_cov
        uint32_t c = best_cov;
        while (c) {
            int u = __builtin_ctz(c);
            c &= c - 1;
            // Pick u into K: covers u and out[u]; forbids u, out[u], in[u] from cand
            uint32_t new_uncov = uncov & ~(out[u] | (1u << u));
            uint32_t new_cand = cand & ~(out[u] | in[u] | (1u << u));
            if (solve_ok(new_uncov, new_cand)) return true;
        }
        return false;
    }
    // Check if induced subdigraph on M is bipartite (2-colorable)
    bool is_bipartite(uint32_t M) const {
        int c[24];
        memset(c, -1, sizeof(c));
        for (int i = 0; i < n; i++) {
            if (!(M & (1u << i)) || c[i] != -1) continue;
            queue<int> q;
            c[i] = 0; q.push(i);
            while (!q.empty()) {
                int u = q.front(); q.pop();
                uint32_t adj = (out[u] | in[u]) & M;
                while (adj) {
                    int v = __builtin_ctz(adj);
                    adj &= adj - 1;
                    if (c[v] == -1) { c[v] = c[u] ^ 1; q.push(v); }
                    else if (c[v] == c[u]) return false;
                }
            }
        }
        return true;
    }
    // Find ALL QKs via Bron-Kerbosch-like or simple branch-and-bound on independent sets
    void find_all_qks(vector<uint32_t>& qks) const {
        qks.clear();
        uint32_t full = (1u << n) - 1u;
        function<void(uint32_t, uint32_t, uint32_t)> dfs = [&](uint32_t S, uint32_t cand, uint32_t n2) {
            if (n2 == full) {
                qks.push_back(S);
            }
            // Pruning: even if we added all of cand, can we reach full?
            // Quick check: if cand == 0, return
            if (cand == 0) return;
            // Pick lowest bit in cand
            uint32_t c = cand;
            while (c) {
                int u = __builtin_ctz(c);
                c &= c - 1;
                uint32_t S2 = S | (1u << u);
                uint32_t cand2 = c & ~(out[u] | in[u]);
                uint32_t n2_new = n2 | (1u << u) | out[u] | out_closed(out[u]);
                dfs(S2, cand2, n2_new);
            }
        };
        dfs(0, full, 0);
    }
    // Construct a 10-pair 2-color-kernel QK for pair (a, b):
    // Find an out-kernel K of H[C_a U C_b] (exists by Richardson since bipartite!),
    // then find a QK Q' of H - N^+[K] - N^-(K)? Wait: if we just take any QK of H[V \ (N^+[K] U N^-(K))],
    // wait: if Q' has no arcs to/from K, is K U Q' a QK of H?
    // Wait: a vertex w in N^-(K) \ N^+[K] might NOT be reached by K U Q' in <=2 steps!
    // Instead, how did Lane 46 construct the 10-pair 2-color-kernel QK?
    // Let's do: first find out-kernel K of H[C_a U C_b]; wait: if we instead take Q' in Q(H - N^+[K]),
    // and set S = Q' U (K \ N^+(Q'))? No, K has no arcs to Q', wait: Q' might have arcs to K!
    // If Q' has arcs to K, then K \ N^+(Q') has NO arcs from Q', and K has NO arcs to Q' (since Q' <= V \ N^+[K])!
    // SO S = Q' U (K \ N^+(Q')) IS INDEPENDENT AND IS A QK OF H!!
    // Wait: let's check! Every vertex in V \ N^+[K] is at dist <=2 from Q'. Every vertex in K \ N^+(Q') is in S.
    // Every vertex in K \cap N^+(Q') is at dist 1 from Q'. Every vertex in N^+(K) has an in-neighbor in K,
    // which is at dist <=1 from S, so dist <=2 from S!
    // AND wait: N^+[S] might NOT contain all of C_a U C_b if some k in K was removed into N^+(Q')!
    // Wait: if k in K was removed, k is in N^+(Q') <= N^+[S], and N^+(k) might NOT be in N^+[S]!
    // Wait: if we want N^+[S] >= C_a U C_b, we need K <= S, i.e., NO vertex of Q' has an arc to K!
    // So in the standard Richardson/CL way: take K = out-kernel of H[C_a U C_b], then does S = Q' U (K \ N^+(Q')) still have remainder <= 3-colorable?
    // Not necessarily <= 3-colorable if N^+(k) \cap (C_a U C_b) is uncovered!
    // Let's check BOTH: (1) S = Q' U (K \ N^+(Q')) where Q' is a QK of H - N^+[K], AND (2) all QKs S of H!
    uint32_t make_cl_qk(uint32_t M) const {
        // Simple greedy Chvatal-Lovasz QK on induced subdigraph M
        if (M == 0) return 0;
        int u = __builtin_ctz(M);
        uint32_t M2 = M & ~(out[u] | (1u << u));
        uint32_t Q = make_cl_qk(M2);
        if ((out_closed(Q) & (1u << u)) == 0) Q |= (1u << u);
        return Q;
    }
    bool find_out_kernel_on(uint32_t M, uint32_t& K_out) const {
        if (M == 0) { K_out = 0; return true; }
        function<bool(uint32_t, uint32_t, uint32_t)> dfs = [&](uint32_t uncov, uint32_t cand, uint32_t K) {
            if (uncov == 0) { K_out = K; return true; }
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
                if (dfs(uncov & ~(out[u] | (1u << u)), cand & ~(out[u] | in[u] | (1u << u)), K | (1u << u)))
                    return true;
            }
            return false;
        };
        return dfs(M, M, 0);
    }
};

// Score a 5-colorable digraph for SA:
// returns (num_outk_qks, num_bip_qks, num_all_qks)
struct Eval {
    int all_qks, outk_qks, bip_qks, pair_ok;
};

Eval evaluate(const Digraph& D) {
    vector<uint32_t> qks;
    D.find_all_qks(qks);
    uint32_t full = (1u << D.n) - 1u;
    int outk = 0, bip = 0;
    for (uint32_t S : qks) {
        uint32_t rem = full & ~D.out_closed(S);
        if (D.is_bipartite(rem)) { bip++; outk++; }
        else if (D.has_out_kernel_fast(rem)) { outk++; }
    }
    // Also test 10-pair 2-color-kernel QKs
    int pair_ok = 0;
    uint32_t cmask[5] = {0,0,0,0,0};
    for (int i = 0; i < D.n; i++) cmask[D.col[i]] |= (1u << i);
    for (int a = 0; a < 5; a++) {
        for (int b = a + 1; b < 5; b++) {
            uint32_t Kab = 0;
            if (D.find_out_kernel_on(cmask[a] | cmask[b], Kab)) {
                uint32_t rem1 = full & ~D.out_closed(Kab);
                uint32_t Qp = D.make_cl_qk(rem1);
                uint32_t S = Qp | (Kab & ~D.out_closed(Qp));
                uint32_t rem2 = full & ~D.out_closed(S);
                if (D.has_out_kernel_fast(rem2)) pair_ok++;
            }
        }
    }
    return {(int)qks.size(), outk, bip, pair_ok};
}

int main() {
    mt19937 rng(42);
    // SA to minimize outk_qks (and separately pair_ok) on 5-colorable digraphs n=12..18
    for (int mode = 0; mode < 2; mode++) {
        bool allow_digons = (mode == 1);
        cout << "=== SA 5-colorable Out-Kernel Remainder (digons=" << allow_digons << ") ===\n";
        for (int n : {12, 15, 18}) {
            int best_outk = 999999, best_bip = 999999, best_pair = 999999;
            for (int trial = 0; trial < 25; trial++) {
                Digraph D(n);
                for (int i = 0; i < n; i++) D.col[i] = i % 5;
                double p = 0.4 + 0.5 * (trial % 5) / 4.0;
                for (int i = 0; i < n; i++) {
                    for (int j = i + 1; j < n; j++) {
                        if (D.col[i] == D.col[j]) continue;
                        if (uniform_real_distribution<>(0,1)(rng) < p) {
                            if (allow_digons && uniform_real_distribution<>(0,1)(rng) < 0.25) {
                                D.add_arc(i, j); D.add_arc(j, i);
                            } else if (rng() & 1) {
                                D.add_arc(i, j);
                            } else {
                                D.add_arc(j, i);
                            }
                        }
                    }
                }
                Eval cur = evaluate(D);
                int cur_cost = cur.outk_qks * 100 + cur.bip_qks * 10 + cur.pair_ok;
                for (int step = 0; step < 600; step++) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v || D.col[u] == D.col[v]) continue;
                    bool uv = (D.out[u] >> v) & 1;
                    bool vu = (D.out[v] >> u) & 1;
                    // Propose random new state among {00, 10, 01} (and 11 if digons)
                    int st = rng() % (allow_digons ? 4 : 3);
                    D.rem_arc(u, v); D.rem_arc(v, u);
                    if (st == 1) D.add_arc(u, v);
                    else if (st == 2) D.add_arc(v, u);
                    else if (st == 3) { D.add_arc(u, v); D.add_arc(v, u); }

                    Eval nxt = evaluate(D);
                    int nxt_cost = nxt.outk_qks * 100 + nxt.bip_qks * 10 + nxt.pair_ok;
                    double T = 15.0 * (1.0 - (double)step / 600.0) + 0.1;
                    if (nxt_cost <= cur_cost || uniform_real_distribution<>(0,1)(rng) < exp((cur_cost - nxt_cost) / T)) {
                        cur = nxt; cur_cost = nxt_cost;
                        if (cur.outk_qks < best_outk) best_outk = cur.outk_qks;
                        if (cur.bip_qks < best_bip) best_bip = cur.bip_qks;
                        if (cur.pair_ok < best_pair) best_pair = cur.pair_ok;
                    } else {
                        D.rem_arc(u, v); D.rem_arc(v, u);
                        if (uv) D.add_arc(u, v);
                        if (vu) D.add_arc(v, u);
                    }
                    if (best_outk == 0) {
                        cout << "FOUND 5-COL OUT-KERNEL REMAINDER COUNTEREXAMPLE at n=" << n << "!\n";
                        return 0;
                    }
                }
            }
            cout << "n=" << n << ": min outk_qks=" << best_outk << ", min bip_qks=" << best_bip
                 << ", min pair_ok=" << best_pair << "\n";
        }
    }
    return 0;
}
