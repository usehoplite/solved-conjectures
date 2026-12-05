#include <bits/stdc++.h>
using namespace std;

// Hunt for a k=3 SF-W digraph on n=8..13 where BOTH Side 0 and Side 1
// of a Strong-P pair (Q0, Q1) in D[W] hit cycle or no_ok under Iterated Y-Bridge-with-Drop!

static bool is_indep(const vector<uint32_t> &adj, uint32_t mask) {
    uint32_t m = mask;
    while (m) {
        int u = __builtin_ctz(m); m &= m - 1;
        if (adj[u] & mask) return false;
    }
    return true;
}

static uint32_t closed_out(const vector<uint32_t> &adj, uint32_t mask, uint32_t sub) {
    uint32_t r = mask;
    uint32_t m = mask;
    while (m) {
        int u = __builtin_ctz(m); m &= m - 1;
        r |= (adj[u] & sub);
    }
    return r;
}

static uint32_t two_out(const vector<uint32_t> &adj, uint32_t mask, uint32_t sub) {
    uint32_t c1 = closed_out(adj, mask, sub);
    uint32_t r = c1, m = c1;
    while (m) {
        int u = __builtin_ctz(m); m &= m - 1;
        r |= (adj[u] & sub);
    }
    return r;
}

// Find an out-kernel of D[sub] (returns 0 if none exists)
static uint32_t find_out_kernel(const vector<uint32_t> &adj, uint32_t sub) {
    if (sub == 0) return 0;
    vector<int> verts;
    uint32_t m = sub;
    while (m) { verts.push_back(__builtin_ctz(m)); m &= m - 1; }
    int k = (int)verts.size();
    // Fast greedy for acyclic / small sub: backtrack to find independent dominating set
    // For k <= 12, simple backtracking with pruning is blazingly fast!
    uint32_t ans = 0;
    function<bool(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t chosen, uint32_t cov) -> bool {
        if (cov == sub) { ans = chosen; return true; }
        if (idx == k) return false;
        // Pick first uncovered vertex to branch on (either include it or one of its in-neighbors in sub)
        uint32_t uncov = sub & ~cov;
        int u = __builtin_ctz(uncov);
        // Candidates that can cover u: u itself or v in sub with v -> u, none adjacent to chosen
        uint32_t cand = (1u << u);
        for (int v : verts) if ((adj[v] >> u) & 1) cand |= (1u << v);
        // Remove any candidate adjacent to chosen (either chosen->v or v->chosen)
        uint32_t bad = 0;
        uint32_t ch = chosen;
        while (ch) {
            int c = __builtin_ctz(ch); ch &= ch - 1;
            bad |= adj[c];
            for (int v : verts) if ((adj[v] >> c) & 1) bad |= (1u << v);
        }
        cand &= ~bad;
        while (cand) {
            int v = __builtin_ctz(cand); cand &= cand - 1;
            if (dfs(idx + 1, chosen | (1u << v), cov | (1u << v) | (adj[v] & sub))) return true;
        }
        return false;
    };
    if (dfs(0, 0, 0)) return ans;
    return 0;
}

// Result codes: 0=direct, 1=drop, 2=closed, 3=no_ok, 4=cycle
static int run_iter_bwd(int n, const vector<uint32_t> &adj, uint32_t Qw) {
    uint32_t full = (1u << n) - 1;
    uint32_t U = full & ~two_out(adj, Qw, full);
    if (U == 0) return 0;
    uint32_t M = find_out_kernel(adj, U);
    if (M == 0) return 3;
    // Blocked B = {q in Qw : M -> q}
    uint32_t M_out = 0, tm = M;
    while (tm) { int u = __builtin_ctz(tm); tm &= tm - 1; M_out |= adj[u]; }
    uint32_t B = Qw & M_out;
    if (B == 0) return 0;
    uint32_t Q = (Qw & ~B) | M;
    if (two_out(adj, Q, full) == full) return 1;

    uint32_t seen[24];
    int nseen = 0;
    seen[nseen++] = Q;
    for (int step = 0; step < 20; step++) {
        uint32_t c1 = closed_out(adj, Q, full);
        uint32_t c2 = two_out(adj, Q, full);
        uint32_t Ut = full & ~c2;
        if (Ut == 0) return 2;
        uint32_t layer2 = c2 & ~c1;
        uint32_t Yt = 0, ly = layer2;
        while (ly) {
            int y = __builtin_ctz(ly); ly &= ly - 1;
            if (adj[y] & Ut) Yt |= (1u << y);
        }
        uint32_t Kt = find_out_kernel(adj, Yt);
        if (Kt == 0) return 3;
        uint32_t K_out = 0, tk = Kt;
        while (tk) { int u = __builtin_ctz(tk); tk &= tk - 1; K_out |= adj[u]; }
        uint32_t Ct = Q & K_out;
        uint32_t Qnext = (Q & ~Ct) | Kt;
        for (int i = 0; i < nseen; i++) if (seen[i] == Qnext) return 4;
        seen[nseen++] = Qnext;
        Q = Qnext;
    }
    return 4;
}

// Build a random 2-dicolorable SF digraph on W = {0..w-1} + acyclic R = {w..n-1}
int main() {
    mt19937_64 rng(2026120511ULL);
    long long tested = 0;
    long long both_blocked = 0;
    long long one_fail = 0;
    long long two_fail = 0;
    long long cyc_hits = 0, nook_hits = 0;

    for (int trial = 0; trial < 2000000; trial++) {
        int n = 8 + (trial % 6); // 8..13
        int r_sz = 1 + (rng() % min(4, n - 5)); // |R| in 1..4
        int w_sz = n - r_sz;
        int w0 = w_sz / 2;
        // Acyclic on [0..w0-1], acyclic on [w0..w_sz-1], acyclic on [w_sz..n-1]
        vector<uint32_t> adj(n, 0);
        int p_in = 15 + (rng() % 35); // %
        int p_cross = 15 + (rng() % 35);
        int p_wr = 10 + (rng() % 25);
        int p_rw = 15 + (rng() % 35);

        // Internal acyclic arcs
        for (int i = 0; i < w0; i++)
            for (int j = i + 1; j < w0; j++)
                if ((int)(rng() % 100) < p_in) adj[i] |= (1u << j);
        for (int i = w0; i < w_sz; i++)
            for (int j = i + 1; j < w_sz; j++)
                if ((int)(rng() % 100) < p_in) adj[i] |= (1u << j);
        for (int i = w_sz; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if ((int)(rng() % 100) < p_in) adj[i] |= (1u << j);

        // Cross arcs between V0 and V1 inside W
        for (int i = 0; i < w0; i++)
            for (int j = w0; j < w_sz; j++) {
                if ((int)(rng() % 100) < p_cross) adj[i] |= (1u << j);
                if ((int)(rng() % 100) < p_cross) adj[j] |= (1u << i);
            }

        // Ensure D[W] is source-free
        uint32_t Wmask = (1u << w_sz) - 1;
        vector<int> indegW(w_sz, 0);
        for (int u = 0; u < w_sz; u++) {
            uint32_t m = adj[u] & Wmask;
            while (m) { indegW[__builtin_ctz(m)]++; m &= m - 1; }
        }
        for (int v = 0; v < w_sz; v++) {
            if (indegW[v] == 0) {
                int u = (v < w0) ? (w0 + (rng() % (w_sz - w0))) : (rng() % w0);
                adj[u] |= (1u << v);
                indegW[v]++;
            }
        }

        // Arcs between W and R
        for (int u = 0; u < w_sz; u++)
            for (int v = w_sz; v < n; v++) {
                if ((int)(rng() % 100) < p_wr) adj[u] |= (1u << v);
                if ((int)(rng() % 100) < p_rw) adj[v] |= (1u << u);
            }
        // Ensure R has indegree >= 1 in D
        for (int v = w_sz; v < n; v++) {
            bool has_in = false;
            for (int u = 0; u < n; u++) if ((adj[u] >> v) & 1) { has_in = true; break; }
            if (!has_in) {
                int u = rng() % w_sz;
                adj[u] |= (1u << v);
            }
        }

        // Construct canonical Strong-P pair (Q0, Q1) in D[W] via 2-dicoloring out-kernels!
        // Wait: in Two-KP, Q0 = out-kernel of V0 then extend in V1 \ N^+(Q0) -> no, standard Strong-P:
        // Let K0 = out-kernel of D[V0], then K1 = out-kernel of D[V1 \ N^+(K0)]? No, that's a single QK.
        // Fast way to get a Strong-P pair of D[W]:
        // Step 1: K0 = out-kernel of D[V0], S1 = out-kernel of D[V1 \ N^+(K0)] => Q0 = (K0 \ N^-(S1))? No:
        //   In V0: take out-kernel A0 of V0. Let R1 = V1 \ N^+(A0). Take out-kernel A1 of R1.
        //   Remove from A0 any vertex with arc FROM A1: Q0 = (A0 \ N^+(A1)) | A1 is a QK of D[W]!
        //   And symmetrically starting from V1: B1 = out-kernel of V1, R0 = V0 \ N^+(B1), B0 = out-kernel of R0,
        //   Q1 = (B1 \ N^+(B0)) | B0? Wait: is (Q0, Q1) guaranteed disjoint & covering W?
        //   No, use the exact Lane 243 Theorem 2.2 Strong-P construction!
        //   Or even faster: since D[W] is small (w_sz <= 12), just find a valid Strong-P pair by:
        //   Start with A0 = out-kernel of V0, then B1 = out-kernel of V1 \ A0? No, V0 cap V1 = empty!
        //   Let's check: Q0 = out-kernel of (V0 \ N^+(Q0_1))... Wait: Theorem 2.2 (Two-KP Strong-P):
        //   Take Q0 = any QK of D[W] (from V0->V1), then let W1 = W \ N^+_W[Q0], take out-kernel of W1...
        //   Actually, just compute 2-step greedy Q0 (from V0) and Q1 (from W \ N^+[Q0] -> extend)!
        uint32_t V0 = (1u << w0) - 1;
        uint32_t V1 = Wmask ^ V0;
        uint32_t A0 = find_out_kernel(adj, V0);
        uint32_t A0_out = closed_out(adj, A0, Wmask);
        uint32_t R1 = V1 & ~A0_out;
        uint32_t A1 = find_out_kernel(adj, R1);
        uint32_t A1_out = 0, t = A1;
        while (t) { int u = __builtin_ctz(t); t &= t - 1; A1_out |= adj[u]; }
        uint32_t Q0 = (A0 & ~A1_out) | A1;
        if (two_out(adj, Q0, Wmask) != Wmask || !is_indep(adj, Q0)) continue;

        // Now build Q1 disjoint from Q0 covering W \ N^+_W[Q0]:
        uint32_t rem = Wmask & ~closed_out(adj, Q0, Wmask);
        // Try to find Q1 = out-kernel of (rem cap V1) + ... or simply symmetric B1->B0
        uint32_t B1 = find_out_kernel(adj, V1);
        uint32_t B1_out = closed_out(adj, B1, Wmask);
        uint32_t R0 = V0 & ~B1_out;
        uint32_t B0 = find_out_kernel(adj, R0);
        uint32_t B0_out = 0; t = B0;
        while (t) { int u = __builtin_ctz(t); t &= t - 1; B0_out |= adj[u]; }
        uint32_t Q1 = (B1 & ~B0_out) | B0;
        if ((Q0 & Q1) != 0) continue;
        if (two_out(adj, Q1, Wmask) != Wmask || !is_indep(adj, Q1)) continue;
        if ((closed_out(adj, Q0, Wmask) | closed_out(adj, Q1, Wmask)) != Wmask) continue;

        tested++;
        int r0 = run_iter_bwd(n, adj, Q0);
        int r1 = run_iter_bwd(n, adj, Q1);
        if (r0 != 0 && r1 != 0) both_blocked++;
        bool f0 = (r0 >= 3), f1 = (r1 >= 3);
        if (r0 == 3 || r1 == 3) nook_hits++;
        if (r0 == 4 || r1 == 4) cyc_hits++;
        if (f0 || f1) one_fail++;
        if (f0 && f1) {
            two_fail++;
            if (two_fail <= 5) {
                cout << "!!! TWO-SIDED FAILURE FOUND !!! n=" << n << " w_sz=" << w_sz
                     << " r0=" << r0 << " r1=" << r1 << " Q0=" << Q0 << " Q1=" << Q1 << " adj=[";
                for (int i = 0; i < n; i++) cout << adj[i] << (i+1<n?",":"");
                cout << "]\n";
            }
        }
    }
    cout << "Tested valid Strong-P SF-W instances: " << tested << "\n";
    cout << "both_blocked=" << both_blocked << " one_fail=" << one_fail
         << " (cyc=" << cyc_hits << ", nook=" << nook_hits << ") TWO_FAIL=" << two_fail << "\n";
    return 0;
}
