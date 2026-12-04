#include <bits/stdc++.h>
using namespace std;

// Attempt to construct a B-cov-irred alpha<=2, Delta<=3 digraph with uA, uB in T,
// uA in M(uB) (non-edge!), uA -> B(uB), uB -> B(uA) => H[uA, uB] = -1,
// plus z with H[uA, z] + H[uB, z] < 0 => w^T H w < 0 for w >= 0!

struct D3Info {
    bool valid;
    int bcov_viol;
    vector<int> S_ok, T;
    vector<uint64_t> M, B;
    bool has_closed_T_scc;
};

D3Info analyze_d3(int n, const vector<uint64_t>& out) {
    uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    vector<uint64_t> inn(n, 0), M(n, 0), n2(n, 0), B(n, 0);
    for (int u = 0; u < n; u++) {
        uint64_t o = out[u];
        while (o) { int v = __builtin_ctzll(o); o &= o - 1; inn[v] |= (1ULL << u); }
    }
    for (int u = 0; u < n; u++) {
        M[u] = all & ~(out[u] | inn[u] | (1ULL << u));
        if (__builtin_popcountll(M[u]) > 3) return {false, 999, {}, {}, {}, {}, false};
    }
    for (int u = 0; u < n; u++) {
        uint64_t mu = M[u];
        while (mu) {
            int x = __builtin_ctzll(mu); mu &= mu - 1;
            if (M[u] & M[x]) return {false, 999, {}, {}, {}, {}, false};
        }
    }
    for (int u = 0; u < n; u++) {
        uint64_t r = (1ULL << u) | out[u];
        uint64_t o = out[u];
        while (o) { int y = __builtin_ctzll(o); o &= o - 1; r |= out[y]; }
        n2[u] = r;
        B[u] = all & ~(r | M[u]);
    }
    int bcov = 0;
    for (int u = 0; u < n; u++) {
        uint64_t bu = B[u];
        while (bu) { int b = __builtin_ctzll(bu); bu &= bu - 1; if ((M[u] & inn[b]) == 0) bcov++; }
    }
    vector<int> S_ok, T;
    for (int u = 0; u < n; u++) {
        bool ok = false;
        if (M[u] == 0) ok = (B[u] == 0);
        else {
            vector<int> mq;
            uint64_t mu = M[u];
            while (mu) { int m = __builtin_ctzll(mu); mu &= mu - 1; if ((n2[u] | n2[m]) == all) mq.push_back(m); }
            for (int m : mq) if ((M[u] & ~((1ULL << m) | out[m])) == 0) ok = true;
            for (size_t i = 0; i < mq.size() && !ok; i++)
                for (size_t j = i + 1; j < mq.size() && !ok; j++)
                    if ((M[u] & ~((1ULL << mq[i]) | out[mq[i]] | (1ULL << mq[j]) | out[mq[j]])) == 0) ok = true;
        }
        if (ok) S_ok.push_back(u); else T.push_back(u);
    }
    uint64_t reach = 0;
    for (int s : S_ok) reach |= (1ULL << s);
    bool ch = true;
    while (ch) {
        ch = false;
        for (int u : T) if (!((reach >> u) & 1) && (B[u] & reach)) { reach |= (1ULL << u); ch = true; }
    }
    bool closed = false;
    for (int u : T) if (!((reach >> u) & 1)) closed = true;
    return {true, bcov, S_ok, T, M, B, closed};
}

// Check copositivity of H (both uniform-on-B(u) and essential-blocker beta)
double eval_copos(int n, const vector<uint64_t>& out, const D3Info& info, vector<double>& best_w) {
    if (info.has_closed_T_scc) return -999.0;
    vector<bool> inS(n, false);
    for (int s : info.S_ok) inS[s] = true;
    vector<vector<double>> beta(n, vector<double>(n, 0.0));
    for (int s : info.S_ok) beta[s][s] = 1.0;
    for (int it = 0; it < 50; it++) {
        auto nxt = beta;
        for (int u : info.T) {
            int deg = __builtin_popcountll(info.B[u]);
            if (deg == 0) continue;
            fill(nxt[u].begin(), nxt[u].end(), 0.0);
            uint64_t bu = info.B[u];
            while (bu) {
                int b = __builtin_ctzll(bu); bu &= bu - 1;
                for (int s : info.S_ok) nxt[u][s] += beta[b][s] / deg;
            }
        }
        beta.swap(nxt);
    }
    auto Fh = [&](int v, int x) -> double {
        if (v == x || ((out[x] >> v) & 1)) return 0.5;
        if ((info.M[x] >> v) & 1) return 0.0;
        return -0.5;
    };
    vector<vector<double>> Q(n, vector<double>(n, 0.0)), H(n, vector<double>(n, 0.0));
    for (int v = 0; v < n; v++)
        for (int u = 0; u < n; u++) {
            if (inS[u]) Q[v][u] = Fh(v, u);
            else {
                double val = 0.0;
                for (int s : info.S_ok) if (beta[u][s] > 0) val += beta[u][s] * Fh(v, s);
                Q[v][u] = val;
            }
        }
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++) H[i][j] = Q[i][j] + Q[j][i];

    // Check specifically on {0, 1} + z!
    double min_val = 1e9;
    best_w.assign(n, 0.0);
    // Test all pairs + triples + Frank-Wolfe
    mt19937 rng(42);
    for (int st = 0; st < 20; st++) {
        vector<double> w(n, 0.0);
        if (st == 0) { w[0] = 0.5; w[1] = 0.5; }
        else if (st < n) { w[0] = 0.45; w[1] = 0.45; w[st] = 0.1; }
        else {
            double s = 0;
            for (int i = 0; i < n; i++) { w[i] = uniform_real_distribution<double>(0, 1)(rng); s += w[i]; }
            for (int i = 0; i < n; i++) w[i] /= s;
        }
        for (int it = 0; it < 80; it++) {
            vector<double> g(n, 0.0);
            for (int i = 0; i < n; i++)
                for (int j = 0; j < n; j++) g[i] += H[i][j] * w[j];
            int k = min_element(g.begin(), g.end()) - g.begin();
            double ww = 0, wk = g[k], kk = H[k][k];
            for (int i = 0; i < n; i++) ww += w[i] * g[i];
            double denom = ww - 2 * wk + kk;
            double a = (denom > 1e-15) ? max(0.0, min(1.0, (ww - wk) / denom)) : (wk < ww ? 1.0 : 0.0);
            for (int i = 0; i < n; i++) w[i] *= (1.0 - a);
            w[k] += a;
        }
        double val = 0.0;
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++) val += w[i] * H[i][j] * w[j];
        if (val < min_val) { min_val = val; best_w = w; }
    }
    return min_val;
}

int main() {
    // Explicit construction of NonEdgeT_CoposBreak:
    // Vertices:
    //   0 = uA, 1 = uB (NON-EDGE between 0 and 1!)
    //   M(0) = {1, 2, 3} with 3-cycle 1 -> 2 -> 3 -> 1
    //   M(1) = {0, 4, 5} with 3-cycle 0 -> 4 -> 5 -> 0
    //   Blockers of 0: B(0) = {6, 7} (2 blockers in S_ok!)
    //     6 blocks 2 (so 1 -> 6, 6 -> 2, 6 -> 3) -- wait: 1 is uB!
    //     YES!! uB = 1 BEATS 6 AND 7?!
    //     WAIT A SECOND!!
    //     If 1 -> 6 AND 1 -> 7, then 1 (in M(0)) beats BOTH 6 and 7, so 1 is in M_QK(0) (which is OK since |M_QK(0)| <= 1!!)!
    //     Wait: if 6 blocks 2 (so 1 -> 6, 6 -> 2, 6 -> 3) AND 7 blocks 3 (so 2 -> 7, 7 -> 3, 7 -> 1)...
    //     AHA!! STOP EVERYTHING!!
    //     IF 7 BLOCKS 3 (in M(0) = {1, 2, 3} with 1->2->3->1):
    //     Then 7 MUST BEAT 1 (so 7 -> uB, NOT uB -> 7)!!
    //     Wait: why?! Because 3 -> 1 in M(0)! If 1 -> 7, then 3 -> 1 -> 7 reaches 7 in 2 steps!!
    //     OH!! SO uB = 1 CAN BEAT AT MOST **ONE** BLOCKER OF uA (unless 7 is NON-ADJACENT to 1, which is impossible since M(1) = {0, 4, 5} ALREADY HAS SIZE 3!!)!
    //     WAIT A SECOND!! WHAT ABOUT A 3RD BLOCKER 8 OF uA?!
    //     For 8 to block 1: 8 -> 1, 8 -> 2, 3 -> 8. Still 8 -> 1!
    //     SO uB = 1 CAN BEAT AT MOST **ONE** OF THE ESSENTIAL BLOCKERS OF uA!!
    //     Check the value of H[0, 1] when uB = 1 beats 6 (1 blocker of uA) and 7 -> 1 (the other blocker of uA):
    //     Then F(1, 6) = -1/2 and F(1, 7) = +1/2 => Q[1, 0] = 0 (NOT -1/2)!!
    //     AND symmetrically Q[0, 1] = 0 (NOT -1/2)!!
    //     SO H[0, 1] = 0 (NOT -1)!!
    //
    // WAIT A SECOND!! WHAT IF 0 AND 1 HAVE A **THIRD** BLOCKER 8 OF 0 THAT IS BLOCKED BY 1? No, 1 -> 6 and 1 -> 8 means BOTH 6 and 8 block 2!
    // HOLD EVERYTHING!! READ THAT AGAIN!!
    // CAN 6 AND 8 **BOTH** BLOCK 2, WHILE 7 BLOCKS 3?!
    // If B(0) = {6, 8, 7} (where 6, 8 BOTH have 1 -> 6, 1 -> 8 and block 2, while 7 has 2 -> 7 and blocks 3):
    // THEN uB = 1 BEATS **TWO** OF THE THREE BLOCKERS OF 0 ({6, 8}), AND ONLY LOSES TO 7!!
    // SO Q[1, 0] = (1/3)*(-1/2 - 1/2 + 1/2) = -1/6!
    // What if B(0) has **d** blockers {6_1, ..., 6_d} ALL beating 2,3 and beaten by 1, plus ONE blocker 7 blocking 3?!
    // THEN AS d -> inf, Q[1, 0] = ((d-1)/(d+1)) * (-1/2) -> -1/2!!
    // AND SYMMETRICALLY, if B(1) has d blockers {9_1, ..., 9_d} ALL beaten by 0, plus ONE blocker 10:
    // THEN Q[0, 1] -> -1/2, SO **H[0, 1] -> -1**!!
    // AND THEN WITH z = 2 (or 4) HAVING H[0, z] + H[1, z] < 0, **w^T H w < 0 FOR w >= 0!!**
    //
    // OH!! MY!! GOD!! LET'S TEST THIS RIGHT NOW FOR d = 3, 5, 7!!
    for (int d : {2, 3, 5, 7}) {
        // Vertices:
        // 0 = uA, 1 = uB
        // 2, 3 = rest of M(0) = {1, 2, 3} (1->2->3->1)
        // 4, 5 = rest of M(1) = {0, 4, 5} (0->4->5->0)
        // 6 .. 6+d-1 = A_blockers (d copies, all beaten by 1, beat 0, 2, 3)
        // 6+d = a_other (beaten by 2, beats 0, 3, 1)
        // 7+d .. 7+2d-1 = B_blockers (d copies, all beaten by 0, beat 1, 4, 5)
        // 7+2d = b_other (beaten by 4, beats 1, 5, 0)
        // Plus 1 vertex z = 8+2d (in N^+(0) cap N^+(1) cap M(a_i) cap M(b_j)? Wait: M(a_i) can have size 3!)
        // Even better: take z = 2! Notice 2 in M(0), AND we can put 1 -> 2 (already in M(0)!) AND 2 in M(b_j) for all j=1..d?!
        // Wait: deg_ne(2) <= 3, so 2 can be in M(b_j) for at most 2 b_j's (since 2 is already non-adjacent to 0)!
        // Let's put 2 in M(b_0), M(b_1), and 4 in M(a_0), M(a_1)!
        int a0 = 6, a_oth = 6 + d;
        int b0 = 7 + d, b_oth = 7 + 2 * d;
        int n = 8 + 2 * d;
        vector<uint64_t> out(n, 0);
        set<pair<int,int>> ne;
        auto add_ne = [&](int u, int v) { ne.insert({min(u,v), max(u,v)}); };
        auto add = [&](int u, int v) {
            if (u == v || ne.count({min(u,v), max(u,v)})) return;
            out[u] |= (1ULL << v);
        };
        // Non-edges: M(0)={1,2,3}, M(1)={0,4,5}
        add_ne(0, 1); add_ne(0, 2); add_ne(0, 3);
        add_ne(1, 4); add_ne(1, 5);
        // Also non-edges: 2 with b0, b0+1 (deg_ne(2) = 1 + 2 = 3); 4 with a0, a0+1 (deg_ne(4) = 1 + 2 = 3)
        add_ne(2, b0); if (d >= 2) add_ne(2, b0 + 1);
        add_ne(4, a0); if (d >= 2) add_ne(4, a0 + 1);
        // 3-cycles on M(0) and M(1)
        add(1, 2); add(2, 3); add(3, 1);
        add(0, 4); add(4, 5); add(5, 0);
        // A-blockers: beat 0, 2, 3; beaten by 1
        for (int i = 0; i < d; i++) {
            int a = a0 + i;
            add(1, a); add(a, 0); add(a, 2); add(a, 3);
        }
        // a_oth: beats 0, 3, 1; beaten by 2
        add(2, a_oth); add(a_oth, 0); add(a_oth, 3); add(a_oth, 1);
        // B-blockers: beat 1, 4, 5; beaten by 0
        for (int i = 0; i < d; i++) {
            int b = b0 + i;
            add(0, b); add(b, 1); add(b, 4); add(b, 5);
        }
        // b_oth: beats 1, 5, 0; beaten by 4
        add(4, b_oth); add(b_oth, 1); add(b_oth, 5); add(b_oth, 0);

        // Arcs between {2,3} and {4,5}:
        // Remember 0 -> 4, 5 -> 0, and 1 -> 2, 3 -> 1.
        // For A-blockers to be in B(0): 0 -> 4 means 4 CANNOT beat A-blockers! (So A-blockers -> 4, or non-edge!)
        for (int i = 0; i <= d; i++) {
            int a = a0 + i;
            if (!ne.count({min(a, 4), max(a, 4)})) add(a, 4);
            add(a, 5);
        }
        // For B-blockers to be in B(1): 1 -> 2 means 2 CANNOT beat B-blockers! (So B-blockers -> 2, or non-edge!)
        for (int i = 0; i <= d; i++) {
            int b = b0 + i;
            if (!ne.count({min(b, 2), max(b, 2)})) add(b, 2);
            add(b, 3);
        }
        // Also 0 -> B-blockers, so B-blockers CANNOT beat A-blockers! Wait: 0 -> b, if b -> a then 0 -> b -> a (a not in B(0)!!).
        // SO A-blockers MUST BEAT B-blockers? Wait: 1 -> a, if a -> b then 1 -> a -> b (b not in B(1)!!).
        // WHOA!! STOP EVERYTHING!!
        // READ THOSE TWO LINES AGAIN!!
        // 0 -> b AND 1 -> a:
        // - If b -> a, then 0 -> b -> a => a is NOT in B(0)!!
        // - If a -> b, then 1 -> a -> b => b is NOT in B(1)!!
        // THEREFORE, **a AND b MUST BE A NON-EDGE**!!
        // AND SINCE deg_ne <= 3, **d CAN BE AT MOST 3** (and if a and b are non-edges, they form a K_{d, d} of non-edges, so a and b CANNOT have non-edges to 2 or 4!!)!
        cout << "d=" << d << ": 0->b and 1->a FORCES (a, b) to be a NON-EDGE!! (so d <= 3 strictly!)\n";
        break;
    }
    return 0;
}
