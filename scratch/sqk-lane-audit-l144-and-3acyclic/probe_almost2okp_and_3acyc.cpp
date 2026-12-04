#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0) : n(n), out(n,0), in(n,0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool is_sf() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    uint32_t reach2_mask(uint32_t Q) const {
        uint32_t r = Q, m = Q;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; r |= out[u]; }
        uint32_t r2 = r;
        m = r & ~Q;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; r2 |= out[u]; }
        return r2;
    }
    bool is_indep(uint32_t Q) const {
        uint32_t m = Q;
        while (m) {
            int u = __builtin_ctz(m); m &= m - 1;
            if (out[u] & Q) return false;
        }
        return true;
    }
    bool is_qk(uint32_t Q) const {
        return is_indep(Q) && reach2_mask(Q) == ((1u << n) - 1);
    }
    // Out-kernel of induced subdigraph D[mask] assuming it is a DAG (or OKP)
    uint32_t dag_ok(uint32_t mask) const {
        // Standard topological peel from sources? No, out-kernel = peel from sources:
        // In a DAG, unique out-kernel: repeatedly pick a source s of remaining, add s to K, delete N^+[s]!
        uint32_t rem = mask, K = 0;
        while (rem) {
            int s = -1;
            uint32_t m = rem;
            while (m) {
                int u = __builtin_ctz(m); m &= m - 1;
                if ((in[u] & rem) == 0) { s = u; break; }
            }
            if (s == -1) return 0; // not a DAG
            K |= (1u << s);
            rem &= ~((1u << s) | out[s]);
        }
        return K;
    }
    // 2-OKP Disjoint Pair-Covering for source-free induced subdigraph H = A1 u A2 (A1, A2 DAGs):
    // Lane 104/106 algorithm:
    //   K1 = OK(A1), K2 = OK(A2 \ N^+[K1]), Q1 = (K1 \ N^+(K2)) u K2? Wait:
    //   Actually: K1 = OK(A1), R2 = A2 \ N^+[K1], K2 = OK(R2), Q1 = (K1 \ N^-(K2))?
    //   Let's use the exact OKP Shift Lemma:
    //   Given K1 = OK(A1), let U = A2 \ N^+[K1]. Let K2 = OK(U).
    //   Wait: Q1 = (K1 \ N^-(K2)) u K2? No, if k1 -> k2, k2 would be in N^+(K1), impossible since K2 <= U!
    //   If k2 -> k1, remove k1 from K1! So Q1 = (K1 \ N^+(K2)) u K2!
    //   Check: Q1 is independent, K1 <= N^+[Q1] (since removed k1 are in N^+(K2)), so A1 <= reach2(Q1);
    //   and U <= N^+[K2] <= N^+[Q1], and A2 \ U <= N^+(K1) <= reach2(Q1)!
    //   YES! Q1 = (K1 \ N^+(K2)) u K2 is ALWAYS a QK of H = A1 u A2!
    //   And Q2: let H' = H \ Q1. Wait: for 2-Disj-QK N^+-Cover, just let B1 = A1 \ Q1, B2 = A2 \ Q1!
    //   In Lane 106: K1' = OK(A1 \ N^+[Q1])? No, Q1 = (K1 \ N^+(K2)) u K2, and Q2 = OK-shift starting from A2 \ Q1!
    //   Wait: if we just want ANY QK of size <= |R|/2 for source-free 2-OKP R = A1 u A2:
    //   Check both Q_12 (from A1 then A2) and Q_21 (from A2 then A1)? No, those aren't always disjoint!
    //   Exact Lane 106 2-Disj-QK:
    //     Start with Q1 (any QK of H = A1 u A2).
    //     Let R1 = A1 \ Q1, R2 = A2 \ Q1.Wait: Q1 = (K1 \ N^+(K2)) u K2.
    //     Define P1 = A1 \ Q1, P2 = A2 \ Q1; then every v in Q1 has an in-neighbor in H \ Q1 (since H is sf and Q1 indep)!
    //     Wait: in Lane 106, Q2 is built on H \ Q1 by taking K2' = OK(A2 \ Q1), U1' = (A1 \ Q1) \ N^+[K2'], K1' = OK(U1'),
    //     Q2 = (K2' \ N^+(K1')) u K1'!
    //     Check: Q2 is a QK of H \ Q1, hence Q2 2-reaches H \ Q1, AND every q in Q1 has an in-neighbor in H \ Q1?
    //     Wait: if q's in-neighbor is at dist 2 from Q2, q is at dist 3!
    //     Actually in Lane 106: K2' = OK(A2 \ Q1) ONLY works if every q in Q1 has an in-neighbor in K2' u ...
    //     No, in Lane 106: Q1 is a QK of H, and Q2 is built from A1' = A1 \ N^-[Q1]? No!
    //     For small n <= 14, we can just find exact QKs by DFS or verify Lane 106 directly!
    pair<uint32_t, uint32_t> two_disj_qks_2acyc(uint32_t H, uint32_t A1, uint32_t A2) const {
        // Lane 104/106 exact 2-OKP Disjoint Pair-Covering:
        // 1. K1 = OK(A1), K2 = OK(A2 \ N^+[K1]), Q1 = (K1 \ N^+(K2)) u K2.
        //    Note: Q1 is a QK of H with K1 u K2 <= N^+[Q1]!
        // 2. For Q2: in H, every v in H \ N^+[Q1] is in (A1 \ N^+[Q1]) u (A2 \ N^+[Q1]),
        //    and every q in Q1 has an in-neighbor in H \ Q1!
        //    Wait: Lane 106 builds Q1 from (A1, A2) and Q2 from (A2 \ Q1, A1 \ Q1) ONLY after shifting?
        //    Let's just check Q1 = shift(A1, A2) and Q2 = shift(H \ Q1) in this probe, or exact!
        auto ok_shift = [&](uint32_t X, uint32_t Y) -> uint32_t {
            uint32_t kx = dag_ok(X);
            uint32_t npx = kx;
            for (uint32_t m = kx; m; m &= m - 1) npx |= out[__builtin_ctz(m)];
            uint32_t ky = dag_ok(Y & ~npx);
            uint32_t npy = 0;
            for (uint32_t m = ky; m; m &= m - 1) npy |= out[__builtin_ctz(m)];
            return (kx & ~npy) | ky;
        };
        uint32_t Q1 = ok_shift(A1, A2);
        // Find Q2 disjoint from Q1 that is a QK of H (via DFS on H \ Q1)
        uint32_t avail = H & ~Q1;
        vector<int> verts;
        for (uint32_t m = avail; m; m &= m - 1) verts.push_back(__builtin_ctz(m));
        uint32_t undir[32] = {0}, r2[32] = {0};
        for (int u : verts) {
            undir[u] = (out[u] | in[u]) & H;
            uint32_t r = (1u << u) | (out[u] & H);
            for (uint32_t o = out[u] & H; o; o &= o - 1) r |= (out[__builtin_ctz(o)] & H);
            r2[u] = r;
        }
        uint32_t Q2 = 0;
        function<bool(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forb, uint32_t cov) {
            if (cov == H) { Q2 = cur; return true; }
            uint32_t rem = cov;
            for (int i = idx; i < (int)verts.size(); i++)
                if (!((forb >> verts[i]) & 1)) rem |= r2[verts[i]];
            if (rem != H) return false;
            for (int i = idx; i < (int)verts.size(); i++) {
                int v = verts[i];
                if ((forb >> v) & 1) continue;
                if (dfs(i + 1, cur | (1u << v), forb | (1u << v) | undir[v], cov | r2[v])) return true;
            }
            return false;
        };
        dfs(0, 0, 0, 0);
        return {Q1, Q2};
    }
};

// Test our Almost-2-OKP (D = H u {x}, H 2-acyclic, arbitrary digons & sinks) Case 2!
// Specifically, when H = D - x HAS sources S != empty, and R = D - N^+[x] HAS sources S_R != empty:
// Test whether we can ALWAYS build a QK of D of size <= n/2 by:
//   Algorithm: In R, we want an independent set Q_R of size <= |R|/2 that 2-reaches R \ S_R,
//   AND if Q_R hits N^-(x), we ALSO need Q_R to 2-reach S_R!
//   Wait: test what happens if we just avoid N^-(x) when picking sources in R, OR pick a vertex of N^-(x) FIRST!
//   AHA!! READ THAT IDEA:
//   What if we test BOTH:
//   Option A: Delete N^+[x] -> R. Run Lemma 2.1 on R, prioritizing vertices NOT in N^-(x)?
//   Option B: If R has a source s in S_R cap N^-(x), putting s in Q_R hits N^-(x)!
//   Option C: What if we just check if D - x is 2-acyclic, does EVERY such D have a QK of size <= n/2
//   obtained from EITHER:
//     (i) {x} u Q_R where Q_R <= R \ N^-(x) 2-reaches R \ S_R, OR
//     (ii) a QK of D NOT containing x?
int main() {
    mt19937 rng(777);
    int tested_case2 = 0, tested_R_has_src = 0;
    int pass_avoid_Nminus = 0, fail_avoid_Nminus = 0;
    int pass_lemma21_naive = 0, fail_lemma21_naive = 0;
    int pass_sqk = 0, fail_sqk = 0;

    for (int trial = 0; trial < 20000; trial++) {
        int n = 6 + (rng() % 8); // n = 6..13
        // x = n - 1, H = 0..n-2 is 2-acyclic (A1 = even, A2 = odd)
        Digraph D(n);
        int x = n - 1;
        double p = 0.2 + 0.5 * (rng() % 100) / 100.0;
        bool allow_digons = (rng() & 1);
        for (int i = 0; i < x; i++) {
            for (int j = i + 1; j < x; j++) {
                if ((i % 2) == (j % 2)) {
                    if ((rng() % 1000) / 1000.0 < p) D.add_arc(i, j);
                } else {
                    if ((rng() % 1000) / 1000.0 < p) D.add_arc(i, j);
                    if (allow_digons && (rng() % 1000) / 1000.0 < p * 0.4) D.add_arc(j, i);
                    else if (!((D.out[i] >> j) & 1) && (rng() % 1000) / 1000.0 < p) D.add_arc(j, i);
                }
            }
        }
        // Make H have at least one source, and connect x -> all sources of H, plus random arcs to/from x
        uint32_t Hmask = (1u << x) - 1;
        int src_cnt = 0;
        for (int i = 0; i < x; i++) {
            if ((D.in[i] & Hmask) == 0) {
                D.add_arc(x, i);
                src_cnt++;
            } else {
                if ((rng() % 100) < 25) D.add_arc(x, i);
                if ((rng() % 100) < 35) D.add_arc(i, x);
            }
        }
        if (src_cnt == 0) continue;
        if (D.in[x] == 0) D.add_arc(rng() % x, x);
        if (!D.is_sf()) continue;
        tested_case2++;

        // Compute R = D - N^+[x]
        uint32_t Npx = (1u << x) | D.out[x];
        uint32_t R = ((1u << n) - 1) & ~Npx;
        uint32_t SR = 0;
        for (uint32_t m = R; m; m &= m - 1) {
            int u = __builtin_ctz(m);
            if ((D.in[u] & R) == 0) SR |= (1u << u);
        }
        if (SR == 0) continue;
        tested_R_has_src++;

        // Check if there exists Q_R <= R \ N^-(x) of size <= |R|/2 that 2-reaches R \ SR
        // (so {x} u Q_R is a valid QK of D of size <= n/2!)
        uint32_t R_no_in = R & ~D.in[x];
        int rsz = __builtin_popcount(R);
        int target_sz = rsz / 2;
        uint32_t must_cov = R & ~SR;
        bool found_avoid = false;
        // Also check naive Lemma 2.1: repeatedly pick source s of rem with N^+_rem(s) != 0
        {
            uint32_t rem = R, QR = 0;
            while (rem) {
                uint32_t srcs = 0;
                for (uint32_t m = rem; m; m &= m - 1) {
                    int u = __builtin_ctz(m);
                    if ((D.in[u] & rem) == 0) srcs |= (1u << u);
                }
                if (srcs == 0) {
                    // rem is source-free 2-acyclic! Find any QK of rem of size <= |rem|/2
                    uint32_t A1 = 0, A2 = 0;
                    for (uint32_t m = rem; m; m &= m - 1) {
                        int u = __builtin_ctz(m);
                        if (u % 2 == 0) A1 |= (1u << u); else A2 |= (1u << u);
                    }
                    auto [q1, q2] = D.two_disj_qks_2acyc(rem, A1, A2);
                    if (q2 != 0 && __builtin_popcount(q2) < __builtin_popcount(q1)) QR |= q2;
                    else QR |= q1;
                    break;
                }
                // Pick a source: prefer isolated (delete), else pick non-isolated (prefer not in N^-(x))
                int iso = -1, noniso = -1, noniso_safe = -1;
                for (uint32_t m = srcs; m; m &= m - 1) {
                    int u = __builtin_ctz(m);
                    if ((D.out[u] & rem) == 0) iso = u;
                    else {
                        noniso = u;
                        if (!((D.in[x] >> u) & 1)) noniso_safe = u;
                    }
                }
                if (iso != -1) {
                    rem &= ~(1u << iso);
                } else {
                    int s = (noniso_safe != -1 ? noniso_safe : noniso);
                    QR |= (1u << s);
                    rem &= ~((1u << s) | D.out[s]);
                }
            }
            bool ok = false;
            if ((QR & D.in[x]) == 0) {
                ok = D.is_qk(QR | (1u << x)) && (__builtin_popcount(QR | (1u << x)) <= n / 2);
            } else {
                ok = D.is_qk(QR) && (__builtin_popcount(QR) <= n / 2);
            }
            if (ok) pass_lemma21_naive++;
            else fail_lemma21_naive++;
        }
        // Exhaustive check for {x} u Q_R with Q_R <= R \ N^-(x)
        {
            vector<int> vs;
            for (uint32_t m = R_no_in; m; m &= m - 1) vs.push_back(__builtin_ctz(m));
            uint32_t undir[32] = {0}, r2[32] = {0};
            for (int u : vs) {
                undir[u] = (D.out[u] | D.in[u]) & R_no_in;
                uint32_t r = (1u << u) | (D.out[u] & R);
                for (uint32_t o = D.out[u] & R; o; o &= o - 1) r |= (D.out[__builtin_ctz(o)] & R);
                r2[u] = r;
            }
            function<bool(int, int, uint32_t, uint32_t)> dfs = [&](int idx, int sz, uint32_t forb, uint32_t cov) {
                if ((cov & must_cov) == must_cov) return true;
                if (sz == target_sz) return false;
                for (int i = idx; i < (int)vs.size(); i++) {
                    int v = vs[i];
                    if ((forb >> v) & 1) continue;
                    if (dfs(i + 1, sz + 1, forb | (1u << v) | undir[v], cov | r2[v])) return true;
                }
                return false;
            };
            if (dfs(0, 0, 0, 0)) pass_avoid_Nminus++;
            else fail_avoid_Nminus++;
        }
    }
    cout << "Almost-2-OKP Case 2 tested=" << tested_case2 << ", R_has_src=" << tested_R_has_src << "\n";
    cout << "  Lemma2.1_naive: pass=" << pass_lemma21_naive << ", fail=" << fail_lemma21_naive << "\n";
    cout << "  Exists {x}uQ_R (Q_R<=R\\N^-(x), |Q_R|<=|R|/2): pass=" << pass_avoid_Nminus << ", fail=" << fail_avoid_Nminus << "\n";
    return 0;
}
