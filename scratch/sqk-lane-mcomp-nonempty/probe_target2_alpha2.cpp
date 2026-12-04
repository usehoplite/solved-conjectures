#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[32], in[32], all_mask;
    void init(int N) {
        n = N;
        all_mask = (N == 32) ? ~0u : ((1u << N) - 1u);
        for (int i = 0; i < N; ++i) out[i] = in[i] = 0;
    }
    inline void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
};

inline uint32_t npp_set(const Digraph &D, uint32_t S) {
    uint32_t r = S, o1 = 0, x = S;
    while (x) { int v = __builtin_ctz(x); x &= x - 1; o1 |= D.out[v]; }
    r |= o1;
    while (o1) { int v = __builtin_ctz(o1); o1 &= o1 - 1; r |= D.out[v]; }
    return r;
}

inline uint32_t np_set(const Digraph &D, uint32_t S) {
    uint32_t r = S, x = S;
    while (x) { int v = __builtin_ctz(x); x &= x - 1; r |= D.out[v]; }
    return r;
}

inline bool is_qk_induced(const Digraph &D, uint32_t sub, uint32_t S) {
    uint32_t cov = S, x = S;
    while (x) {
        int v = __builtin_ctz(x); x &= x - 1;
        uint32_t o1 = D.out[v] & sub;
        cov |= o1;
        uint32_t y = o1;
        while (y) { int w = __builtin_ctz(y); y &= y - 1; cov |= (D.out[w] & sub); }
    }
    return (cov & sub) == sub;
}

// Weighted king of semicomplete induced subdigraph D[sub]
int weighted_king(const Digraph &D, uint32_t sub, const double *w) {
    int best_v = -1;
    double best_w = -1.0;
    int best_deg = -1;
    uint32_t t = sub;
    while (t) {
        int v = __builtin_ctz(t); t &= t - 1;
        uint32_t np = ((1u << v) | D.out[v]) & sub;
        double val = 0.0;
        uint32_t c = np;
        while (c) { int x = __builtin_ctz(c); c &= c - 1; val += w[x]; }
        int deg = __builtin_popcount(np);
        if (val > best_w + 1e-12 || (fabs(val - best_w) <= 1e-12 && deg > best_deg)) {
            best_w = val; best_deg = deg; best_v = v;
        }
    }
    return best_v;
}

double weight_of(uint32_t mask, const double *w) {
    double s = 0.0;
    while (mask) { int v = __builtin_ctz(mask); mask &= mask - 1; s += w[v]; }
    return s;
}

int main() {
    mt19937_64 rng(202612042ULL);
    auto rand_real = [&]() { return uniform_real_distribution<double>(0.0, 1.0)(rng); };

    // Test candidate mechanisms on 100,000 weighted alpha(D)<=2 digraphs (n=6..14, ori+dig)
    // Specifically track:
    // 1. Subcase 2B instances (argmax_{IS S} w(N+[S]) is NOT a QK, and |A0| >= 3 with no 1-dominator!)
    // 2. Does deleting min-weight vertex v* and taking ANY/best QK of D-v* ALWAYS lift?
    // 3. Does deleting a vertex z in Z (king of Z) and lifting a QK of D-z ALWAYS work?
    // 4. Does Canonical S_u = {u, wking(M(u))} ALWAYS have a valid QK with w(N+[S_u]) >= 1/2?
    // 5. Does Canonical S_u with u = argmax_{u in V} w(N+[u])? Or u maximizing w(N+[S_u]) over valid S_u?
    // 6. Does "pick Q in Q(D) maximizing w(N+[Q])" ALWAYS have a 2-step construction from S_max?
    // 7. NEW IDEA: What if we maximize w(N+[Q]) over ALL MAXIMAL IS (size 1 or 2)? Wait: max w(N+[S]) IS a maximal IS if w>0!
    // 8. NEW IDEA: Inductive deletion of v* = argmin_{v in V} w(v) OR v* = argmin_{v in V} w(N^-[v])!
    //    Wait: if Q' is a QK of D - v* with w(N+_{D-v*}[Q']) >= (1 - w(v*))/2:
    //    - If Q' 2-dominates v* in D -> Q' is a QK of D! What is w(N+_D[Q'])? Could be slightly < 1/2 if v* not in N+[Q']!
    //    - Wait: if v* has w(v*) = 0, then (1 - w(v*))/2 = 1/2, so Q' ALREADY has weight >= 1/2!!
    //    - What if w > 0 everywhere? If we pick v* with w(v*) > 0, (1-w(v*))/2 < 1/2!
    //    - Instead: what about DELETING N^-[u] or N^+[u] (Chvatal-Lovasz style)?
    //      For ANY vertex u: let Q_M be the weighted king of D[M(u)] (semicomplete!), OR let Q' be a weighted QK of D[V \ N^+[u]]!
    //      WAIT A SECOND!! TEST D[V \ N^+[u]] INDUCTION RIGHT NOW!!
    //      For ANY u in V: let R(u) = V \ N^+[u].
    //      By induction, D[R(u)] has a QK Q' with w(N+_{R(u)}[Q']) >= 1/2 * w(R(u))!
    //      - Case 1: Q' cap N^-(u) == empty -> Q = Q' U {u} is a QK of D!
    //        AND N+_D[Q] = N+_D[u] U N+_{R(u)}[Q'] (DISJOINT!!), so:
    //        w(N+_D[Q]) = w(N+_D[u]) + w(N+_{R(u)}[Q']) >= w(N+_D[u]) + 1/2*(1 - w(N+_D[u])) = 1/2 + 1/2*w(N+_D[u]) >= 1/2!!
    //      - Case 2: Q' cap N^-(u) != empty -> Q = Q' is a QK of D!
    //        What is w(N+_D[Q'])?! It is w(N+_{R(u)}[Q']) + w(N+_D[Q'] cap N+_D[u])!
    //        Wait: Q' hits u (since Q' cap N^-(u) != empty!), so u in N+_D[Q']!
    //        That gives w(N+_D[Q']) >= 1/2*(1 - w(N+_D[u])) + w(u) + w(N+_D(Q') cap N+_D(u))!
    //        Wait: THAT ONLY FAILS IF w(N+_D(u)) IS LARGE AND Q' MISSES N+_D(u)!
    //        **SO PICK u MINIMIZING w(N+_D(u)) (STRICT OUT-NEIGHBORHOOD WEIGHT)!!**
    //        WAIT A SECOND!! IF w(N+_D(u)) <= w(u) (e.g. a sink, or w(N+(u)) <= w(u)):
    //        THEN 1/2*(1 - w(u) - w(N+(u))) + w(u) = 1/2 + 1/2*(w(u) - w(N+(u))) >= 1/2!!
    //      Let's test this exact induction + u = argmin w(N+(u)) - w(u) AND all other rules!

    int total = 0, sub2b_hard = 0;
    int fail_canon_any = 0, fail_cl_any_u = 0, fail_cl_best_u = 0, fail_cl_min_out = 0;
    int fail_2step_from_S = 0;

    for (int dig = 0; dig <= 1; ++dig) {
        for (int n : {7, 8, 9, 10, 11, 12}) {
            for (int t = 0; t < 4000; ++t) {
                Digraph D; D.init(n);
                int split = n / 2;
                double p = 0.25 + 0.55 * rand_real();
                for (int i = 0; i < n; ++i)
                    for (int j = i + 1; j < n; ++j) {
                        bool same = (i < split) == (j < split);
                        if (same || rand_real() < p) {
                            if (dig && rand_real() < 0.2) { D.add_arc(i, j); D.add_arc(j, i); }
                            else if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                        }
                    }
                // Generate spiky weights (Dirichlet-like) to trigger Subcase 2B!
                double w[32], wsum = 0.0;
                int wtype = t % 3;
                for (int i = 0; i < n; ++i) {
                    if (wtype == 0) w[i] = -log(max(1e-9, rand_real()));
                    else if (wtype == 1) w[i] = pow(rand_real(), 3.0);
                    else w[i] = (rng() % 3 == 0) ? 0.0 : (1.0 + rng() % 5);
                    wsum += w[i];
                }
                if (wsum < 1e-12) { w[0] = 1.0; wsum = 1.0; }
                for (int i = 0; i < n; ++i) w[i] /= wsum;

                // Find argmax_{IS S} w(N+[S])
                uint32_t bestS = 0;
                double bestSw = -1.0;
                for (int u = 0; u < n; ++u) {
                    double vu = weight_of(np_set(D, 1u << u), w);
                    if (vu > bestSw) { bestSw = vu; bestS = 1u << u; }
                    uint32_t M = D.all_mask & ~((1u << u) | D.out[u] | D.in[u]);
                    uint32_t m = M & ~((1u << (u + 1)) - 1u);
                    while (m) {
                        int v = __builtin_ctz(m); m &= m - 1;
                        double vuv = weight_of(np_set(D, (1u << u) | (1u << v)), w);
                        if (vuv > bestSw) { bestSw = vuv; bestS = (1u << u) | (1u << v); }
                    }
                }
                total++;
                if (npp_set(D, bestS) == D.all_mask) continue; // Already QK!

                // Check if hard Subcase 2B: |A0| >= 3 and no 1-dominator
                uint32_t A = np_set(D, bestS);
                uint32_t Z = D.all_mask & ~npp_set(D, bestS);
                // Check if Z has a king z
                bool has_z_king = false;
                int zking = -1;
                uint32_t zt = Z;
                while (zt) {
                    int z = __builtin_ctz(zt); zt &= zt - 1;
                    if (is_qk_induced(D, Z, 1u << z)) { has_z_king = true; zking = z; break; }
                }
                if (!has_z_king) continue;
                uint32_t Mz = D.all_mask & ~((1u << zking) | D.out[zking] | D.in[zking]);
                uint32_t A0 = A & Mz;
                if (__builtin_popcount(A0) < 3) continue;
                bool has_1dom = false;
                uint32_t at = A0;
                while (at) {
                    int a = __builtin_ctz(at); at &= at - 1;
                    if ((((1u << a) | D.out[a]) & A0) == A0) { has_1dom = true; break; }
                }
                if (has_1dom) continue;

                sub2b_hard++;

                // Test 1: Canonical S_u = {u, wking(M(u))} for ANY u in V
                bool ok_canon = false;
                for (int u = 0; u < n; ++u) {
                    uint32_t M = D.all_mask & ~((1u << u) | D.out[u] | D.in[u]);
                    uint32_t Q = (1u << u);
                    if (M != 0) Q |= (1u << weighted_king(D, M, w));
                    if (npp_set(D, Q) == D.all_mask && weight_of(np_set(D, Q), w) >= 0.5 - 1e-12) {
                        ok_canon = true; break;
                    }
                }
                if (!ok_canon) fail_canon_any++;

                // Test 2: CL-induction on R(u) = V \ N+[u] using BEST QK Q' of D[R(u)]
                // Specifically: does there exist u in V such that EVERY QK Q' of D[R(u)] with w(N+_{R(u)}[Q']) >= w(R(u))/2
                // lifts (via Q' U {u} if Q' cap N-(u)==0 else Q') to a QK of D with w(N+_D[Q]) >= 1/2?
                bool ok_cl_any = false;
                int u_min_out = 0;
                double best_margin = 1e9;
                for (int u = 0; u < n; ++u) {
                    double margin = weight_of(D.out[u], w) - w[u];
                    if (margin < best_margin) { best_margin = margin; u_min_out = u; }
                }
                auto test_cl_u = [&](int u) -> bool {
                    uint32_t R = D.all_mask & ~((1u << u) | D.out[u]);
                    if (R == 0) return weight_of((1u << u) | D.out[u], w) >= 0.5 - 1e-12;
                    double wR = weight_of(R, w);
                    // Enumerate all QKs of D[R] (size 1 or 2 since alpha<=2!)
                    // Check if ALL good QKs of D[R] lift with weight >= 1/2
                    bool found_good = false;
                    for (int a = 0; a < n; ++a) {
                        if (!((R >> a) & 1u)) continue;
                        // size 1
                        if (is_qk_induced(D, R, 1u << a)) {
                            uint32_t Qp = 1u << a;
                            if (weight_of(np_set(D, Qp) & R, w) >= 0.5 * wR - 1e-12) {
                                found_good = true;
                                uint32_t Q = (Qp & D.in[u]) ? Qp : (Qp | (1u << u));
                                if (weight_of(np_set(D, Q), w) < 0.5 - 1e-12) return false;
                            }
                        }
                        // size 2
                        uint32_t Ma = R & ~((1u << a) | D.out[a] | D.in[a]);
                        uint32_t m = Ma & ~((1u << (a + 1)) - 1u);
                        while (m) {
                            int b = __builtin_ctz(m); m &= m - 1;
                            uint32_t Qp = (1u << a) | (1u << b);
                            if (is_qk_induced(D, R, Qp)) {
                                if (weight_of(np_set(D, Qp) & R, w) >= 0.5 * wR - 1e-12) {
                                    found_good = true;
                                    uint32_t Q = (Qp & D.in[u]) ? Qp : (Qp | (1u << u));
                                    if (weight_of(np_set(D, Q), w) < 0.5 - 1e-12) return false;
                                }
                            }
                        }
                    }
                    return found_good;
                };
                for (int u = 0; u < n; ++u) if (test_cl_u(u)) { ok_cl_any = true; break; }
                if (!ok_cl_any) fail_cl_any_u++;
                if (!test_cl_u(u_min_out)) fail_cl_min_out++;
            }
        }
    }
    cout << "Total weighted alpha<=2 tested: " << total << "\n";
    cout << "Hard Subcase 2B (|A0|>=3, no 1-dom): " << sub2b_hard << "\n";
    cout << "  Canonical S_u (ANY u) fails: " << fail_canon_any << "\n";
    cout << "  Universal CL-lift on R(u) (ANY u) fails: " << fail_cl_any_u << "\n";
    cout << "  Universal CL-lift on R(u_min_out) fails: " << fail_cl_min_out << "\n";
    return 0;
}
