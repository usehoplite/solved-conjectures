#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[32], in[32], all_mask;
    void init(int N) {
        n = N; all_mask = (1u << N) - 1u;
        for (int i = 0; i < N; ++i) out[i] = in[i] = 0;
    }
    inline void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    inline void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    inline bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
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

inline double weight_of(uint32_t mask, const double *w) {
    double s = 0.0;
    while (mask) { int v = __builtin_ctz(mask); mask &= mask - 1; s += w[v]; }
    return s;
}

int weighted_king(const Digraph &D, uint32_t sub, const double *w) {
    int best_v = -1, best_deg = -1;
    double best_w = -1.0;
    uint32_t t = sub;
    while (t) {
        int v = __builtin_ctz(t); t &= t - 1;
        uint32_t np = ((1u << v) | D.out[v]) & sub;
        double val = weight_of(np, w);
        int deg = __builtin_popcount(np);
        if (val > best_w + 1e-12 || (fabs(val - best_w) <= 1e-12 && deg > best_deg)) {
            best_w = val; best_deg = deg; best_v = v;
        }
    }
    return best_v;
}

bool has_alpha_le_2(const Digraph &D) {
    uint32_t nonadj[32];
    for (int i = 0; i < D.n; ++i) nonadj[i] = D.all_mask & ~((1u << i) | D.out[i] | D.in[i]);
    for (int i = 0; i < D.n; ++i) {
        uint32_t m = nonadj[i] & ~((1u << (i + 1)) - 1u);
        while (m) {
            int j = __builtin_ctz(m); m &= m - 1;
            if (nonadj[i] & nonadj[j] & ~((1u << (j + 1)) - 1u)) return false;
        }
    }
    return true;
}

int main() {
    mt19937_64 rng(202612043ULL);
    auto rand_real = [&]() { return uniform_real_distribution<double>(0.0, 1.0)(rng); };

    // Test 1: On 60,000 weighted alpha(D)<=2 digraphs, test:
    //   A) argmax_u f(u) = w(N+[u]) + 0.5*w(M(u)) -> is S_u a QK?
    //   B) argmax_u w(N+[S_u]) -> is S_u a QK?
    //   C) Blocker graph on V: u -> b if b in B(u) \ N++[v_u]. Does it EVER have a cycle?
    //   D) Even stronger: restricted to U_good = {u : w(N+[S_u]) >= 1/2}, does EVERY u in U_good
    //      that fails QK have a blocker b with w(N+[S_b]) >= 1/2?
    //   E) Unweighted blocker graph for M-Completion(alpha<=2): u -> b if b in B(u) \ N++[v_u] (v_u = max-outdeg king of M(u))
    int tot = 0;
    int fail_f = 0, fail_wSu = 0, fail_canon = 0;
    int has_blocker_cycle = 0, no_good_blocker = 0;
    int has_unw_blocker_cycle = 0;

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
                double w[32], wsum = 0.0;
                for (int i = 0; i < n; ++i) {
                    w[i] = (t % 2 == 0) ? -log(max(1e-9, rand_real())) : pow(rand_real(), 3.0);
                    wsum += w[i];
                }
                for (int i = 0; i < n; ++i) w[i] /= wsum;

                tot++;
                uint32_t Su[32], miss[32];
                double fval[32], wSu[32];
                bool isqk[32];
                int best_f_u = 0, best_wSu_u = 0;
                bool any_canon = false;

                for (int u = 0; u < n; ++u) {
                    uint32_t M = D.all_mask & ~((1u << u) | D.out[u] | D.in[u]);
                    Su[u] = (1u << u);
                    if (M != 0) Su[u] |= (1u << weighted_king(D, M, w));
                    fval[u] = weight_of((1u << u) | D.out[u], w) + 0.5 * weight_of(M, w);
                    wSu[u] = weight_of(np_set(D, Su[u]), w);
                    uint32_t npp = npp_set(D, Su[u]);
                    miss[u] = D.all_mask & ~npp;
                    isqk[u] = (miss[u] == 0);
                    if (isqk[u] && wSu[u] >= 0.5 - 1e-12) any_canon = true;
                    if (fval[u] > fval[best_f_u]) best_f_u = u;
                    if (wSu[u] > wSu[best_wSu_u]) best_wSu_u = u;
                }
                if (!isqk[best_f_u]) fail_f++;
                if (!isqk[best_wSu_u]) fail_wSu++;
                if (!any_canon) fail_canon++;

                // Check if blocker graph has a cycle (using Floyd/DFS)
                // Edge u -> b if b in miss[u]
                uint32_t reach[32];
                for (int u = 0; u < n; ++u) reach[u] = miss[u];
                for (int k = 0; k < n; ++k)
                    for (int u = 0; u < n; ++u)
                        if ((reach[u] >> k) & 1u) reach[u] |= reach[k];
                bool cyc = false;
                for (int u = 0; u < n; ++u) if ((reach[u] >> u) & 1u) { cyc = true; break; }
                if (cyc) has_blocker_cycle++;

                // Check if every non-QK u with wSu[u] >= 1/2 has a blocker b with wSu[b] >= 1/2
                for (int u = 0; u < n; ++u) {
                    if (!isqk[u] && wSu[u] >= 0.5 - 1e-12) {
                        bool found_b = false;
                        uint32_t m = miss[u];
                        while (m) {
                            int b = __builtin_ctz(m); m &= m - 1;
                            if (wSu[b] >= 0.5 - 1e-12) { found_b = true; break; }
                        }
                        if (!found_b) { no_good_blocker++; break; }
                    }
                }

                // Unweighted blocker graph (w = uniform)
                double wu[32]; for (int i = 0; i < n; ++i) wu[i] = 1.0 / n;
                uint32_t ureach[32];
                for (int u = 0; u < n; ++u) {
                    uint32_t M = D.all_mask & ~((1u << u) | D.out[u] | D.in[u]);
                    uint32_t Q = (1u << u);
                    if (M != 0) Q |= (1u << weighted_king(D, M, wu));
                    ureach[u] = D.all_mask & ~npp_set(D, Q);
                }
                for (int k = 0; k < n; ++k)
                    for (int u = 0; u < n; ++u)
                        if ((ureach[u] >> k) & 1u) ureach[u] |= ureach[k];
                bool ucyc = false;
                for (int u = 0; u < n; ++u) if ((ureach[u] >> u) & 1u) { ucyc = true; break; }
                if (ucyc) has_unw_blocker_cycle++;
            }
        }
    }

    cout << "Tested " << tot << " weighted alpha(D)<=2 digraphs:\n";
    cout << "  argmax f(u) fails QK:          " << fail_f << "\n";
    cout << "  argmax w(N+[S_u]) fails QK:    " << fail_wSu << "\n";
    cout << "  Canonical S_u (ANY u) fails:   " << fail_canon << "\n";
    cout << "  Weighted blocker graph cycles: " << has_blocker_cycle << "\n";
    cout << "  Unweighted blocker cycles:     " << has_unw_blocker_cycle << "\n";
    cout << "  Non-QK good u w/o good blocker:" << no_good_blocker << "\n";

    // Test 2: Adversarial SA trying to create a cycle in the unweighted blocker graph on alpha(D)<=2!
    cout << "\n=== SA trying to create unweighted blocker graph cycle on alpha(D)<=2 ===\n";
    for (int dig = 0; dig <= 1; ++dig) {
        for (int n : {7, 8, 9, 10, 12}) {
            bool found = false;
            Digraph bestD;
            double wu[32]; for (int i = 0; i < 32; ++i) wu[i] = 1.0;
            for (int r = 0; r < 25 && !found; ++r) {
                Digraph D; D.init(n);
                int split = n / 2;
                for (int i = 0; i < n; ++i)
                    for (int j = i + 1; j < n; ++j) {
                        bool same = (i < split) == (j < split);
                        if (same || rand_real() < 0.45) {
                            if (dig && rand_real() < 0.2) { D.add_arc(i, j); D.add_arc(j, i); }
                            else if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                        }
                    }
                auto eval = [&](const Digraph &G, bool &hit) -> double {
                    uint32_t reach[32];
                    int total_miss = 0, non_qk = 0;
                    for (int u = 0; u < G.n; ++u) {
                        uint32_t M = G.all_mask & ~((1u << u) | G.out[u] | G.in[u]);
                        uint32_t Q = (1u << u);
                        if (M != 0) Q |= (1u << weighted_king(G, M, wu));
                        reach[u] = G.all_mask & ~npp_set(G, Q);
                        if (reach[u]) non_qk++;
                        total_miss += __builtin_popcount(reach[u]);
                    }
                    uint32_t tc[32]; memcpy(tc, reach, sizeof(reach));
                    for (int k = 0; k < G.n; ++k)
                        for (int u = 0; u < G.n; ++u)
                            if ((tc[u] >> k) & 1u) tc[u] |= tc[k];
                    hit = false;
                    for (int u = 0; u < G.n; ++u) if ((tc[u] >> u) & 1u) { hit = true; break; }
                    return -10.0 * non_qk - 2.0 * total_miss;
                };
                bool hit = false;
                double curE = eval(D, hit);
                if (hit) { found = true; bestD = D; break; }
                for (int s = 0; s < 2000; ++s) {
                    double T = 10.0 * pow(0.01, (double)s / 2000);
                    int u = rng() % n, v = rng() % (n - 1); if (v >= u) v++;
                    bool uv = D.has_arc(u, v), vu = D.has_arc(v, u);
                    int mode = dig ? (rng() % 4) : (rng() % 3);
                    D.del_arc(u, v); D.del_arc(v, u);
                    if (mode == 1) D.add_arc(u, v);
                    else if (mode == 2) D.add_arc(v, u);
                    else if (mode == 3) { D.add_arc(u, v); D.add_arc(v, u); }
                    if (mode == 0 && !has_alpha_le_2(D)) {
                        if (uv) D.add_arc(u, v); if (vu) D.add_arc(v, u);
                        continue;
                    }
                    bool h2 = false;
                    double nxtE = eval(D, h2);
                    if (h2) { found = true; bestD = D; break; }
                    if (nxtE <= curE || rand_real() < exp(-(nxtE - curE) / T)) curE = nxtE;
                    else { D.del_arc(u, v); D.del_arc(v, u); if (uv) D.add_arc(u, v); if (vu) D.add_arc(v, u); }
                }
            }
            cout << (dig ? "[dig] " : "[ori] ") << "n=" << n << (found ? " FOUND BLOCKER CYCLE!" : " NO BLOCKER CYCLE") << "\n";
        }
    }
    return 0;
}
