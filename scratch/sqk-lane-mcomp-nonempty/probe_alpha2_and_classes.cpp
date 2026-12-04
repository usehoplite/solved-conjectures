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
    inline void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    inline bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
};

inline uint32_t npp_vertex(const Digraph &D, int u) {
    uint32_t r = (1u << u) | D.out[u], o = D.out[u];
    while (o) { int v = __builtin_ctz(o); o &= o - 1; r |= D.out[v]; }
    return r;
}

inline uint32_t nmm_vertex(const Digraph &D, int b) {
    uint32_t r = (1u << b) | D.in[b], i = D.in[b];
    while (i) { int v = __builtin_ctz(i); i &= i - 1; r |= D.in[v]; }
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

// For alpha(D) <= 2, M(u) is semicomplete! Check if u has a valid M-Completion QK.
bool valid_seed_alpha2(const Digraph &D, int u, const uint32_t *nmm) {
    uint32_t npp_u = npp_vertex(D, u);
    uint32_t B = D.in[u] & ~npp_u;
    if (B == 0) return true;
    uint32_t M = D.all_mask & ~((1u << u) | D.out[u] | D.in[u]);
    if (M == 0) return false;
    uint32_t t = M;
    while (t) {
        int v = __builtin_ctz(t); t &= t - 1;
        if (!is_qk_induced(D, M, 1u << v)) continue;
        // Check if {u, v} 2-dominates B
        bool ok = true;
        uint32_t bt = B;
        while (bt) {
            int b = __builtin_ctz(bt); bt &= bt - 1;
            if (((1u << v) & nmm[b]) == 0) { ok = false; break; }
        }
        if (ok) return true;
    }
    return false;
}

int main() {
    mt19937_64 rng(777777);
    auto rand_real = [&]() { return uniform_real_distribution<double>(0.0, 1.0)(rng); };

    // 1. Test seed rules on 40,000 random alpha(D) <= 2 digraphs (king-free & general, n=8..16)
    cout << "=== 1. Seed rules on alpha(D) <= 2 (n=8..16, ori+dig) ===\n";
    int tot = 0, kingfree = 0, empty_mc = 0;
    int fail_all_mind = 0, fail_any_mind = 0, fail_all_maxdp = 0, fail_any_maxdp = 0;
    int fail_any_minB = 0, fail_all_minB = 0, fail_max_npp = 0;
    int fail_any_mind_kf = 0, fail_all_mind_kf = 0, fail_any_maxdp_kf = 0;

    for (int dig = 0; dig <= 1; ++dig) {
        for (int n : {8, 10, 12, 14, 16}) {
            for (int t = 0; t < 3000; ++t) {
                Digraph D; D.init(n);
                int split = n / 2;
                double p = 0.2 + 0.6 * rand_real();
                for (int i = 0; i < n; ++i)
                    for (int j = i + 1; j < n; ++j) {
                        bool same = (i < split) == (j < split);
                        if (same || rand_real() < p) {
                            if (dig && rand_real() < 0.2) { D.add_arc(i, j); D.add_arc(j, i); }
                            else if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                        }
                    }
                uint32_t nmm[32];
                for (int b = 0; b < n; ++b) nmm[b] = nmm_vertex(D, b);
                uint32_t vm = 0;
                int min_dm = 99, max_dp = -1, min_b = 99, max_npp = -1;
                int dm[32], dp[32], bc[32], nppc[32];
                bool has_king = false;
                for (int u = 0; u < n; ++u) {
                    if (valid_seed_alpha2(D, u, nmm)) vm |= (1u << u);
                    dm[u] = __builtin_popcount(D.in[u]);
                    dp[u] = __builtin_popcount(D.out[u]);
                    uint32_t npp_u = npp_vertex(D, u);
                    bc[u] = __builtin_popcount(D.in[u] & ~npp_u);
                    nppc[u] = __builtin_popcount(npp_u);
                    if (bc[u] == 0) has_king = true;
                    min_dm = min(min_dm, dm[u]);
                    max_dp = max(max_dp, dp[u]);
                    min_b = min(min_b, bc[u]);
                    max_npp = max(max_npp, nppc[u]);
                }
                tot++;
                if (!has_king) kingfree++;
                if (vm == 0) empty_mc++;
                uint32_t s_dm = 0, s_dp = 0, s_b = 0, s_npp = 0;
                for (int u = 0; u < n; ++u) {
                    if (dm[u] == min_dm) s_dm |= (1u << u);
                    if (dp[u] == max_dp) s_dp |= (1u << u);
                    if (bc[u] == min_b) s_b |= (1u << u);
                    if (nppc[u] == max_npp) s_npp |= (1u << u);
                }
                if ((s_dm & vm) != s_dm) { fail_all_mind++; if (!has_king) fail_all_mind_kf++; }
                if ((s_dm & vm) == 0) { fail_any_mind++; if (!has_king) fail_any_mind_kf++; }
                if ((s_dp & vm) != s_dp) fail_all_maxdp++;
                if ((s_dp & vm) == 0) { fail_any_maxdp++; if (!has_king) fail_any_maxdp_kf++; }
                if ((s_b & vm) != s_b) fail_all_minB++;
                if ((s_b & vm) == 0) fail_any_minB++;
                if ((s_npp & vm) == 0) fail_max_npp++;
            }
        }
    }
    cout << "Total=" << tot << " kingfree=" << kingfree << " empty=" << empty_mc << "\n";
    cout << "ALL argmin d- : fails=" << fail_all_mind << " (kingfree=" << fail_all_mind_kf << ")\n";
    cout << "ANY argmin d- : fails=" << fail_any_mind << " (kingfree=" << fail_any_mind_kf << ")\n";
    cout << "ALL argmax d+ : fails=" << fail_all_maxdp << "\n";
    cout << "ANY argmax d+ : fails=" << fail_any_maxdp << " (kingfree=" << fail_any_maxdp_kf << ")\n";
    cout << "ALL argmin |B|: fails=" << fail_all_minB << "\n";
    cout << "ANY argmin |B|: fails=" << fail_any_minB << "\n";
    cout << "ANY argmax|N++|: fails=" << fail_max_npp << "\n";

    // 2. SA attack on ALL argmin d- and ANY argmin d- specifically for alpha(D) <= 2 (n=8..16)
    cout << "\n=== 2. SA attack on ALL/ANY argmin d- for alpha(D)<=2 ===\n";
    for (int target_any = 0; target_any <= 1; ++target_any) {
        for (int dig = 0; dig <= 1; ++dig) {
            for (int n : {8, 10, 12, 14, 16}) {
                bool found = false;
                Digraph bestD;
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
                        uint32_t nmm[32];
                        for (int b = 0; b < G.n; ++b) nmm[b] = nmm_vertex(G, b);
                        int min_d = G.n;
                        for (int v = 0; v < G.n; ++v) min_d = min(min_d, __builtin_popcount(G.in[v]));
                        if (!target_any) {
                            int d0 = __builtin_popcount(G.in[0]);
                            int pen = 0;
                            for (int v = 1; v < G.n; ++v) {
                                int dv = __builtin_popcount(G.in[v]);
                                if (dv < d0) pen += (d0 - dv);
                            }
                            bool ok = valid_seed_alpha2(G, 0, nmm);
                            hit = (pen == 0 && !ok);
                            int b0 = __builtin_popcount(G.in[0] & ~npp_vertex(G, 0));
                            return 40.0 * pen + (ok ? 100.0 : 0.0) + (b0 < 2 ? 20.0 * (2 - b0) : 0.0);
                        } else {
                            int val = 0, b0c = 0;
                            for (int v = 0; v < G.n; ++v) {
                                if (__builtin_popcount(G.in[v]) == min_d) {
                                    if (valid_seed_alpha2(G, v, nmm)) val++;
                                    if ((G.in[v] & ~npp_vertex(G, v)) == 0) b0c++;
                                }
                            }
                            hit = (val == 0);
                            return 100.0 * val + 40.0 * b0c;
                        }
                    };
                    bool hit = false;
                    double curE = eval(D, hit);
                    if (hit) { found = true; bestD = D; break; }
                    for (int s = 0; s < 3000; ++s) {
                        double T = 15.0 * pow(0.01, (double)s / 3000);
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
                if (found) {
                    cout << (target_any ? "[ANY] " : "[ALL] ") << (dig ? "[dig] " : "[ori] ")
                         << "alpha<=2 n=" << n << " FOUND FAIL! adj=[";
                    for (int i = 0; i < n; ++i) { if (i) cout << ","; cout << bestD.out[i]; }
                    cout << "]\n";
                }
            }
        }
    }
    cout << "Done SA attack on alpha<=2 argmin d-.\n";
    return 0;
}
