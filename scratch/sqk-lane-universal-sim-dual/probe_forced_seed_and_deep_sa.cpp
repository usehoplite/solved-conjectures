#include <bits/stdc++.h>
using namespace std;

struct LPResult {
    double beta = 0.0;
    vector<pair<int, double>> primal_support;
    vector<double> dual_w;
    bool ok = false;
};

LPResult solve_game_lp(int R, const vector<vector<double>>& cols) {
    int m = (int)cols.size();
    if (m == 0) return {};
    int total_vars = m + R + R;

    auto get_col = [&](int var, vector<double>& out) {
        out.assign(R, 0.0);
        if (var < m) {
            for (int r = 0; r < R; ++r) out[r] = cols[var][r];
        } else if (var < m + R) {
            out[var - m] = -1.0;
        } else {
            out[var - m - R] = 1.0;
        }
    };

    vector<int> basis(R);
    for (int r = 0; r < R; ++r) basis[r] = m + R + r;
    vector<vector<double>> Binv(R, vector<double>(R, 0.0));
    for (int r = 0; r < R; ++r) Binv[r][r] = 1.0;
    vector<double> xB(R, 1.0);

    auto run_phase = [&](const vector<double>& c, int max_var) -> bool {
        vector<double> pi(R), col(R), d(R);
        const double EPS = 1e-10;
        for (int iter = 0; iter < 50000; ++iter) {
            for (int i = 0; i < R; ++i) {
                double s = 0.0;
                for (int r = 0; r < R; ++r) s += c[basis[r]] * Binv[r][i];
                pi[i] = s;
            }
            int enter = -1;
            double best_rc = -1e-9;
            for (int j = 0; j < max_var; ++j) {
                double rc = c[j];
                if (j < m) {
                    const auto& cj = cols[j];
                    for (int r = 0; r < R; ++r) rc -= pi[r] * cj[r];
                } else if (j < m + R) {
                    rc += pi[j - m];
                } else {
                    rc -= pi[j - m - R];
                }
                if (rc < best_rc) {
                    best_rc = rc;
                    enter = j;
                    if (iter > 2000) break;
                }
            }
            if (enter == -1) return true;

            get_col(enter, col);
            for (int r = 0; r < R; ++r) {
                double s = 0.0;
                for (int i = 0; i < R; ++i) s += Binv[r][i] * col[i];
                d[r] = s;
            }
            int leave = -1;
            double min_ratio = 1e300;
            for (int r = 0; r < R; ++r) {
                if (d[r] > EPS) {
                    double ratio = xB[r] / d[r];
                    if (ratio < min_ratio - 1e-12 || (fabs(ratio - min_ratio) <= 1e-12 && basis[r] < basis[leave])) {
                        min_ratio = ratio;
                        leave = r;
                    }
                }
            }
            if (leave == -1) return false;

            double piv = d[leave];
            for (int i = 0; i < R; ++i) Binv[leave][i] /= piv;
            xB[leave] /= piv;
            for (int r = 0; r < R; ++r) {
                if (r == leave) continue;
                double factor = d[r];
                if (fabs(factor) < 1e-15) continue;
                for (int i = 0; i < R; ++i) Binv[r][i] -= factor * Binv[leave][i];
                xB[r] -= factor * xB[leave];
                if (xB[r] < 0 && xB[r] > -1e-12) xB[r] = 0.0;
            }
            basis[leave] = enter;
        }
        return false;
    };

    vector<double> c1(total_vars, 0.0);
    for (int r = 0; r < R; ++r) c1[m + R + r] = 1.0;
    if (!run_phase(c1, total_vars)) return {};
    double p1_obj = 0.0;
    for (int r = 0; r < R; ++r) if (basis[r] >= m + R) p1_obj += xB[r];
    if (p1_obj > 1e-7) return {};

    for (int r = 0; r < R; ++r) {
        if (basis[r] >= m + R) {
            int enter = -1;
            for (int j = 0; j < m + R; ++j) {
                double val = 0.0;
                if (j < m) {
                    for (int i = 0; i < R; ++i) val += Binv[r][i] * cols[j][i];
                } else {
                    val = -Binv[r][j - m];
                }
                if (fabs(val) > 1e-8) { enter = j; break; }
            }
            if (enter != -1) {
                vector<double> col(R), d(R);
                get_col(enter, col);
                for (int i = 0; i < R; ++i) {
                    double s = 0.0;
                    for (int k = 0; k < R; ++k) s += Binv[i][k] * col[k];
                    d[i] = s;
                }
                double piv = d[r];
                for (int i = 0; i < R; ++i) Binv[r][i] /= piv;
                xB[r] /= piv;
                for (int i = 0; i < R; ++i) {
                    if (i == r) continue;
                    double f = d[i];
                    for (int k = 0; k < R; ++k) Binv[i][k] -= f * Binv[r][k];
                    xB[i] -= f * xB[r];
                }
                basis[r] = enter;
            }
        }
    }

    vector<double> c2(m + R, 0.0);
    for (int j = 0; j < m; ++j) c2[j] = 1.0;
    c2.resize(total_vars, 1e6);
    if (!run_phase(c2, m + R)) return {};

    double opt = 0.0;
    for (int r = 0; r < R; ++r) if (basis[r] < m) opt += xB[r];
    if (opt <= 1e-12) return {};

    LPResult res;
    res.ok = true;
    res.beta = 1.0 / opt;
    for (int r = 0; r < R; ++r) {
        if (basis[r] < m && xB[r] > 1e-11) {
            res.primal_support.push_back({basis[r], xB[r] / opt});
        }
    }
    res.dual_w.assign(R, 0.0);
    double sum_y = 0.0;
    for (int i = 0; i < R; ++i) {
        double y = 0.0;
        for (int r = 0; r < R; ++r) y += c2[basis[r]] * Binv[r][i];
        if (y < 0 && y > -1e-9) y = 0.0;
        res.dual_w[i] = y;
        sum_y += y;
    }
    if (sum_y > 1e-12) {
        for (int i = 0; i < R; ++i) res.dual_w[i] /= sum_y;
    }
    return res;
}

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    bool is_sink_free() const {
        for (int i = 0; i < n; ++i) if (out[i] == 0) return false;
        return true;
    }
    bool is_strongly_connected() const {
        if (n <= 1) return true;
        auto bfs = [&](const vector<uint64_t>& adj) {
            uint64_t vis = 1ULL, frontier = 1ULL;
            while (frontier) {
                uint64_t nxt = 0;
                uint64_t f = frontier;
                while (f) {
                    int u = __builtin_ctzll(f);
                    f &= f - 1;
                    nxt |= adj[u];
                }
                frontier = nxt & ~vis;
                vis |= frontier;
            }
            return vis == ((n == 64) ? ~0ULL : ((1ULL << n) - 1ULL));
        };
        return bfs(out) && bfs(in);
    }
};

// Enumerate all valid completions Q2 <= C \ A1 such that A1 U N+(A1) U N+[Q2] U N++(Q2) = C
vector<uint64_t> enumerate_forced_seed_qks(const Digraph& C, uint64_t A1, int limit = 100000) {
    int n = C.n;
    uint64_t all_mask = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    uint64_t cov1_init = A1;
    uint64_t cov2_init = 0;
    uint64_t t = A1;
    while (t) {
        int u = __builtin_ctzll(t);
        t &= t - 1;
        cov2_init |= C.out[u];
    }
    uint64_t allowed = all_mask & ~A1;
    vector<uint64_t> in2(n, 0);
    for (int v = 0; v < n; ++v) {
        uint64_t m = (1ULL << v) | C.in[v];
        uint64_t s = C.in[v];
        while (s) {
            int u = __builtin_ctzll(s);
            s &= s - 1;
            m |= C.in[u];
        }
        in2[v] = m;
    }
    vector<uint64_t> qks;
    function<void(uint64_t, uint64_t, uint64_t, uint64_t)> dfs =
        [&](uint64_t Q, uint64_t cand, uint64_t cov1, uint64_t cov2) {
            if ((int)qks.size() >= limit) return;
            uint64_t uncov = all_mask & ~(cov1 | cov2);
            if (uncov == 0) {
                qks.push_back(Q);
                uint64_t c = cand;
                while (c) {
                    int u = __builtin_ctzll(c);
                    c &= c - 1;
                    uint64_t ncand = c & ~(C.out[u] | C.in[u]);
                    uint64_t ncov1 = cov1 | (1ULL << u) | C.out[u];
                    dfs(Q | (1ULL << u), ncand, ncov1, cov2);
                }
                return;
            }
            int best_v = -1, best_cnt = 1e9;
            uint64_t u_iter = uncov;
            while (u_iter) {
                int v = __builtin_ctzll(u_iter);
                u_iter &= u_iter - 1;
                uint64_t opts = in2[v] & cand;
                int cnt = __builtin_popcountll(opts);
                if (cnt == 0) return;
                if (cnt < best_cnt) { best_cnt = cnt; best_v = v; if (cnt == 1) break; }
            }
            uint64_t opts = in2[best_v] & cand;
            uint64_t rem_cand = cand;
            while (opts) {
                int u = __builtin_ctzll(opts);
                opts &= opts - 1;
                rem_cand &= ~(1ULL << u);
                uint64_t ncand = rem_cand & ~(C.out[u] | C.in[u]);
                uint64_t ncov1 = cov1 | (1ULL << u) | C.out[u];
                uint64_t ncov2 = cov2;
                uint64_t o = C.out[u];
                while (o) {
                    int w = __builtin_ctzll(o);
                    o &= o - 1;
                    ncov2 |= C.out[w];
                }
                dfs(Q | (1ULL << u), ncand, ncov1, ncov2);
            }
        };
    dfs(0, allowed, cov1_init, cov2_init);
    return qks;
}

pair<double, double> eval_forced_seed(const Digraph& C, uint64_t A1) {
    auto qks = enumerate_forced_seed_qks(C, A1);
    int n = C.n, m = (int)qks.size();
    if (m == 0) return {0.0, 0.0};
    vector<vector<double>> cols_sim(m, vector<double>(n + 1, 0.0));
    vector<vector<double>> cols_strong(m, vector<double>(2 * n, 0.0));
    for (int j = 0; j < m; ++j) {
        uint64_t Q = qks[j];
        int sz = __builtin_popcountll(Q);
        uint64_t np = A1 | Q;
        uint64_t t = Q;
        while (t) { int u = __builtin_ctzll(t); t &= t - 1; np |= C.out[u]; }
        for (int v = 0; v < n; ++v) {
            cols_sim[j][v] = ((np >> v) & 1ULL) ? 1.0 : 0.0;
            cols_strong[j][v] = cols_sim[j][v];
            cols_strong[j][n + v] = ((Q >> v) & 1ULL) ? 0.0 : 1.0;
        }
        cols_sim[j][n] = 1.0 - (double)sz / (double)n;
    }
    auto r1 = solve_game_lp(n + 1, cols_sim);
    auto r2 = solve_game_lp(2 * n, cols_strong);
    return {r1.beta, r2.beta};
}

void test_forced_seed() {
    cout << "=== TEST 1: FORCED-SEED Sim(C, A1) & StrongSim(C, A1) ON RANDOM SC DIGRAPHS ===\n";
    mt19937_64 rng(42);
    double min_sim = 1e9, min_strong = 1e9;
    int ce_sim = 0, ce_strong = 0, total = 0;
    Digraph worst_C; uint64_t worst_A1 = 0;
    Digraph worst_C_st; uint64_t worst_A1_st = 0;

    for (int n = 3; n <= 9; ++n) {
        int graphs = (n <= 7) ? 80 : 30;
        for (int g = 0; g < graphs; ++g) {
            Digraph C(n);
            for (int i = 0; i < n; ++i) C.add_arc(i, (i + 1) % n);
            bool ori = (g % 2 == 0);
            double p = uniform_real_distribution<double>(0.05, 0.5)(rng);
            for (int i = 0; i < n; ++i) for (int j = 0; j < n; ++j) if (i != j) {
                if (ori && (((C.out[i] >> j) & 1ULL) || ((C.out[j] >> i) & 1ULL))) continue;
                if (uniform_real_distribution<double>(0, 1)(rng) < p) C.add_arc(i, j);
            }
            int subsets = (n <= 7) ? (1 << n) - 1 : 40;
            for (int s = 1; s <= subsets; ++s) {
                uint64_t A1 = (n <= 7) ? (uint64_t)s : (rng() & ((1ULL << n) - 1ULL));
                if (A1 == 0) continue;
                auto [bs, bst] = eval_forced_seed(C, A1);
                total++;
                if (bs < 0.5 - 1e-7) ce_sim++;
                if (bst < 0.5 - 1e-7) ce_strong++;
                if (bs < min_sim) { min_sim = bs; worst_C = C; worst_A1 = A1; }
                if (bst < min_strong) { min_strong = bst; worst_C_st = C; worst_A1_st = A1; }
            }
        }
    }
    cout << "Tested " << total << " (C, A1) pairs: Sim CEs=" << ce_sim
         << " (min=" << fixed << setprecision(6) << min_sim << "), StrongSim CEs=" << ce_strong
         << " (min=" << min_strong << ")\n";
    if (ce_sim > 0) {
        cout << "  WORST Sim CE: n=" << worst_C.n << " A1=" << worst_A1 << " arcs:";
        for (int u = 0; u < worst_C.n; ++u)
            for (int v = 0; v < worst_C.n; ++v)
                if ((worst_C.out[u] >> v) & 1ULL) cout << " " << u << "->" << v;
        cout << "\n";
    }
    if (ce_strong > 0) {
        cout << "  WORST StrongSim CE: n=" << worst_C_st.n << " A1=" << worst_A1_st << " arcs:";
        for (int u = 0; u < worst_C_st.n; ++u)
            for (int v = 0; v < worst_C_st.n; ++v)
                if ((worst_C_st.out[u] >> v) & 1ULL) cout << " " << u << "->" << v;
        cout << "\n";
    }
}

// Test large SL-blowups via explicit structured QK families!
void test_large_sl_blowups() {
    cout << "\n=== TEST 2: LARGE SL-BLOWUPS (SL-C3[I3]+2pA n=27, SL-T5[I2]+2pA n=30, SL-T5[I3]+2pA n=45) ===\n";
    // In SL-B[I_r] + q*pA:
    // Core has |B| layers V_0, ..., V_{b-1}, each of size r.
    // Each core vertex u in V_i has q partners L_u with u -> L_u -> (V_i \ {u}).
    // Consider the following explicit QK construction for any base QK Q_B of B and choice of one vertex u_i in V_i for each i in Q_B?
    // WAIT: If we pick ALL of V_i for i in Q_B:
    //   - All of V_i is in Q, so all partners L_u (u in V_i) are in N^+(Q) (distance 1)!
    //   - All V_j (j in N^+_B(Q_B)) are in N^+(Q) (distance 1), and their partners L_w (w in V_j) are in N^{++}(Q) (distance 2)!
    //   - All V_k (k in N^{++}_B(Q_B)) are in N^{++}(Q) (distance 2), wait: what about their partners L_z (z in V_k)?
    //     L_z has only in-neighbor z in V_k (distance 2), so L_z is at distance 3!
    //     SO we MUST add ALL partners L_z (for z in V_k, k not in N^+_B[Q_B]) to Q!
    //   WAIT: Are partners L_z independent of each other and of V_i (i in Q_B)?
    //     YES! Because L_z only has arcs to V_k \ {z}, and k is NOT in Q_B (in fact k not in N^+_B[Q_B])!
    //   SO Q(Q_B) = (U_{i in Q_B} V_i) U (U_{k not in N^+_B[Q_B], z in V_k} L_z) IS ALWAYS A QUASI-KERNEL!
    //   WAIT A SECOND! Check its size and N^+[Q]!
    //   Let's ALSO check: what if for a layer V_k with k not in N^+_B[Q_B], we pick ONE vertex z in V_k and its partners? No, z->L_z.
    //   Wait: if we put Q_B = {i} in T_5 (b=5, |N^+[i]| = 3, |V \ N^+[i]| = 2):
    //     |Q(Q_B)| = r + 2 * r * q! For r=3, q=2: 3 + 12 = 15 <= 45/2 = 22.5!!
    //     AND in T_5, averaging over the 5 rotations i = 0..4:
    //     - Every core vertex u is in Q with prob 1/5, and in N^+[Q] with prob 3/5 (from Q_B) + 2/5 (from L_z -> V_k\{z} for r>=2!) = 1!!
    //     - Every partner l in L_u is in Q with prob 2/5 (when u's layer is at dist 2 from Q_B), and in N^+[Q] with prob 1/5 (when u in Q) + 2/5 (when l in Q) = 3/5 >= 1/2!!
    //   HOLD EVERYTHING!! CHECK THAT FOR SL-C3[I_r]+qpA TOO!!
    //   In C_3 (b=3, |Q_B|=1, |N^+[Q_B]|=2, |V \ N^+[Q_B]|=1):
    //     |Q(Q_B)| = r + 1 * r * q = r(q+1) = n / 3 <= n / 2!!
    //     Averaging over the 3 rotations i = 0, 1, 2:
    //     - Every core vertex u is in Q with prob 1/3 <= 1/2, and in N^+[Q] with prob 2/3 + 1/3 = 1 >= 1/2!!
    //     - Every partner l in L_u is in Q with prob 1/3 <= 1/2, and in N^+[Q] with prob 1/3 (from u in Q) + 1/3 (from l in Q) = 2/3 >= 1/2!!
    cout << "Analytic check of SL-B[I_r]+qpA for ANY base B satisfying StrongSim(B):\n";
    auto check_sl = [](const string& name, int b, const vector<pair<int,int>>& arcs, int r, int q,
                       const vector<pair<vector<int>, double>>& base_dist) {
        int core = b * r;
        int n = core * (q + 1);
        vector<vector<int>> out(n);
        for (auto [i, j] : arcs)
            for (int a = 0; a < r; ++a)
                for (int c = 0; c < r; ++c)
                    out[i * r + a].push_back(j * r + c);
        for (int i = 0; i < b; ++i)
            for (int a = 0; a < r; ++a) {
                int u = i * r + a;
                for (int t = 0; t < q; ++t) {
                    int l = core + u * q + t;
                    out[u].push_back(l);
                    for (int c = 0; c < r; ++c) if (c != a) out[l].push_back(i * r + c);
                }
            }
        vector<double> p_in(n, 0.0), p_cov(n, 0.0);
        double exp_sz = 0.0;
        for (auto& [QB, prob] : base_dist) {
            vector<int> in_QB(b, 0), cov_QB(b, 0);
            for (int i : QB) { in_QB[i] = 1; cov_QB[i] = 1; }
            for (auto [i, j] : arcs) if (in_QB[i]) cov_QB[j] = 1;
            vector<int> inQ(n, 0);
            for (int i = 0; i < b; ++i) {
                if (in_QB[i]) {
                    for (int a = 0; a < r; ++a) inQ[i * r + a] = 1;
                } else if (!cov_QB[i]) {
                    for (int a = 0; a < r; ++a) {
                        int u = i * r + a;
                        for (int t = 0; t < q; ++t) inQ[core + u * q + t] = 1;
                    }
                }
            }
            // Verify independent set and QK
            vector<int> d1(n, 0), d2(n, 0);
            int sz = 0;
            for (int u = 0; u < n; ++u) if (inQ[u]) {
                sz++; d1[u] = 1;
                for (int v : out[u]) {
                    assert(!inQ[v]);
                    d1[v] = 1;
                }
            }
            for (int u = 0; u < n; ++u) if (d1[u]) {
                d2[u] = 1;
                for (int v : out[u]) d2[v] = 1;
            }
            for (int u = 0; u < n; ++u) assert(d2[u]);
            exp_sz += prob * sz;
            for (int u = 0; u < n; ++u) {
                if (inQ[u]) p_in[u] += prob;
                if (d1[u]) p_cov[u] += prob;
            }
        }
        double max_pin = *max_element(p_in.begin(), p_in.end());
        double min_pcov = *min_element(p_cov.begin(), p_cov.end());
        cout << "  " << left << setw(24) << name << " n=" << setw(2) << n
             << " E|Q|/n=" << fixed << setprecision(4) << (exp_sz / n)
             << " max_Pr[v in Q]=" << max_pin
             << " min_Pr[v in N+[Q]]=" << min_pcov << "\n";
    };
    vector<pair<int,int>> c3_arcs = {{0,1},{1,2},{2,0}};
    vector<pair<vector<int>, double>> c3_dist = {{{0}, 1.0/3}, {{1}, 1.0/3}, {{2}, 1.0/3}};
    check_sl("SL-C3[I3]+2pA", 3, c3_arcs, 3, 2, c3_dist);
    check_sl("SL-C3[I3]+3pA", 3, c3_arcs, 3, 3, c3_dist);
    vector<pair<int,int>> t5_arcs;
    for (int i = 0; i < 5; ++i) { t5_arcs.push_back({i, (i+1)%5}); t5_arcs.push_back({i, (i+2)%5}); }
    vector<pair<vector<int>, double>> t5_dist;
    for (int i = 0; i < 5; ++i) t5_dist.push_back({{i}, 0.2});
    check_sl("SL-T5[I2]+2pA", 5, t5_arcs, 2, 2, t5_dist);
    check_sl("SL-T5[I3]+2pA", 5, t5_arcs, 3, 2, t5_dist);
    check_sl("SL-T5[I3]+3pA", 5, t5_arcs, 3, 3, t5_dist);
    vector<pair<int,int>> p7_arcs;
    for (int i = 0; i < 7; ++i) { p7_arcs.push_back({i, (i+1)%7}); p7_arcs.push_back({i, (i+2)%7}); p7_arcs.push_back({i, (i+4)%7}); }
    vector<pair<vector<int>, double>> p7_dist;
    for (int i = 0; i < 7; ++i) p7_dist.push_back({{i}, 1.0/7});
    check_sl("SL-P7[I2]+2pA", 7, p7_arcs, 2, 2, p7_dist);
}

int main() {
    test_forced_seed();
    test_large_sl_blowups();
    return 0;
}
