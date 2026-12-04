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

vector<uint64_t> enumerate_all_qks(const Digraph& D, int limit = 200000) {
    int n = D.n;
    uint64_t all_mask = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    vector<uint64_t> in2(n, 0);
    for (int v = 0; v < n; ++v) {
        uint64_t m = (1ULL << v) | D.in[v];
        uint64_t t = D.in[v];
        while (t) {
            int u = __builtin_ctzll(t);
            t &= t - 1;
            m |= D.in[u];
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
                    uint64_t ncand = c & ~(D.out[u] | D.in[u]);
                    uint64_t ncov1 = cov1 | (1ULL << u) | D.out[u];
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
                if (cnt < best_cnt) {
                    best_cnt = cnt;
                    best_v = v;
                    if (cnt == 1) break;
                }
            }
            uint64_t opts = in2[best_v] & cand;
            uint64_t rem_cand = cand;
            while (opts) {
                int u = __builtin_ctzll(opts);
                opts &= opts - 1;
                rem_cand &= ~(1ULL << u);
                uint64_t ncand = rem_cand & ~(D.out[u] | D.in[u]);
                uint64_t ncov1 = cov1 | (1ULL << u) | D.out[u];
                uint64_t ncov2 = cov2;
                uint64_t o = D.out[u];
                while (o) {
                    int w = __builtin_ctzll(o);
                    o &= o - 1;
                    ncov2 |= D.out[w];
                }
                dfs(Q | (1ULL << u), ncand, ncov1, ncov2);
            }
        };
    dfs(0, all_mask, 0, 0);
    return qks;
}

struct SimEval {
    int num_qks;
    double beta_sim;
    double beta_strong;
    LPResult sim_res;
    LPResult strong_res;
};

SimEval eval_sim(const Digraph& D, bool compute_strong = true) {
    auto qks = enumerate_all_qks(D);
    int n = D.n;
    int m = (int)qks.size();
    vector<vector<double>> cols_sim(m, vector<double>(n + 1, 0.0));
    vector<vector<double>> cols_strong;
    if (compute_strong) cols_strong.assign(m, vector<double>(2 * n, 0.0));

    for (int j = 0; j < m; ++j) {
        uint64_t Q = qks[j];
        int sz = __builtin_popcountll(Q);
        uint64_t np = Q;
        uint64_t t = Q;
        while (t) {
            int u = __builtin_ctzll(t);
            t &= t - 1;
            np |= D.out[u];
        }
        for (int v = 0; v < n; ++v) {
            cols_sim[j][v] = ((np >> v) & 1ULL) ? 1.0 : 0.0;
        }
        cols_sim[j][n] = 1.0 - (double)sz / (double)n;
        if (compute_strong) {
            for (int v = 0; v < n; ++v) {
                cols_strong[j][v] = cols_sim[j][v];
                cols_strong[j][n + v] = ((Q >> v) & 1ULL) ? 0.0 : 1.0;
            }
        }
    }
    SimEval ev;
    ev.num_qks = m;
    ev.sim_res = solve_game_lp(n + 1, cols_sim);
    ev.beta_sim = ev.sim_res.beta;
    if (compute_strong) {
        ev.strong_res = solve_game_lp(2 * n, cols_strong);
        ev.beta_strong = ev.strong_res.beta;
    } else {
        ev.beta_strong = -1.0;
    }
    return ev;
}

Digraph make_G_dig(int m, int q, bool cyclic_leaves = false) {
    Digraph D(m * (q + 1));
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < m; ++j) if (i != j) D.add_arc(i, j);
        for (int t = 0; t < q; ++t) {
            int l = m + i * q + t;
            D.add_arc(i, l);
            D.add_arc(l, cyclic_leaves ? ((i + 1) % m) : i);
        }
    }
    return D;
}

Digraph make_T5() {
    Digraph D(5);
    for (int i = 0; i < 5; ++i) {
        D.add_arc(i, (i + 1) % 5);
        D.add_arc(i, (i + 2) % 5);
    }
    return D;
}

Digraph make_P7() {
    Digraph D(7);
    for (int i = 0; i < 7; ++i) {
        D.add_arc(i, (i + 1) % 7);
        D.add_arc(i, (i + 2) % 7);
        D.add_arc(i, (i + 4) % 7);
    }
    return D;
}

Digraph make_C(int k) {
    Digraph D(k);
    for (int i = 0; i < k; ++i) D.add_arc(i, (i + 1) % k);
    return D;
}

Digraph make_H_ori(int q) {
    Digraph D(5 * (q + 1));
    for (int i = 0; i < 5; ++i) {
        D.add_arc(i, (i + 1) % 5);
        D.add_arc(i, (i + 2) % 5);
        for (int t = 0; t < q; ++t) {
            int l = 5 + i * q + t;
            D.add_arc(i, l);
            D.add_arc(l, (i + 1) % 5);
        }
    }
    return D;
}

Digraph make_blowup(const Digraph& B, const vector<int>& r) {
    int n = 0;
    vector<int> off(B.n);
    for (int i = 0; i < B.n; ++i) { off[i] = n; n += r[i]; }
    Digraph D(n);
    for (int i = 0; i < B.n; ++i) {
        for (int j = 0; j < B.n; ++j) {
            if ((B.out[i] >> j) & 1ULL) {
                for (int a = 0; a < r[i]; ++a)
                    for (int b = 0; b < r[j]; ++b)
                        D.add_arc(off[i] + a, off[j] + b);
            }
        }
    }
    return D;
}

Digraph make_SL_blowup(const Digraph& B, int r, int q) {
    int core = B.n * r;
    Digraph D(core * (q + 1));
    for (int i = 0; i < B.n; ++i) {
        for (int j = 0; j < B.n; ++j) {
            if ((B.out[i] >> j) & 1ULL) {
                for (int a = 0; a < r; ++a)
                    for (int b = 0; b < r; ++b)
                        D.add_arc(i * r + a, j * r + b);
            }
        }
    }
    for (int i = 0; i < B.n; ++i) {
        for (int a = 0; a < r; ++a) {
            int u = i * r + a;
            for (int t = 0; t < q; ++t) {
                int l = core + u * q + t;
                D.add_arc(u, l);
                for (int b = 0; b < r; ++b) if (b != a) D.add_arc(l, i * r + b);
            }
        }
    }
    return D;
}

void run_sa(int n, bool oriented, int trials, int steps, uint64_t seed, bool optimize_strong) {
    mt19937_64 rng(seed);
    double global_best = 1e9;
    Digraph best_D(n);
    int ce_count = 0;
    int total_eval = 0;

    auto random_sf_snkf = [&]() {
        Digraph D(n);
        vector<int> perm(n);
        iota(perm.begin(), perm.end(), 0);
        shuffle(perm.begin(), perm.end(), rng);
        for (int i = 0; i < n; ++i) D.add_arc(perm[i], perm[(i + 1) % n]);
        double p = uniform_real_distribution<double>(0.15, 0.55)(rng);
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                if (oriented) {
                    if (((D.out[i] >> j) & 1ULL) || ((D.out[j] >> i) & 1ULL)) continue;
                    if (uniform_real_distribution<double>(0, 1)(rng) < p) {
                        if (rng() & 1) D.add_arc(i, j);
                        else D.add_arc(j, i);
                    }
                } else {
                    if (!((D.out[i] >> j) & 1ULL) && uniform_real_distribution<double>(0, 1)(rng) < p)
                        D.add_arc(i, j);
                    if (!((D.out[j] >> i) & 1ULL) && uniform_real_distribution<double>(0, 1)(rng) < p)
                        D.add_arc(j, i);
                }
            }
        }
        return D;
    };

    for (int tr = 0; tr < trials; ++tr) {
        Digraph D = random_sf_snkf();
        auto ev = eval_sim(D, optimize_strong);
        double cur = optimize_strong ? ev.beta_strong : ev.beta_sim;
        total_eval++;
        if (cur < global_best) { global_best = cur; best_D = D; }
        if (cur < 0.5 - 1e-7) ce_count++;

        for (int st = 0; st < steps; ++st) {
            double temp = 0.03 * pow(0.01, (double)st / steps);
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            Digraph D2 = D;
            bool has_uv = (D2.out[u] >> v) & 1ULL;
            bool has_vu = (D2.out[v] >> u) & 1ULL;
            if (oriented) {
                int act = rng() % 3;
                if (has_uv) {
                    if (act == 0) {
                        D2.out[u] ^= (1ULL << v); D2.in[v] ^= (1ULL << u);
                        D2.add_arc(v, u);
                    } else {
                        D2.out[u] ^= (1ULL << v); D2.in[v] ^= (1ULL << u);
                    }
                } else if (has_vu) {
                    if (act == 0) {
                        D2.out[v] ^= (1ULL << u); D2.in[u] ^= (1ULL << v);
                        D2.add_arc(u, v);
                    } else {
                        D2.out[v] ^= (1ULL << u); D2.in[u] ^= (1ULL << v);
                    }
                } else {
                    D2.add_arc(u, v);
                }
            } else {
                if (has_uv) {
                    D2.out[u] ^= (1ULL << v); D2.in[v] ^= (1ULL << u);
                } else {
                    D2.add_arc(u, v);
                }
            }
            if (!D2.is_source_free() || !D2.is_sink_free()) continue;
            auto ev2 = eval_sim(D2, optimize_strong);
            double nxt = optimize_strong ? ev2.beta_strong : ev2.beta_sim;
            total_eval++;
            if (nxt < 0.5 - 1e-7) ce_count++;
            if (nxt < global_best) {
                global_best = nxt;
                best_D = D2;
            }
            if (nxt <= cur || uniform_real_distribution<double>(0, 1)(rng) < exp((cur - nxt) / temp)) {
                D = D2;
                cur = nxt;
            }
        }
    }
    cout << "[SA " << (optimize_strong ? "StrongSim" : "Sim")
         << " n=" << n << (oriented ? " ori" : " dig")
         << "] evals=" << total_eval << " CEs=" << ce_count
         << " min_beta=" << fixed << setprecision(6) << global_best
         << " SC=" << best_D.is_strongly_connected() << "\n" << flush;
    if (global_best < 0.58) {
        auto ev = eval_sim(best_D, true);
        cout << "  EXTREMAL: beta_sim=" << ev.beta_sim << " beta_strong=" << ev.beta_strong
             << " qks=" << ev.num_qks << " arcs:";
        for (int u = 0; u < n; ++u)
            for (int v = 0; v < n; ++v)
                if ((best_D.out[u] >> v) & 1ULL) cout << " " << u << "->" << v;
        cout << "\n" << flush;
    }
}

int main() {
    cout << "=== PART 1: EXACT LP ON HARD BLOWUP ZOO ===\n";
    vector<pair<string, Digraph>> zoo;
    zoo.push_back({"G_{3,2}^{dig} (bidir leaves, n=9)", make_G_dig(3, 2, false)});
    zoo.push_back({"G_{3,2}^{dig} (cyclic leaves, n=9)", make_G_dig(3, 2, true)});
    zoo.push_back({"G_{3,3}^{dig} (bidir leaves, n=12)", make_G_dig(3, 3, false)});
    zoo.push_back({"G_{4,2}^{dig} (bidir leaves, n=12)", make_G_dig(4, 2, false)});
    zoo.push_back({"G_{4,3}^{dig} (bidir leaves, n=16)", make_G_dig(4, 3, false)});
    zoo.push_back({"H_2^{ori} = T_5+2p (n=15)", make_H_ori(2)});
    zoo.push_back({"H_3^{ori} = T_5+3p (n=20)", make_H_ori(3)});
    zoo.push_back({"SL-C3[I_2]+2pA (n=18)", make_SL_blowup(make_C(3), 2, 2)});
    zoo.push_back({"P_7 (n=7)", make_P7()});
    zoo.push_back({"P_7[I_2] (n=14)", make_blowup(make_P7(), vector<int>(7, 2))});
    zoo.push_back({"P_7[1,1,1,1,1,1,5] (n=11)", make_blowup(make_P7(), {1,1,1,1,1,1,5})});
    zoo.push_back({"C_5[I_2] (n=10)", make_blowup(make_C(5), vector<int>(5, 2))});
    zoo.push_back({"C_5[I_3] (n=15)", make_blowup(make_C(5), vector<int>(5, 3))});
    zoo.push_back({"C_5[1,1,1,1,5] (n=9)", make_blowup(make_C(5), {1,1,1,1,5})});
    zoo.push_back({"T_5[I_2] (n=10)", make_blowup(make_T5(), vector<int>(5, 2))});
    zoo.push_back({"T_5[1,1,1,1,5] (n=9)", make_blowup(make_T5(), {1,1,1,1,5})});

    for (auto& [name, D] : zoo) {
        auto ev = eval_sim(D, true);
        cout << left << setw(38) << name
             << " | n=" << setw(2) << D.n
             << " qks=" << setw(6) << ev.num_qks
             << " beta_sim=" << fixed << setprecision(6) << ev.beta_sim
             << " beta_strong=" << ev.beta_strong
             << " (ok=" << ev.sim_res.ok << "," << ev.strong_res.ok << ")\n" << flush;
    }

    cout << "\n=== PART 2: SIMULATED ANNEALING FOR Sim(D) ===\n";
    for (int n = 6; n <= 11; ++n) {
        run_sa(n, true, 12, 300, 1000 + n, false);
        run_sa(n, false, 12, 300, 2000 + n, false);
    }
    cout << "\n=== PART 3: SIMULATED ANNEALING FOR StrongSim(D) ===\n";
    for (int n = 6; n <= 10; ++n) {
        run_sa(n, true, 12, 250, 3000 + n, true);
        run_sa(n, false, 12, 250, 4000 + n, true);
    }
    return 0;
}
