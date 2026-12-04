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
    void toggle_arc(int u, int v) {
        if (u == v) return;
        out[u] ^= (1ULL << v);
        in[v] ^= (1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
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
                while (f) { int u = __builtin_ctzll(f); f &= f - 1; nxt |= adj[u]; }
                frontier = nxt & ~vis;
                vis |= frontier;
            }
            return vis == ((n == 64) ? ~0ULL : ((1ULL << n) - 1ULL));
        };
        return bfs(out) && bfs(in);
    }
};

vector<uint64_t> enumerate_forced_seed_qks(const Digraph& C, uint64_t A1, int limit = 80000) {
    int n = C.n;
    uint64_t all_mask = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    uint64_t cov1_init = A1;
    uint64_t cov2_init = 0;
    uint64_t t = A1;
    while (t) { int u = __builtin_ctzll(t); t &= t - 1; cov2_init |= C.out[u]; }
    uint64_t allowed = all_mask & ~A1;
    vector<uint64_t> in2(n, 0);
    for (int v = 0; v < n; ++v) {
        uint64_t m = (1ULL << v) | C.in[v];
        uint64_t s = C.in[v];
        while (s) { int u = __builtin_ctzll(s); s &= s - 1; m |= C.in[u]; }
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
                while (o) { int w = __builtin_ctzll(o); o &= o - 1; ncov2 |= C.out[w]; }
                dfs(Q | (1ULL << u), ncand, ncov1, ncov2);
            }
        };
    dfs(0, allowed, cov1_init, cov2_init);
    return qks;
}

LPResult eval_lp(const Digraph& D, uint64_t A1, bool strong) {
    auto qks = enumerate_forced_seed_qks(D, A1, 50000);
    int n = D.n, m = (int)qks.size();
    if (m == 0) return {};
    int R = strong ? (2 * n) : (n + 1);
    vector<vector<double>> cols(m, vector<double>(R, 0.0));
    for (int j = 0; j < m; ++j) {
        uint64_t Q = qks[j];
        int sz = __builtin_popcountll(Q);
        uint64_t np = A1 | Q;
        uint64_t t = Q;
        while (t) { int u = __builtin_ctzll(t); t &= t - 1; np |= D.out[u]; }
        for (int v = 0; v < n; ++v) {
            cols[j][v] = ((np >> v) & 1ULL) ? 1.0 : 0.0;
            if (strong) cols[j][n + v] = ((Q >> v) & 1ULL) ? 0.0 : 1.0;
        }
        if (!strong) cols[j][n] = 1.0 - (double)sz / (double)n;
    }
    return solve_game_lp(R, cols);
}

void print_graph(const Digraph& D) {
    for (int u = 0; u < D.n; ++u)
        for (int v = 0; v < D.n; ++v)
            if (D.has_arc(u, v)) cout << " " << u << "->" << v;
}

void sa_forced_seed(int n, bool ori, bool strong, int trials, int steps, uint64_t seed) {
    mt19937_64 rng(seed);
    double best = 1e9;
    Digraph bestD(n);
    uint64_t bestA1 = 0;
    int ces = 0, evals = 0;
    uint64_t all_mask = (1ULL << n) - 1ULL;

    for (int tr = 0; tr < trials; ++tr) {
        Digraph D(n);
        for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
        double p = uniform_real_distribution<double>(0.05, 0.45)(rng);
        for (int i = 0; i < n; ++i) for (int j = 0; j < n; ++j) if (i != j) {
            if (ori && (D.has_arc(i, j) || D.has_arc(j, i))) continue;
            if (uniform_real_distribution<double>(0, 1)(rng) < p) D.add_arc(i, j);
        }
        uint64_t A1 = 1ULL << (rng() % n);
        auto r = eval_lp(D, A1, strong);
        double cur = r.ok ? r.beta : 1.0;
        evals++;
        if (cur < best) { best = cur; bestD = D; bestA1 = A1; }
        if (cur < 0.5 - 1e-7) ces++;

        for (int st = 0; st < steps; ++st) {
            double temp = 0.04 * pow(0.01, (double)st / steps);
            Digraph D2 = D;
            uint64_t A2 = A1;
            if (rng() % 4 == 0) {
                int v = rng() % n;
                A2 ^= (1ULL << v);
                if (A2 == 0 || A2 == all_mask) continue;
            } else {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if (ori) {
                    if (D2.has_arc(u, v)) {
                        D2.toggle_arc(u, v);
                        if (rng() & 1) D2.add_arc(v, u);
                    } else if (D2.has_arc(v, u)) {
                        D2.toggle_arc(v, u);
                        if (rng() & 1) D2.add_arc(u, v);
                    } else {
                        D2.add_arc(u, v);
                    }
                } else {
                    D2.toggle_arc(u, v);
                }
                if (!D2.is_strongly_connected()) continue;
            }
            auto r2 = eval_lp(D2, A2, strong);
            if (!r2.ok) continue;
            double nxt = r2.beta;
            evals++;
            if (nxt < 0.5 - 1e-7) ces++;
            if (nxt < best) { best = nxt; bestD = D2; bestA1 = A2; }
            if (nxt <= cur || uniform_real_distribution<double>(0, 1)(rng) < exp((cur - nxt) / temp)) {
                D = D2; A1 = A2; cur = nxt;
            }
        }
    }
    cout << "[ForcedSeed-SA " << (strong ? "StrongSim" : "Sim")
         << " n=" << n << (ori ? " ori" : " dig")
         << "] evals=" << evals << " CEs=" << ces
         << " min_beta=" << fixed << setprecision(6) << best << "\n" << flush;
    if (best < 0.5001) {
        cout << "  WITNESS (A1=" << bestA1 << "):";
        print_graph(bestD);
        cout << "\n" << flush;
    }
}

void sa_sim_deep(int n, bool ori, bool strong, int trials, int steps, uint64_t seed) {
    mt19937_64 rng(seed);
    double best = 1e9;
    Digraph bestD(n);
    int ces = 0, evals = 0;

    for (int tr = 0; tr < trials; ++tr) {
        Digraph D(n);
        // Vary starting topologies: sparse cycle, dense random, leaf-hub, multipartite
        int mode = tr % 4;
        if (mode == 0) {
            for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
            double p = uniform_real_distribution<double>(0.1, 0.45)(rng);
            for (int i = 0; i < n; ++i) for (int j = 0; j < n; ++j) if (i != j) {
                if (ori && (D.has_arc(i, j) || D.has_arc(j, i))) continue;
                if (uniform_real_distribution<double>(0, 1)(rng) < p) D.add_arc(i, j);
            }
        } else if (mode == 1) {
            // Dense tournament / semicomplete perturbation
            for (int i = 0; i < n; ++i) for (int j = i + 1; j < n; ++j) {
                if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                if (!ori && (rng() % 4 == 0)) {
                    if (D.has_arc(i, j)) D.add_arc(j, i); else D.add_arc(i, j);
                }
            }
            for (int i = 0; i < n; ++i) {
                if (D.in[i] == 0) D.add_arc((i + 1) % n, i);
                if (D.out[i] == 0) D.add_arc(i, (i + 1) % n);
            }
        } else if (mode == 2) {
            // Core + leaf-partners (delta^+ = 1)
            int core = max(3, n / 2);
            for (int i = 0; i < core; ++i) {
                D.add_arc(i, (i + 1) % core);
                if (core >= 5) D.add_arc(i, (i + 2) % core);
            }
            for (int l = core; l < n; ++l) {
                int h = (l - core) % core;
                D.add_arc(h, l);
                D.add_arc(l, (h + 1) % core);
            }
        } else {
            // Unbalanced 5-partite or 6-partite oriented/digon
            int k = min(6, max(4, n - 2));
            vector<int> col(n);
            for (int i = 0; i < n; ++i) col[i] = i % k;
            for (int i = 0; i < n; ++i) for (int j = 0; j < n; ++j) {
                if (col[i] == col[j]) continue;
                int diff = (col[j] - col[i] + k) % k;
                if (diff == 1 || diff == 2) {
                    if (uniform_real_distribution<double>(0, 1)(rng) < 0.75) D.add_arc(i, j);
                }
            }
            for (int i = 0; i < n; ++i) {
                if (D.in[i] == 0) D.add_arc((i + n - 1) % n, i);
                if (D.out[i] == 0) D.add_arc(i, (i + 1) % n);
            }
        }
        if (!D.is_source_free() || !D.is_sink_free()) continue;
        auto r = eval_lp(D, 0, strong);
        if (!r.ok) continue;
        double cur = r.beta;
        evals++;
        if (cur < best) { best = cur; bestD = D; }
        if (cur < 0.5 - 1e-7) ces++;

        for (int st = 0; st < steps; ++st) {
            double temp = 0.03 * pow(0.005, (double)st / steps);
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            Digraph D2 = D;
            if (ori) {
                if (D2.has_arc(u, v)) {
                    D2.toggle_arc(u, v);
                    if (rng() & 1) D2.add_arc(v, u);
                } else if (D2.has_arc(v, u)) {
                    D2.toggle_arc(v, u);
                    if (rng() & 1) D2.add_arc(u, v);
                } else {
                    D2.add_arc(u, v);
                }
            } else {
                D2.toggle_arc(u, v);
            }
            if (!D2.is_source_free() || !D2.is_sink_free()) continue;
            auto r2 = eval_lp(D2, 0, strong);
            if (!r2.ok) continue;
            double nxt = r2.beta;
            evals++;
            if (nxt < 0.5 - 1e-7) ces++;
            if (nxt < best) { best = nxt; bestD = D2; }
            if (nxt <= cur || uniform_real_distribution<double>(0, 1)(rng) < exp((cur - nxt) / temp)) {
                D = D2; cur = nxt;
            }
        }
    }
    cout << "[DeepSA " << (strong ? "StrongSim" : "Sim")
         << " n=" << n << (ori ? " ori" : " dig")
         << "] evals=" << evals << " CEs=" << ces
         << " min_beta=" << fixed << setprecision(6) << best
         << " SC=" << bestD.is_strongly_connected() << "\n" << flush;
    if (best < 0.575) {
        auto rs = eval_lp(bestD, 0, false);
        auto rst = eval_lp(bestD, 0, true);
        cout << "  EXTREMAL: beta_sim=" << rs.beta << " beta_strong=" << rst.beta << " arcs:";
        print_graph(bestD);
        cout << "\n  dual_sim:";
        for (double w : rs.dual_w) cout << " " << fixed << setprecision(4) << w;
        cout << "\n" << flush;
    }
}

int main() {
    cout << "=== PART A: ADVERSARIAL SA FOR FORCED-SEED Sim(C, A1) & StrongSim(C, A1) ===\n";
    for (int n = 4; n <= 9; ++n) {
        sa_forced_seed(n, true, false, 16, 250, 100 + n);
        sa_forced_seed(n, false, false, 16, 250, 200 + n);
        sa_forced_seed(n, true, true, 16, 250, 300 + n);
        sa_forced_seed(n, false, true, 16, 250, 400 + n);
    }

    cout << "\n=== PART B: DEEP ADVERSARIAL SA FOR Sim(D) ON SINK-FREE CORES (n=7..13) ===\n";
    for (int n = 7; n <= 13; ++n) {
        int tr = (n <= 11) ? 20 : 12;
        int st = (n <= 11) ? 400 : 250;
        sa_sim_deep(n, true, false, tr, st, 500 + n);
        sa_sim_deep(n, false, false, tr, st, 600 + n);
    }

    cout << "\n=== PART C: DEEP ADVERSARIAL SA FOR StrongSim(D) ON SINK-FREE CORES (n=7..11) ===\n";
    for (int n = 7; n <= 11; ++n) {
        sa_sim_deep(n, true, true, 16, 300, 700 + n);
        sa_sim_deep(n, false, true, 16, 300, 800 + n);
    }
    return 0;
}
