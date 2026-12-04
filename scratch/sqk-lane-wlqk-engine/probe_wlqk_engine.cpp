#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> adj;
    vector<uint32_t> in_adj;
    vector<uint32_t> undir;
    vector<uint32_t> out2;

    Digraph(int n_ = 0) : n(n_), adj(n_, 0), in_adj(n_, 0), undir(n_, 0), out2(n_, 0) {}

    void compute_aux() {
        in_adj.assign(n, 0);
        undir.assign(n, 0);
        out2.assign(n, 0);
        for (int u = 0; u < n; ++u) {
            uint32_t a = adj[u];
            while (a) {
                int v = __builtin_ctz(a);
                in_adj[v] |= (1u << u);
                undir[u] |= (1u << v);
                undir[v] |= (1u << u);
                a &= a - 1;
            }
        }
        for (int u = 0; u < n; ++u) {
            uint32_t m = (1u << u) | adj[u];
            uint32_t a = adj[u];
            while (a) {
                int v = __builtin_ctz(a);
                m |= adj[v];
                a &= a - 1;
            }
            out2[u] = m;
        }
    }

    bool is_source_free() const {
        for (int u = 0; u < n; ++u) if (in_adj[u] == 0) return false;
        return true;
    }

    bool is_indom_free() const {
        for (int u = 0; u < n; ++u) {
            uint32_t a = adj[u];
            while (a) {
                int v = __builtin_ctz(a);
                if ((in_adj[u] & ~in_adj[v]) == 0) return false;
                a &= a - 1;
            }
        }
        return true;
    }

    int alpha() const {
        int best = 0;
        auto dfs = [&](auto&& self, int v, int sz, uint32_t forbid) -> void {
            if (sz > best) best = sz;
            if (sz + (n - v) <= best) return;
            if (v == n) return;
            if (!((forbid >> v) & 1u)) {
                self(self, v + 1, sz + 1, forbid | undir[v] | (1u << v));
            }
            self(self, v + 1, sz, forbid);
        };
        dfs(dfs, 0, 0, 0);
        return best;
    }

    vector<uint32_t> find_qks(int limit = 2000) const {
        uint32_t full = (1u << n) - 1u;
        vector<uint32_t> qks;
        auto dfs = [&](auto&& self, int v, uint32_t mask, uint32_t forbid, uint32_t cov2) -> void {
            if ((int)qks.size() >= limit) return;
            if (v == n) {
                if (cov2 == full) qks.push_back(mask);
                return;
            }
            if (!((forbid >> v) & 1u)) {
                self(self, v + 1, mask | (1u << v), forbid | undir[v] | (1u << v), cov2 | out2[v]);
            }
            self(self, v + 1, mask, forbid, cov2);
        };
        dfs(dfs, 0, 0, 0, 0);
        return qks;
    }

    uint32_t closed_out(uint32_t q) const {
        uint32_t res = q;
        uint32_t m = q;
        while (m) {
            int u = __builtin_ctz(m);
            res |= adj[u];
            m &= m - 1;
        }
        return res;
    }
};

struct GameSol {
    double val;
    vector<double> x;
    vector<double> y;
};

GameSol solve_game_simplex(const vector<vector<double>>& M) {
    int m = (int)M.size();
    int k = (int)M[0].size();
    double mn = M[0][0];
    for (int i = 0; i < m; ++i)
        for (int j = 0; j < k; ++j)
            if (M[i][j] < mn) mn = M[i][j];
    double shift = (mn <= 0.0) ? (1.0 - mn) : 0.0;

    int ncols = k + m + 1;
    vector<vector<double>> T(m + 1, vector<double>(ncols, 0.0));
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < k; ++j) T[i][j] = M[i][j] + shift;
        T[i][k + i] = 1.0;
        T[i][k + m] = 1.0;
    }
    for (int j = 0; j < k; ++j) T[m][j] = -1.0;
    vector<int> basis(m);
    for (int i = 0; i < m; ++i) basis[i] = k + i;

    const double EPS = 1e-11;
    int max_iter = 20000;
    for (int iter = 0; iter < max_iter; ++iter) {
        int enter = -1;
        double best_rc = -EPS;
        for (int col = 0; col < k + m; ++col) {
            if (T[m][col] < best_rc) {
                best_rc = T[m][col];
                enter = col;
            }
        }
        if (enter == -1) break;
        int leave = -1;
        double best_ratio = 1e100;
        for (int i = 0; i < m; ++i) {
            if (T[i][enter] > EPS) {
                double r = T[i][k + m] / T[i][enter];
                if (r < best_ratio - 1e-13 || (fabs(r - best_ratio) <= 1e-13 && basis[i] < basis[leave])) {
                    best_ratio = r;
                    leave = i;
                }
            }
        }
        if (leave == -1) break;
        double piv = T[leave][enter];
        for (int col = 0; col < ncols; ++col) T[leave][col] /= piv;
        for (int i = 0; i <= m; ++i) {
            if (i != leave && fabs(T[i][enter]) > 1e-15) {
                double fac = T[i][enter];
                for (int col = 0; col < ncols; ++col) T[i][col] -= fac * T[leave][col];
            }
        }
        basis[leave] = enter;
    }

    double opt_z = T[m][k + m];
    double v_shifted = 1.0 / opt_z;
    GameSol sol;
    sol.val = v_shifted - shift;
    sol.y.assign(k, 0.0);
    for (int i = 0; i < m; ++i) {
        if (basis[i] < k) sol.y[basis[i]] = max(0.0, T[i][k + m] * v_shifted);
    }
    sol.x.assign(m, 0.0);
    for (int i = 0; i < m; ++i) {
        sol.x[i] = max(0.0, T[m][k + i] * v_shifted);
    }
    return sol;
}

GameSol solve_wlqk(const Digraph& G, vector<uint32_t>& qks_out) {
    qks_out = G.find_qks(500);
    int m = (int)qks_out.size();
    vector<vector<double>> M(m, vector<double>(G.n, 0.0));
    for (int i = 0; i < m; ++i) {
        uint32_t cov = G.closed_out(qks_out[i]);
        for (int v = 0; v < G.n; ++v) {
            if ((cov >> v) & 1u) M[i][v] = 1.0;
        }
    }
    return solve_game_simplex(M);
}

void test_g1_counterexamples() {
    cout << "=== 1. Hunting G1 counterexamples (n=5..8) ===\n";
    mt19937 rng(12345);
    int found_any = 0;
    int found_pure_dom = 0;
    for (int n = 5; n <= 8 && found_any < 5; ++n) {
        for (int trial = 0; trial < 3000 && found_any < 5; ++trial) {
            Digraph G(n);
            double p = uniform_real_distribution<double>(0.35, 0.85)(rng);
            for (int u = 0; u < n; ++u) {
                for (int v = u + 1; v < n; ++v) {
                    if (uniform_real_distribution<double>(0, 1)(rng) < p) {
                        if (rng() & 1) G.adj[u] |= (1u << v);
                        else G.adj[v] |= (1u << u);
                    }
                }
            }
            G.compute_aux();
            if (!G.is_source_free() || !G.is_indom_free()) continue;
            auto qks = G.find_qks(100);
            int m = (int)qks.size();
            if (m == 0 || m > 60) continue;
            vector<uint32_t> covs(m);
            for (int i = 0; i < m; ++i) covs[i] = G.closed_out(qks[i]);

            int bad_pure = -1;
            for (int i = 0; i < m; ++i) {
                bool dominated_by_other = false;
                for (int j = 0; j < m; ++j) {
                    if (i == j) continue;
                    if ((qks[i] & ~covs[j]) == 0) {
                        dominated_by_other = true;
                        break;
                    }
                }
                if (!dominated_by_other && covs[i] != ((1u << n) - 1u)) {
                    bad_pure = i;
                    break;
                }
            }
            if (bad_pure != -1) {
                found_pure_dom++;
                vector<vector<double>> A(m, vector<double>(m, 0.0));
                for (int i = 0; i < m; ++i) {
                    for (int j = 0; j < m; ++j) {
                        if (i == j) continue;
                        int f12 = ((qks[j] & ~covs[i]) == 0) ? 1 : 0;
                        int f21 = ((qks[i] & ~covs[j]) == 0) ? 1 : 0;
                        A[i][j] = (double)(f12 - f21);
                    }
                }
                auto sol = solve_game_simplex(A);
                double mc = 1.0;
                for (int v = 0; v < n; ++v) {
                    double c = 0.0;
                    for (int i = 0; i < m; ++i) if ((covs[i] >> v) & 1u) c += sol.x[i];
                    mc = min(mc, c);
                }
                if (found_any < 5) {
                    found_any++;
                    cout << "  G1 PURE-OPT FAIL at n=" << n << " |Q|=" << m
                         << " (pure Q_" << bad_pure << " has cov_pop=" << __builtin_popcount(covs[bad_pure])
                         << "/" << n << ", simplex_min_cov=" << fixed << setprecision(4) << mc << ") adj=[";
                    for (int u = 0; u < n; ++u) cout << G.adj[u] << (u + 1 < n ? "," : "");
                    cout << "]\n";
                }
            }
        }
    }
    cout << "  Total G1 pure-opt fails found: " << found_pure_dom << "\n";
}

void test_alpha3_and_general_sa() {
    cout << "\n=== 2. SA Minimizing val_WLQK on alpha<=3 and General Digraphs ===\n";
    mt19937 rng(2026);

    auto run_sa = [&](const string& label, int n, int max_alpha, bool allow_digons, int restarts, int steps) {
        double global_min = 1.0;
        Digraph bestG(n);
        int evals = 0;
        double min_non_tourn = 1.0;
        Digraph bestNonTourn(n);

        for (int r = 0; r < restarts; ++r) {
            Digraph G(n);
            for (int u = 0; u < n; ++u) {
                for (int v = u + 1; v < n; ++v) {
                    if (rng() % 100 < (max_alpha <= 3 ? 82 : 65)) {
                        if (allow_digons && (rng() % 10 == 0)) {
                            G.adj[u] |= (1u << v);
                            G.adj[v] |= (1u << u);
                        } else if (rng() & 1) G.adj[u] |= (1u << v);
                        else G.adj[v] |= (1u << u);
                    }
                }
            }
            G.compute_aux();
            if (max_alpha > 0 && G.alpha() > max_alpha) {
                while (G.alpha() > max_alpha) {
                    int u = rng() % n, v = rng() % n;
                    if (u != v && !((G.undir[u] >> v) & 1u)) {
                        G.adj[u] |= (1u << v);
                        G.compute_aux();
                    }
                }
            }
            vector<uint32_t> qks;
            auto cur_sol = solve_wlqk(G, qks);
            double cur_val = cur_sol.val;

            for (int s = 0; s < steps; ++s) {
                Digraph cand = G;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                int op = rng() % (allow_digons ? 4 : 3);
                if (op == 0) {
                    cand.adj[u] ^= (1u << v);
                    if (!allow_digons && ((cand.adj[u] >> v) & 1u)) cand.adj[v] &= ~(1u << u);
                } else if (op == 1) {
                    bool uv = (cand.adj[u] >> v) & 1u;
                    bool vu = (cand.adj[v] >> u) & 1u;
                    cand.adj[u] = (cand.adj[u] & ~(1u << v)) | (vu ? (1u << v) : 0u);
                    cand.adj[v] = (cand.adj[v] & ~(1u << u)) | (uv ? (1u << u) : 0u);
                } else if (op == 2) {
                    cand.adj[u] &= ~(1u << v);
                    cand.adj[v] &= ~(1u << u);
                } else {
                    cand.adj[u] |= (1u << v);
                    cand.adj[v] |= (1u << u);
                }
                cand.compute_aux();
                if (max_alpha > 0 && cand.alpha() > max_alpha) continue;
                auto cand_qks = cand.find_qks(300);
                if (cand_qks.empty() || (int)cand_qks.size() >= 300) continue;
                int m = (int)cand_qks.size();
                vector<vector<double>> M(m, vector<double>(n, 0.0));
                for (int i = 0; i < m; ++i) {
                    uint32_t cov = cand.closed_out(cand_qks[i]);
                    for (int w = 0; w < n; ++w) if ((cov >> w) & 1u) M[i][w] = 1.0;
                }
                auto sol = solve_game_simplex(M);
                evals++;

                double temp = 0.08 * pow(0.01, (double)s / steps);
                if (sol.val < cur_val || uniform_real_distribution<double>(0, 1)(rng) < exp((cur_val - sol.val) / temp)) {
                    G = cand;
                    cur_val = sol.val;
                }
                if (sol.val < global_min) {
                    global_min = sol.val;
                    bestG = cand;
                }
                if (cand.alpha() >= 2 && sol.val < min_non_tourn) {
                    min_non_tourn = sol.val;
                    bestNonTourn = cand;
                }
            }
        }
        cout << "  [" << label << "] n=" << n << " evals=" << evals
             << " min_val=" << fixed << setprecision(5) << global_min
             << " (alpha=" << bestG.alpha() << ")"
             << " | min_non_tourn=" << min_non_tourn << " (alpha=" << bestNonTourn.alpha() << ") adj=[";
        for (int u = 0; u < n; ++u) cout << bestNonTourn.adj[u] << (u + 1 < n ? "," : "");
        cout << "]\n";
    };

    run_sa("alpha<=3_n8", 8, 3, false, 15, 250);
    run_sa("alpha<=3_n9", 9, 3, false, 15, 250);
    run_sa("alpha<=3_n10", 10, 3, false, 12, 200);
    run_sa("alpha<=3_digon_n9", 9, 3, true, 12, 200);
    run_sa("general_n8", 8, 0, false, 15, 250);
    run_sa("general_n10", 10, 0, false, 12, 200);
}

int main() {
    test_g1_counterexamples();
    test_alpha3_and_general_sa();
    return 0;
}
