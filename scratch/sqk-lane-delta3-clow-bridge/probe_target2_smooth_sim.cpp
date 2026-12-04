#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    int d_out(int u) const { return __builtin_popcount(out[u]); }
    int d_in(int u) const { return __builtin_popcount(in[u]); }
};

struct QK {
    uint32_t qmask;
    uint32_t np_mask;
    int sz;
};

vector<QK> enumerate_qks(const Digraph& g, int max_qks = 6000) {
    int n = g.n;
    uint32_t all = (1u << n) - 1u;
    vector<uint32_t> n2(n, 0), adj(n, 0);
    for (int v = 0; v < n; ++v) {
        uint32_t np = g.out[v] | (1u << v);
        uint32_t reach2 = np;
        uint32_t m = g.out[v];
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            reach2 |= g.out[u];
        }
        n2[v] = reach2;
        adj[v] = g.out[v] | g.in[v] | (1u << v);
    }
    // Suffix union of n2 for pruning
    vector<uint32_t> suf_n2(n + 1, 0);
    for (int v = n - 1; v >= 0; --v) suf_n2[v] = suf_n2[v + 1] | n2[v];

    vector<QK> res;
    function<void(uint32_t, uint32_t, uint32_t, uint32_t, int)> dfs =
        [&](uint32_t qmask, uint32_t forbidden, uint32_t cov2, uint32_t np_mask, int start_v) {
        if ((int)res.size() >= max_qks) return;
        if (cov2 == all) res.push_back({qmask, np_mask, __builtin_popcount(qmask)});
        if ((cov2 | suf_n2[start_v]) != all) return;
        for (int v = start_v; v < n; ++v) {
            if ((forbidden >> v) & 1u) continue;
            dfs(qmask | (1u << v), forbidden | adj[v],
                cov2 | n2[v], np_mask | g.out[v] | (1u << v), v + 1);
        }
    };
    dfs(0, 0, 0, 0, 0);
    return res;
}

// Smooth margin LP:
// Let x = t + 0.5 >= 0 (so t = x - 0.5 in [-0.5, 0.5]).
// Minimize x >= 0 subject to:
//   sum_j lambda_j = 1
//   sum_j (|Q_j|/n) lambda_j - x <= 0         (i.e., E[|Q|/n] <= 1/2 + t)
//   sum_{j: u in N^+[Q_j]} lambda_j + x >= 1  (i.e., Pr[u in N^+[Q]] >= 1/2 - t)
// Wait: check!
//   x = 0.5 <=> t = 0: E[|Q|/n] <= 0.5 AND Pr[u in N^+[Q]] >= 0.5!
//   x < 0.5 <=> t < 0: strictly feasible with margin 0.5 - x!
//   x > 0.5 <=> t > 0: INFEASIBLE (counterexample to Sim(D')!)!
// Wait: shift x = t + 1.0 >= 0 so even t = -0.5 has x = 0.5 > 0!
//   E[|Q|/n] <= 1/2 + (x - 1) = x - 0.5  =>  sum (|Q_j|/n) lambda_j - x + s_f = -0.5  =>  x - sum (|Q_j|/n) lambda_j - s_f = 0.5
//   Pr[u in N^+[Q]] >= 1/2 - (x - 1) = 1.5 - x  =>  sum_{u in N^+[Q_j]} lambda_j + x - s_u = 1.5
double solve_sim_margin(int n, const vector<QK>& qks) {
    int K = (int)qks.size();
    if (K == 0) return 1.0;
    int m = n + 2;
    int nv = K + 2 + n; // 0..K-1: lambda, K: x (= t+1), K+1: s_f, K+2..K+1+n: s_u
    int total_vars = nv + m;
    vector<vector<double>> T(m + 1, vector<double>(total_vars + 1, 0.0));
    // Row 0: sum lambda_j = 1
    for (int j = 0; j < K; ++j) T[0][j] = 1.0;
    T[0][total_vars] = 1.0;
    // Row 1: x - sum (|Q_j|/n) lambda_j - s_f = 0.5
    for (int j = 0; j < K; ++j) T[1][j] = -(double)qks[j].sz / n;
    T[1][K] = 1.0;
    T[1][K + 1] = -1.0;
    T[1][total_vars] = 0.5;
    // Rows 2..n+1: sum_{u in N^+[Q_j]} lambda_j + x - s_u = 1.5
    for (int u = 0; u < n; ++u) {
        for (int j = 0; j < K; ++j) {
            if ((qks[j].np_mask >> u) & 1u) T[2 + u][j] = 1.0;
        }
        T[2 + u][K] = 1.0;
        T[2 + u][K + 2 + u] = -1.0;
        T[2 + u][total_vars] = 1.5;
    }
    vector<int> basis(m);
    for (int i = 0; i < m; ++i) {
        T[i][nv + i] = 1.0;
        basis[i] = nv + i;
    }
    for (int i = 0; i < m; ++i)
        for (int j = 0; j <= total_vars; ++j) T[m][j] -= T[i][j];
    for (int i = 0; i < m; ++i) T[m][nv + i] = 0.0;

    auto pivot = [&](int r, int c) {
        double inv = 1.0 / T[r][c];
        for (int j = 0; j <= total_vars; ++j) T[r][j] *= inv;
        T[r][c] = 1.0;
        for (int i = 0; i <= m; ++i) {
            if (i == r) continue;
            double f = T[i][c];
            if (fabs(f) < 1e-13) continue;
            for (int j = 0; j <= total_vars; ++j) T[i][j] -= f * T[r][j];
            T[i][c] = 0.0;
        }
        basis[r] = c;
    };

    auto run_simplex = [&](int max_col) {
        for (int iter = 0; iter < 5000; ++iter) {
            int c = -1;
            double best = -1e-9;
            for (int j = 0; j < max_col; ++j) {
                if (T[m][j] < best) { best = T[m][j]; c = j; }
            }
            if (c == -1) break;
            int r = -1;
            double best_ratio = 1e100;
            for (int i = 0; i < m; ++i) {
                if (T[i][c] > 1e-10) {
                    double ratio = T[i][total_vars] / T[i][c];
                    if (ratio < best_ratio - 1e-12 || (fabs(ratio - best_ratio) <= 1e-12 && basis[i] > (r == -1 ? -1 : basis[r]))) {
                        best_ratio = ratio;
                        r = i;
                    }
                }
            }
            if (r == -1) break;
            pivot(r, c);
        }
    };

    run_simplex(total_vars);
    for (int i = 0; i < m; ++i) {
        if (basis[i] >= nv) {
            for (int j = 0; j < nv; ++j) {
                if (fabs(T[i][j]) > 1e-9) { pivot(i, j); break; }
            }
        }
    }
    fill(T[m].begin(), T[m].end(), 0.0);
    T[m][K] = 1.0;
    for (int i = 0; i < m; ++i) {
        if (basis[i] == K) {
            for (int j = 0; j <= total_vars; ++j) T[m][j] -= T[i][j];
        }
    }
    run_simplex(nv);
    double x = -T[m][total_vars];
    return x - 1.0; // t* > 0 means Sim(D') FAILS!
}

void print_digraph(const Digraph& g, const string& label, double tval) {
    cout << "=== " << label << " (n=" << g.n << ", t*=" << fixed << setprecision(6) << tval << ") ===\n";
    for (int u = 0; u < g.n; ++u) {
        cout << "  " << u << " (d-=" << g.d_in(u) << ", d+=" << g.d_out(u) << "):";
        for (int v = 0; v < g.n; ++v) if (g.has_arc(u, v)) cout << " " << v;
        cout << "\n";
    }
}

void run_smooth_sa(const string& name, int max_din, bool sink_free, bool oriented, bool tournament,
                   const vector<int>& ns, int restarts, int steps, uint64_t seed) {
    mt19937_64 rng(seed);
    double best_t = -1e9;
    Digraph best_g;
    long long evals = 0;
    int ce_hits = 0;

    for (int n : ns) {
        for (int r = 0; r < restarts; ++r) {
            Digraph g(n);
            if (tournament) {
                for (int i = 0; i < n; ++i)
                    for (int j = i + 1; j < n; ++j) {
                        if (rng() & 1) g.add_arc(i, j); else g.add_arc(j, i);
                    }
                // Ensure source-free
                for (int i = 0; i < n; ++i) if (g.d_in(i) == 0) {
                    int j = (i + 1) % n;
                    g.del_arc(i, j); g.add_arc(j, i);
                }
            } else {
                for (int i = 0; i < n; ++i) g.add_arc(i, (i + 1) % n);
                int extra = rng() % (n * 2 + 1);
                for (int t = 0; t < extra; ++t) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v || g.has_arc(u, v)) continue;
                    if (oriented && g.has_arc(v, u)) continue;
                    if (max_din > 0 && g.d_in(v) >= max_din) continue;
                    g.add_arc(u, v);
                }
            }
            auto qks = enumerate_qks(g, 3500);
            if ((int)qks.size() >= 3500) continue;
            double cur = solve_sim_margin(n, qks);
            evals++;
            if (cur > best_t) { best_t = cur; best_g = g; }
            if (cur > 1e-6) ce_hits++;

            for (int step = 0; step < steps; ++step) {
                double T = 0.05 * pow(0.02, (double)step / steps);
                Digraph ng = g;
                bool ok = false;
                if (tournament) {
                    int u = rng() % n, v = rng() % n;
                    if (u != v && ng.has_arc(u, v) && ng.d_in(v) > 1) {
                        ng.del_arc(u, v); ng.add_arc(v, u); ok = true;
                    }
                } else {
                    int u = rng() % n, v = rng() % n;
                    if (u != v) {
                        if (ng.has_arc(u, v)) {
                            if (ng.d_in(v) > 1 && (!sink_free || ng.d_out(u) > 1)) {
                                ng.del_arc(u, v); ok = true;
                            }
                        } else {
                            if ((!oriented || !ng.has_arc(v, u)) && (max_din <= 0 || ng.d_in(v) < max_din)) {
                                ng.add_arc(u, v); ok = true;
                            }
                        }
                    }
                }
                if (!ok) continue;
                auto nqks = enumerate_qks(ng, 3500);
                if ((int)nqks.size() >= 3500) continue;
                double nv = solve_sim_margin(n, nqks);
                evals++;
                if (nv > 1e-6) ce_hits++;
                if (nv >= cur || uniform_real_distribution<double>(0, 1)(rng) < exp((nv - cur) / T)) {
                    g = std::move(ng);
                    cur = nv;
                    if (cur > best_t) { best_t = cur; best_g = g; }
                }
            }
        }
    }
    cout << "[" << name << "] evals=" << evals << " ce_hits=" << ce_hits
         << " max_t*=" << fixed << setprecision(6) << best_t << " (n=" << best_g.n << ")\n";
    if (best_t > -0.02) print_digraph(best_g, name + (best_t > 1e-6 ? " CE" : " TIGHT"), best_t);
}

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);

    run_smooth_sa("SMOOTH_SF_DELTA_IN_LE3_ORI", 3, true,  true,  false, {5, 6, 7, 8, 9, 10, 11, 12}, 20, 300, 501);
    run_smooth_sa("SMOOTH_SF_DELTA_IN_LE3_DIG", 3, true,  false, false, {5, 6, 7, 8, 9, 10, 11, 12}, 20, 300, 502);
    run_smooth_sa("SMOOTH_GEN_SF_ORI",          0, false, true,  false, {5, 6, 7, 8, 9, 10, 11},     20, 300, 503);
    run_smooth_sa("SMOOTH_GEN_SF_DIG",          0, false, false, false, {5, 6, 7, 8, 9, 10, 11},     20, 300, 504);
    run_smooth_sa("SMOOTH_TOURNAMENTS",         0, false, true,  true,  {5, 6, 7, 8, 9, 10, 11},     20, 300, 505);
    return 0;
}
