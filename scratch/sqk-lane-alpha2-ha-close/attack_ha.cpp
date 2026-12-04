#include <bits/stdc++.h>
using namespace std;

using u64 = uint64_t;
static mt19937_64 rng(20261204121ULL);

// Digraph with n <= 32 vertices
struct Digraph {
    int n;
    uint32_t out[32];
    uint32_t in[32];
    uint32_t nonadj[32]; // M(u)

    void init(int n_) {
        n = n_;
        for (int i = 0; i < n; ++i) out[i] = in[i] = nonadj[i] = 0;
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void finalize() {
        uint32_t all = (1u << n) - 1;
        for (int i = 0; i < n; ++i) {
            nonadj[i] = all & ~(out[i] | in[i] | (1u << i));
        }
    }
    bool alpha_le_2() const {
        for (int u = 0; u < n; ++u) {
            uint32_t m = nonadj[u];
            while (m) {
                int v = __builtin_ctz(m);
                m &= m - 1;
                if (v > u) {
                    if (nonadj[u] & nonadj[v]) return false;
                }
            }
        }
        return true;
    }
    bool is_strongly_connected() const {
        uint32_t all = (1u << n) - 1;
        uint32_t vis = 1u, q = 1u;
        while (q) {
            int u = __builtin_ctz(q);
            q &= q - 1;
            uint32_t nxt = out[u] & ~vis;
            vis |= nxt;
            q |= nxt;
        }
        if (vis != all) return false;
        vis = 1u; q = 1u;
        while (q) {
            int u = __builtin_ctz(q);
            q &= q - 1;
            uint32_t nxt = in[u] & ~vis;
            vis |= nxt;
            q |= nxt;
        }
        return vis == all;
    }
};

// Solve min_{w in Delta(n)} max_{r in 0..R-1} sum_c A[r][c] * w[c]
// Equivalent to max t s.t. A w <= t, sum w = 1, w >= 0
// Wait: we want min_w max_r (A w)_r = max_{p in Delta(R)} min_c (p^T A)_c.
// Using simplex on: maximize v s.t. sum_r p_r A[r][c] >= v for all c, sum_r p_r = 1, p >= 0.
// Actually even simpler: primal is min t s.t. (A w)_r - t <= 0, sum w = 1, w >= 0.
// Let's write a clean two-phase or shifted simplex for min_w max_r (A w)_r (assuming A >= 0, so val >= 0).
// Maximize sum_c y_c s.t. A y <= 1, y >= 0; then optimal val = 1 / (sum y_c), w = y / (sum y_c)!
// Wait: if some row of A is all 0, A y <= 1 still works unless all rows are 0 (val = 0).
// Since in our problems A >= 0 and max_r (A w)_r > 0 (if any row > 0 for every col),
// let's handle zero cols: if there is a col c with A[r][c] == 0 for all r, then w = e_c gives val = 0!
struct LPRes {
    double val;
    vector<double> w;
};

LPRes solve_minmax(const vector<vector<double>>& A, int n) {
    int R = (int)A.size();
    if (R == 0) {
        vector<double> w(n, 0.0);
        w[0] = 1.0;
        return {0.0, w};
    }
    // Check if any column is all <= 1e-12
    for (int c = 0; c < n; ++c) {
        double mx = 0;
        for (int r = 0; r < R; ++r) mx = max(mx, A[r][c]);
        if (mx <= 1e-12) {
            vector<double> w(n, 0.0);
            w[c] = 1.0;
            return {0.0, w};
        }
    }
    // Maximize sum_{c=0..n-1} y_c s.t. sum_c A[r][c] y_c <= 1 (r=0..R-1), y >= 0
    // Standard simplex tableau: R rows + 1 obj row, n + R + 1 cols (y_0..y_{n-1}, s_0..s_{R-1}, rhs)
    // Better: compact simplex with basis of size R, variables 0..n-1 nonbasic initially, n..n+R-1 basic.
    // Even faster: standard dense tableau of size (R+1) x (n+1) using Bland/Dantzig pivot on nonbasic vars!
    int m = R, cols = n;
    vector<vector<double>> T(m + 1, vector<double>(cols + 1, 0.0));
    vector<int> B(m), N(cols);
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < cols; ++j) T[i][j] = A[i][j];
        T[i][cols] = 1.0;
        B[i] = cols + i;
    }
    for (int j = 0; j < cols; ++j) {
        T[m][j] = -1.0;
        N[j] = j;
    }
    T[m][cols] = 0.0;

    auto pivot = [&](int r, int c) {
        double inv = 1.0 / T[r][c];
        for (int i = 0; i <= m; ++i) {
            if (i == r) continue;
            double factor = T[i][c] * inv;
            if (fabs(factor) < 1e-15) continue;
            for (int j = 0; j <= cols; ++j) {
                if (j != c) T[i][j] -= factor * T[r][j];
            }
            T[i][c] = -factor;
        }
        for (int j = 0; j <= cols; ++j) {
            if (j != c) T[r][j] *= inv;
        }
        T[r][c] = inv;
        swap(B[r], N[c]);
    };

    for (int iter = 0; iter < 5000; ++iter) {
        int c = -1;
        double best = -1e-11;
        for (int j = 0; j < cols; ++j) {
            if (T[m][j] < best) {
                best = T[m][j];
                c = j;
            }
        }
        if (c == -1) break;
        int r = -1;
        double min_ratio = 1e100;
        for (int i = 0; i < m; ++i) {
            if (T[i][c] > 1e-11) {
                double ratio = T[i][cols] / T[i][c];
                if (ratio < min_ratio - 1e-12 || (fabs(ratio - min_ratio) <= 1e-12 && (r == -1 || B[i] < B[r]))) {
                    min_ratio = ratio;
                    r = i;
                }
            }
        }
        if (r == -1) break;
        pivot(r, c);
    }

    double obj = T[m][cols];
    vector<double> y(n, 0.0);
    for (int i = 0; i < m; ++i) {
        if (B[i] < n) y[B[i]] = max(0.0, T[i][cols]);
    }
    double sumy = 0;
    for (double v : y) sumy += v;
    if (sumy <= 1e-12) {
        vector<double> w(n, 1.0 / n);
        return {1.0, w};
    }
    vector<double> w(n);
    for (int i = 0; i < n; ++i) w[i] = y[i] / sumy;
    // Compute exact max_r (A w)_r to avoid any numerical drift
    double exact_val = 0;
    for (int r = 0; r < R; ++r) {
        double s = 0;
        for (int c = 0; c < n; ++c) s += A[r][c] * w[c];
        exact_val = max(exact_val, s);
    }
    return {exact_val, w};
}

struct QKInfo {
    uint32_t all;
    uint32_t Npp[32];
    uint32_t B[32];
    uint32_t Mqk[32];
    bool is_king[32];
    bool in_any_qk[32];
    vector<pair<int,int>> qks; // (u, -1) or (u, v) with u < v
    vector<uint32_t> qk_cov;   // N+[Q]
};

QKInfo analyze(const Digraph& D) {
    QKInfo info;
    int n = D.n;
    info.all = (1u << n) - 1;
    for (int u = 0; u < n; ++u) {
        uint32_t np = D.out[u] | (1u << u);
        uint32_t npp = np;
        uint32_t x = D.out[u];
        while (x) {
            int v = __builtin_ctz(x);
            x &= x - 1;
            npp |= D.out[v];
        }
        info.Npp[u] = npp;
        info.B[u] = info.all & ~npp;
        info.is_king[u] = (info.B[u] == 0);
        info.Mqk[u] = 0;
        info.in_any_qk[u] = info.is_king[u];
        if (info.is_king[u]) {
            info.qks.push_back({u, -1});
            info.qk_cov.push_back(np);
        }
    }
    for (int u = 0; u < n; ++u) {
        uint32_t m = D.nonadj[u];
        while (m) {
            int v = __builtin_ctz(m);
            m &= m - 1;
            if (v > u) {
                if ((info.B[u] & info.B[v]) == 0) {
                    info.Mqk[u] |= (1u << v);
                    info.Mqk[v] |= (1u << u);
                    info.in_any_qk[u] = true;
                    info.in_any_qk[v] = true;
                    info.qks.push_back({u, v});
                    info.qk_cov.push_back(D.out[u] | (1u << u) | D.out[v] | (1u << v));
                }
            }
        }
    }
    return info;
}

// Compute lambda(D, T) = min_{w in Delta} max( max_{u not in T} f_w(u), max_{Q cap T != empty} w(N+[Q]) )
LPRes eval_lambda_T(const Digraph& D, const QKInfo& info, uint32_t T_mask) {
    int n = D.n;
    vector<vector<double>> A;
    for (int u = 0; u < n; ++u) {
        if (!(T_mask & (1u << u))) {
            vector<double> row(n, 0.0);
            uint32_t np = D.out[u] | (1u << u);
            for (int v = 0; v < n; ++v) {
                if (np & (1u << v)) row[v] = 1.0;
                else if (D.nonadj[u] & (1u << v)) row[v] = 0.5;
            }
            A.push_back(move(row));
        }
    }
    for (size_t i = 0; i < info.qks.size(); ++i) {
        int u = info.qks[i].first, v = info.qks[i].second;
        bool hit = (T_mask & (1u << u)) || (v != -1 && (T_mask & (1u << v)));
        if (hit) {
            vector<double> row(n, 0.0);
            uint32_t cov = info.qk_cov[i];
            for (int x = 0; x < n; ++x) if (cov & (1u << x)) row[x] = 1.0;
            A.push_back(move(row));
        }
    }
    return solve_minmax(A, n);
}

// Generate a random co-bipartite digraph on n = n1 + n2 vertices (two cliques K1, K2)
// with arbitrary orientation inside K1, K2 and random arcs/non-edges between K1 and K2
Digraph rand_cobip(int n1, int n2, double p_nonedge, double p_digon) {
    Digraph D;
    D.init(n1 + n2);
    auto add_pair = [&](int u, int v, bool allow_non) {
        if (allow_non && uniform_real_distribution<double>(0, 1)(rng) < p_nonedge) return;
        double r = uniform_real_distribution<double>(0, 1)(rng);
        if (r < p_digon) {
            D.add_arc(u, v);
            D.add_arc(v, u);
        } else if (rng() & 1) {
            D.add_arc(u, v);
        } else {
            D.add_arc(v, u);
        }
    };
    for (int i = 0; i < n1; ++i)
        for (int j = i + 1; j < n1; ++j)
            add_pair(i, j, false);
    for (int i = n1; i < n1 + n2; ++i)
        for (int j = i + 1; j < n1 + n2; ++j)
            add_pair(i, j, false);
    for (int i = 0; i < n1; ++i)
        for (int j = n1; j < n1 + n2; ++j)
            add_pair(i, j, true);
    D.finalize();
    return D;
}

// Generate a random alpha<=2 digraph by starting from a tournament/semicomplete and deleting random non-triangle edges
Digraph rand_alpha2(int n, double p_del, double p_digon) {
    Digraph D;
    D.init(n);
    vector<pair<int,int>> pairs;
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            pairs.push_back({i, j});
    shuffle(pairs.begin(), pairs.end(), rng);
    uint32_t nonadj[32] = {0};
    for (auto [u, v] : pairs) {
        bool can_del = ((nonadj[u] & nonadj[v]) == 0);
        if (can_del && uniform_real_distribution<double>(0, 1)(rng) < p_del) {
            nonadj[u] |= (1u << v);
            nonadj[v] |= (1u << u);
        } else {
            double r = uniform_real_distribution<double>(0, 1)(rng);
            if (r < p_digon) {
                D.add_arc(u, v);
                D.add_arc(v, u);
            } else if (rng() & 1) {
                D.add_arc(u, v);
            } else {
                D.add_arc(v, u);
            }
        }
    }
    D.finalize();
    return D;
}

// Evaluate best (minimum) lambda(D, T) over several natural T choices:
// 1. T = S_0(D) (vertices in no QK)
// 2. T = {u} for each u in S_0(D)
// 3. T = V \ S_ok(D) (approximated / exact)
// 4. Greedy local search on T starting from S_0(D) and from each single vertex u
pair<double, uint32_t> best_ha_attack(const Digraph& D, const QKInfo& info, vector<double>& best_w) {
    int n = D.n;
    uint32_t S0 = 0;
    for (int u = 0; u < n; ++u) if (!info.in_any_qk[u]) S0 |= (1u << u);

    double best_val = 1.0;
    uint32_t best_T = 0;

    auto try_T = [&](uint32_t T) {
        if (T == 0) return;
        auto res = eval_lambda_T(D, info, T);
        if (res.val < best_val) {
            best_val = res.val;
            best_T = T;
            best_w = res.w;
        }
    };

    if (S0) try_T(S0);
    // Try singletons (especially non-kings)
    for (int u = 0; u < n; ++u) {
        if (!info.is_king[u]) try_T(1u << u);
    }
    // Greedy expand from best_T
    uint32_t cur_T = best_T;
    double cur_val = best_val;
    for (int step = 0; step < 4; ++step) {
        bool improved = false;
        // Find vertices u not in cur_T with tight f_w(u)
        for (int u = 0; u < n; ++u) {
            if (cur_T & (1u << u)) continue;
            if (info.is_king[u]) continue;
            uint32_t cand = cur_T | (1u << u);
            auto res = eval_lambda_T(D, info, cand);
            if (res.val < cur_val - 1e-6) {
                cur_val = res.val;
                cur_T = cand;
                if (res.val < best_val) {
                    best_val = res.val;
                    best_T = cand;
                    best_w = res.w;
                }
                improved = true;
                break;
            }
        }
        if (!improved) break;
    }
    return {best_val, best_T};
}

void print_digraph(const Digraph& D, double val, uint32_t T, const vector<double>& w) {
    cout << "=== FOUND LOW HA VALUE: " << fixed << setprecision(6) << val << " n=" << D.n << " T_mask=" << T << " ===\n";
    cout << "adj = [\n";
    for (int u = 0; u < D.n; ++u) {
        cout << "  [";
        bool first = true;
        for (int v = 0; v < D.n; ++v) {
            if (D.out[u] & (1u << v)) {
                if (!first) cout << ",";
                cout << v;
                first = false;
            }
        }
        cout << "], # u=" << u << " w=" << w[u] << "\n";
    }
    cout << "]\n";
}

int main() {
    cout << "=== Phase 1: Testing lambda(D, S0) and lambda(D, T) across random & SA alpha<=2 digraphs ===\n";
    double global_min_S0 = 1.0;
    double global_min_HA = 1.0;
    long long total_evals = 0;
    long long with_S0 = 0;

    // SA loop over n = 7..14
    for (int n : {7, 8, 9, 10, 11, 12, 13, 14}) {
        double best_n_HA = 1.0;
        double best_n_S0 = 1.0;
        Digraph best_D;
        uint32_t best_T = 0;
        vector<double> best_w;

        int restarts = (n <= 10 ? 40 : 25);
        int steps = (n <= 10 ? 600 : 400);

        for (int r = 0; r < restarts; ++r) {
            Digraph D;
            if (r % 2 == 0) {
                int n1 = n / 2;
                D = rand_cobip(n1, n - n1, 0.35 + 0.25 * (r % 3) / 2.0, (r % 4 == 0 ? 0.1 : 0.0));
            } else {
                D = rand_alpha2(n, 0.35, (r % 4 == 0 ? 0.1 : 0.0));
            }
            QKInfo info = analyze(D);
            vector<double> cur_w;
            auto [cur_val, cur_T] = best_ha_attack(D, info, cur_w);
            total_evals++;

            // Also track S0 specifically
            uint32_t S0 = 0;
            for (int u = 0; u < n; ++u) if (!info.in_any_qk[u]) S0 |= (1u << u);
            if (S0) {
                with_S0++;
                auto s0res = eval_lambda_T(D, info, S0);
                if (s0res.val < best_n_S0) best_n_S0 = s0res.val;
                if (s0res.val < global_min_S0) global_min_S0 = s0res.val;
            }

            if (cur_val < best_n_HA) {
                best_n_HA = cur_val;
                best_D = D;
                best_T = cur_T;
                best_w = cur_w;
            }
            if (cur_val < global_min_HA) {
                global_min_HA = cur_val;
                if (cur_val < 0.5 - 1e-6) {
                    print_digraph(D, cur_val, cur_T, cur_w);
                }
            }

            double temp = 0.05;
            for (int st = 0; st < steps; ++st) {
                Digraph D2 = D;
                int u = rng() % n, v = rng() % (n - 1);
                if (v >= u) v++;
                // Mutate pair (u, v) to one of 4 states: u->v, v->u, digon, non-edge
                int state = rng() % 4;
                D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
                D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
                if (state == 0) D2.add_arc(u, v);
                else if (state == 1) D2.add_arc(v, u);
                else if (state == 2) { D2.add_arc(u, v); D2.add_arc(v, u); }
                D2.finalize();
                if (!D2.alpha_le_2()) continue;

                QKInfo info2 = analyze(D2);
                vector<double> w2;
                auto [val2, T2] = best_ha_attack(D2, info2, w2);
                total_evals++;

                uint32_t S0_2 = 0;
                for (int x = 0; x < n; ++x) if (!info2.in_any_qk[x]) S0_2 |= (1u << x);
                if (S0_2) {
                    with_S0++;
                    auto s0res = eval_lambda_T(D2, info2, S0_2);
                    if (s0res.val < best_n_S0) best_n_S0 = s0res.val;
                    if (s0res.val < global_min_S0) global_min_S0 = s0res.val;
                }

                // Encourage lowering val2 (with slight bonus for having S0 != 0)
                double score1 = cur_val;
                double score2 = val2;
                if (score2 < score1 || uniform_real_distribution<double>(0, 1)(rng) < exp((score1 - score2) / temp)) {
                    D = D2;
                    cur_val = val2;
                    cur_T = T2;
                    cur_w = w2;
                    if (cur_val < best_n_HA) {
                        best_n_HA = cur_val;
                        best_D = D;
                        best_T = cur_T;
                        best_w = cur_w;
                    }
                    if (cur_val < global_min_HA) {
                        global_min_HA = cur_val;
                        if (cur_val < 0.5 - 1e-6) {
                            print_digraph(D, cur_val, cur_T, cur_w);
                        }
                    }
                }
                temp *= 0.992;
            }
        }
        cout << "n=" << n << ": min_HA=" << fixed << setprecision(6) << best_n_HA
             << " (T=" << best_T << "), min_S0=" << best_n_S0 << "\n";
        if (best_n_HA < 0.55) {
            print_digraph(best_D, best_n_HA, best_T, best_w);
        }
    }
    cout << "TOTAL evals=" << total_evals << " with_S0=" << with_S0
         << " global_min_HA=" << global_min_HA << " global_min_S0=" << global_min_S0 << "\n";
    return 0;
}
