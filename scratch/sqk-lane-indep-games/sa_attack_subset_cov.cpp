#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <random>
#include <string>
#include <vector>

using namespace std;

struct LPResult {
    bool feasible = false;
    bool bounded = true;
    double val = 0.0;
    vector<double> x;
};

LPResult solve_lp_max(const vector<vector<double>>& A_in,
                      const vector<double>& b_in,
                      const vector<double>& c_in) {
    const double EPS = 1e-9;
    int m = (int)A_in.size();
    int n = (int)c_in.size();
    vector<int> B(m), N(n + 1);
    vector<vector<double>> D(m + 2, vector<double>(n + 2, 0.0));
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < n; ++j) D[i][j] = A_in[i][j];
        B[i] = n + i;
        D[i][n] = -1.0;
        D[i][n + 1] = b_in[i];
    }
    for (int j = 0; j < n; ++j) {
        N[j] = j;
        D[m][j] = -c_in[j];
    }
    N[n] = -1;
    D[m + 1][n] = 1.0;

    auto pivot = [&](int r, int s) {
        double inv = 1.0 / D[r][s];
        for (int i = 0; i < m + 2; ++i) {
            if (i != r && fabs(D[i][s]) > 1e-12) {
                double factor = D[i][s] * inv;
                for (int j = 0; j < n + 2; ++j) {
                    if (j != s) D[i][j] -= D[r][j] * factor;
                }
                D[i][s] = -factor;
            }
        }
        for (int j = 0; j < n + 2; ++j) {
            if (j != s) D[r][j] *= inv;
        }
        D[r][s] = inv;
        swap(B[r], N[s]);
    };

    auto simplex = [&](int phase) -> bool {
        int xrow = (phase == 1) ? m + 1 : m;
        int iters = 0;
        while (true) {
            if (++iters > 200000) return false;
            int s = -1;
            for (int j = 0; j <= n; ++j) {
                if (phase == 2 && N[j] == -1) continue;
                if (s == -1 || D[xrow][j] < D[xrow][s] - EPS ||
                    (fabs(D[xrow][j] - D[xrow][s]) <= EPS && N[j] < N[s])) {
                    s = j;
                }
            }
            if (s == -1 || D[xrow][s] >= -EPS) return true;
            int r = -1;
            for (int i = 0; i < m; ++i) {
                if (D[i][s] <= EPS) continue;
                if (r == -1 ||
                    D[i][n + 1] / D[i][s] < D[r][n + 1] / D[r][s] - EPS ||
                    (fabs(D[i][n + 1] / D[i][s] - D[r][n + 1] / D[r][s]) <= EPS && B[i] < B[r])) {
                    r = i;
                }
            }
            if (r == -1) return false;
            pivot(r, s);
        }
    };

    int r = 0;
    for (int i = 1; i < m; ++i) if (D[i][n + 1] < D[r][n + 1]) r = i;
    if (D[r][n + 1] < -EPS) {
        pivot(r, n);
        if (!simplex(1) || D[m + 1][n + 1] < -1e-7) return LPResult{};
        for (int i = 0; i < m; ++i) {
            if (B[i] == -1) {
                int s = -1;
                for (int j = 0; j <= n; ++j) {
                    if (s == -1 || D[i][j] < D[i][s] - EPS ||
                        (fabs(D[i][j] - D[i][s]) <= EPS && N[j] < N[s])) {
                        s = j;
                    }
                }
                pivot(i, s);
            }
        }
    }
    if (!simplex(2)) { LPResult res; res.feasible = true; res.bounded = false; return res; }
    LPResult res;
    res.feasible = true; res.bounded = true;
    res.x.assign(n, 0.0);
    for (int i = 0; i < m; ++i) if (B[i] >= 0 && B[i] < n) res.x[B[i]] = max(0.0, D[i][n + 1]);
    res.val = D[m][n + 1];
    return res;
}

struct Digraph {
    int n;
    vector<uint32_t> out, in, adj;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0), adj(n_, 0) {}
    void set_arc(int u, int v, bool on) {
        if (u == v) return;
        if (on) {
            out[u] |= (1u << v);
            in[v] |= (1u << u);
        } else {
            out[u] &= ~(1u << v);
            in[v] &= ~(1u << u);
        }
        bool e = (((out[u] >> v) & 1u) || ((out[v] >> u) & 1u));
        if (e) { adj[u] |= (1u << v); adj[v] |= (1u << u); }
        else { adj[u] &= ~(1u << v); adj[v] &= ~(1u << u); }
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    uint32_t closed_out(uint32_t mask) const {
        uint32_t res = mask;
        for (int u = 0; u < n; ++u) if ((mask >> u) & 1u) res |= out[u];
        return res;
    }
    uint32_t two_out(uint32_t mask) const { return closed_out(closed_out(mask)); }

    // Fast Bron-Kerbosch for MIS(D)
    void bk_mis(uint32_t R, uint32_t P, uint32_t X, vector<uint32_t>& out_mis) const {
        if (P == 0 && X == 0) {
            if (R) out_mis.push_back(R);
            return;
        }
        uint32_t PX = P | X;
        int pivot = __builtin_ctz(PX);
        uint32_t cand = P & (adj[pivot] | (1u << pivot));
        // Wait: in complement graph, non-neighbors of pivot are ~(adj[pivot] | (1<<pivot))
        // Standard BK on complement: we want independent sets, so neighbors in complement are ~adj[u] & ~(1<<u)
        // Actually simple: vertices we must branch on are P \ non_neighbors(pivot) = P & (adj[pivot] | (1<<pivot))
        uint32_t full = (1u << n) - 1u;
        while (cand) {
            int v = __builtin_ctz(cand);
            uint32_t bit = 1u << v;
            uint32_t non_nbr = full & ~(adj[v] | bit);
            bk_mis(R | bit, P & non_nbr, X & non_nbr, out_mis);
            P &= ~bit;
            X |= bit;
            cand &= ~bit;
        }
    }
    vector<uint32_t> all_mis() const {
        vector<uint32_t> res;
        bk_mis(0, (1u << n) - 1u, 0, res);
        return res;
    }
    vector<uint32_t> all_indep(int limit = 120) const {
        vector<uint32_t> res;
        // DFS for independent sets
        auto dfs = [&](auto& self, int idx, uint32_t cur, uint32_t allowed) -> void {
            if ((int)res.size() > limit) return;
            if (cur) res.push_back(cur);
            uint32_t m = allowed >> idx;
            while (m) {
                int off = __builtin_ctz(m);
                int v = idx + off;
                uint32_t next_allowed = allowed & ~(adj[v] | (1u << v));
                self(self, v + 1, cur | (1u << v), next_allowed);
                m &= m - 1;
            }
        };
        dfs(dfs, 0, 0, (1u << n) - 1u);
        return res;
    }
};

struct Score {
    bool ok = false;
    double worst_cov = 1.0;
    double best_cov = 1.0;
    double max_nonqk = 0.0;
    double min_nonqk = 0.0;
    int K = 0;
    vector<uint32_t> F;
    vector<double> witness_p;
};

Score eval_subset_cov(const Digraph& D, bool use_mis, bool full_check = false) {
    Score sc;
    sc.F = use_mis ? D.all_mis() : D.all_indep(90);
    int K = (int)sc.F.size();
    sc.K = K;
    if (K == 0 || K > 85) return sc;

    vector<uint32_t> Np(K), N2(K);
    vector<bool> isQK(K);
    uint32_t full = (1u << D.n) - 1u;
    for (int i = 0; i < K; ++i) {
        Np[i] = D.closed_out(sc.F[i]);
        N2[i] = D.two_out(sc.F[i]);
        isQK[i] = (N2[i] == full);
    }

    vector<vector<double>> G(K, vector<double>(K, 0.0));
    for (int i = 0; i < K; ++i) {
        for (int j = i + 1; j < K; ++j) {
            double val = ((sc.F[j] & ~Np[i]) == 0 ? 1.0 : 0.0) -
                         ((sc.F[i] & ~Np[j]) == 0 ? 1.0 : 0.0);
            G[i][j] = val;
            G[j][i] = -val;
        }
    }

    vector<vector<double>> A;
    vector<double> b;
    A.push_back(vector<double>(K, 1.0)); b.push_back(1.0);
    A.push_back(vector<double>(K, -1.0)); b.push_back(-1.0);
    for (int j = 0; j < K; ++j) {
        vector<double> row(K, 0.0);
        for (int i = 0; i < K; ++i) row[i] = -G[i][j];
        A.push_back(row);
        b.push_back(1e-9);
    }

    // Check max_nonqk first
    bool any_nonqk = false;
    vector<double> c_max(K, 0.0);
    for (int i = 0; i < K; ++i) if (!isQK[i]) { c_max[i] = 1.0; any_nonqk = true; }
    if (any_nonqk) {
        auto rmax = solve_lp_max(A, b, c_max);
        if (!rmax.feasible || !rmax.bounded) return sc;
        sc.max_nonqk = max(0.0, rmax.val);
        if (sc.max_nonqk > 1e-5) sc.witness_p = rmax.x;
    }

    // Check worst_cov across all v
    for (int v = 0; v < D.n; ++v) {
        vector<double> c(K, 0.0);
        for (int i = 0; i < K; ++i) if ((Np[i] >> v) & 1u) c[i] = -1.0;
        auto res = solve_lp_max(A, b, c);
        if (!res.feasible || !res.bounded) return sc;
        double cov = -res.val;
        if (cov < sc.worst_cov) {
            sc.worst_cov = cov;
            if (cov < 0.5 - 1e-5) sc.witness_p = res.x;
        }
    }

    if (full_check && (sc.worst_cov < 0.5 - 1e-5 || sc.max_nonqk > 1e-5)) {
        // Also compute min_nonqk and best_cov
        if (any_nonqk) {
            vector<double> c_min(K, 0.0);
            for (int i = 0; i < K; ++i) if (!isQK[i]) c_min[i] = -1.0;
            auto rmin = solve_lp_max(A, b, c_min);
            if (rmin.feasible && rmin.bounded) sc.min_nonqk = max(0.0, -rmin.val);
        }
        vector<vector<double>> A2;
        vector<double> b2;
        for (size_t i = 0; i < A.size(); ++i) {
            auto row = A[i]; row.push_back(0.0);
            A2.push_back(row); b2.push_back(b[i]);
        }
        for (int v = 0; v < D.n; ++v) {
            vector<double> row(K + 1, 0.0);
            row[K] = 1.0;
            for (int i = 0; i < K; ++i) if ((Np[i] >> v) & 1u) row[i] = -1.0;
            A2.push_back(row); b2.push_back(0.0);
        }
        vector<double> c2(K + 1, 0.0); c2[K] = 1.0;
        auto rb = solve_lp_max(A2, b2, c2);
        if (rb.feasible && rb.bounded) sc.best_cov = rb.val;
    }

    sc.ok = true;
    return sc;
}

void dump_ce(const string& tag, const Digraph& D, const Score& sc) {
    cout << "\n*** COUNTEREXAMPLE FOUND [" << tag << "] ***\n";
    cout << "n=" << D.n << " K=" << sc.K
         << " worst_cov=" << fixed << setprecision(6) << sc.worst_cov
         << " best_cov=" << sc.best_cov
         << " min_nonqk=" << sc.min_nonqk
         << " max_nonqk=" << sc.max_nonqk << "\n";
    cout << "Arcs: ";
    for (int u = 0; u < D.n; ++u)
        for (int v = 0; v < D.n; ++v)
            if (D.has_arc(u, v)) cout << u << "->" << v << " ";
    cout << "\nSupport:\n";
    uint32_t full = (1u << D.n) - 1u;
    for (int i = 0; i < sc.K; ++i) {
        if (i < (int)sc.witness_p.size() && sc.witness_p[i] > 1e-6) {
            bool qk = (D.two_out(sc.F[i]) == full);
            cout << "  p=" << sc.witness_p[i] << " I={";
            bool first = true;
            for (int u = 0; u < D.n; ++u) if ((sc.F[i] >> u) & 1u) {
                if (!first) cout << ","; cout << u; first = false;
            }
            cout << "} QK=" << (qk ? "YES" : "NO") << " N+={";
            uint32_t np = D.closed_out(sc.F[i]);
            first = true;
            for (int u = 0; u < D.n; ++u) if ((np >> u) & 1u) {
                if (!first) cout << ","; cout << u; first = false;
            }
            cout << "}\n";
        }
    }
    cout << flush;
}

int main() {
    mt19937 rng(20261203);
    const double TOL = 1e-5;

    // Test MIS(D) on n=6,7,8,9,10 via SA + random, and I*(D) on n=5,6,7,8
    for (bool use_mis : {false, true}) {
        cout << "================ ATTACKING subset_cov ON "
             << (use_mis ? "MIS(D)" : "I*(D)") << " ================\n";
        vector<int> ns = use_mis ? vector<int>{5, 6, 7, 8, 9, 10} : vector<int>{5, 6, 7, 8};
        for (int n : ns) {
            double global_min_cov = 1.0;
            double global_max_nq = 0.0;
            int evals = 0;
            bool found_cov_ce = false, found_nq_ce = false;

            int restarts = (n <= 7) ? 30 : (n <= 8 ? 20 : 12);
            int steps = (n <= 7) ? 150 : (n <= 8 ? 100 : 60);

            for (int r = 0; r < restarts && (!found_cov_ce || !found_nq_ce); ++r) {
                Digraph D(n);
                double p = 0.25 + 0.45 * ((double)(r % 5) / 4.0);
                bool oriented = (r % 2 == 0);
                uniform_real_distribution<double> U(0.0, 1.0);
                for (int u = 0; u < n; ++u) {
                    for (int v = u + 1; v < n; ++v) {
                        if (oriented) {
                            double x = U(rng);
                            if (x < p * 0.5) D.set_arc(u, v, true);
                            else if (x < p) D.set_arc(v, u, true);
                        } else {
                            if (U(rng) < p) D.set_arc(u, v, true);
                            if (U(rng) < p) D.set_arc(v, u, true);
                        }
                    }
                }
                auto cur = eval_subset_cov(D, use_mis);
                if (!cur.ok) continue;
                evals++;

                for (int s = 0; s < steps; ++s) {
                    int u = rng() % n;
                    int v = rng() % n;
                    if (u == v) continue;
                    bool old_uv = D.has_arc(u, v);
                    D.set_arc(u, v, !old_uv);

                    auto nxt = eval_subset_cov(D, use_mis);
                    if (!nxt.ok) {
                        D.set_arc(u, v, old_uv);
                        continue;
                    }
                    evals++;
                    if (nxt.worst_cov < global_min_cov) global_min_cov = nxt.worst_cov;
                    if (nxt.max_nonqk > global_max_nq) global_max_nq = nxt.max_nonqk;

                    if (!found_cov_ce && nxt.worst_cov < 0.5 - TOL) {
                        auto full = eval_subset_cov(D, use_mis, true);
                        dump_ce((use_mis ? "MIS COV n=" : "I* COV n=") + to_string(n), D, full);
                        found_cov_ce = true;
                    }
                    if (!found_nq_ce && nxt.max_nonqk > TOL) {
                        auto full = eval_subset_cov(D, use_mis, true);
                        dump_ce((use_mis ? "MIS NON-QK n=" : "I* NON-QK n=") + to_string(n), D, full);
                        found_nq_ce = true;
                    }

                    // SA energy: minimize worst_cov - 2 * max_nonqk
                    double e_cur = cur.worst_cov - 2.0 * cur.max_nonqk;
                    double e_nxt = nxt.worst_cov - 2.0 * nxt.max_nonqk;
                    double T = 0.05 * (1.0 - (double)s / steps) + 0.002;
                    if (e_nxt <= e_cur || U(rng) < exp((e_cur - e_nxt) / T)) {
                        cur = nxt;
                    } else {
                        D.set_arc(u, v, old_uv);
                    }
                }
            }
            cout << "n=" << n << " evals=" << evals
                 << " global_min_cov=" << fixed << setprecision(5) << global_min_cov
                 << " global_max_nq=" << global_max_nq << "\n" << flush;
        }
    }
    return 0;
}
