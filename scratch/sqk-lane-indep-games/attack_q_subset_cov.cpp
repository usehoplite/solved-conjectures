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
        if (on) { out[u] |= (1u << v); in[v] |= (1u << u); }
        else { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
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
    void bk_mis(uint32_t R, uint32_t P, uint32_t X, vector<uint32_t>& out_mis) const {
        if (P == 0 && X == 0) { if (R) out_mis.push_back(R); return; }
        uint32_t PX = P | X;
        int pivot = __builtin_ctz(PX);
        uint32_t cand = P & (adj[pivot] | (1u << pivot));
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
    vector<uint32_t> all_mis_qks() const {
        vector<uint32_t> mis, res;
        bk_mis(0, (1u << n) - 1u, 0, mis);
        uint32_t full = (1u << n) - 1u;
        for (uint32_t m : mis) if (two_out(m) == full) res.push_back(m);
        return res;
    }
    vector<uint32_t> all_qks(int limit = 100) const {
        vector<uint32_t> res;
        uint32_t full = (1u << n) - 1u;
        auto dfs = [&](auto& self, int idx, uint32_t cur, uint32_t allowed) -> void {
            if ((int)res.size() > limit) return;
            if (cur && two_out(cur) == full) res.push_back(cur);
            uint32_t m = allowed >> idx;
            while (m) {
                int off = __builtin_ctz(m);
                int v = idx + off;
                uint32_t next_allowed = allowed & ~(adj[v] | (1u << v));
                self(self, v + 1, cur | (1u << v), next_allowed);
                m &= m - 1;
            }
        };
        dfs(dfs, 0, 0, full);
        return res;
    }
};

struct QScore {
    bool ok = false;
    double worst_cov = 1.0;
    double best_cov = 1.0;
    int K = 0;
    vector<uint32_t> F;
    vector<double> witness_p;
};

QScore eval_q(const Digraph& D, bool mis_only, bool full = false) {
    QScore sc;
    sc.F = mis_only ? D.all_mis_qks() : D.all_qks(85);
    int K = (int)sc.F.size();
    sc.K = K;
    if (K == 0 || K > 80) return sc;

    vector<uint32_t> Np(K);
    for (int i = 0; i < K; ++i) Np[i] = D.closed_out(sc.F[i]);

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

    if (full && sc.worst_cov < 0.5 - 1e-5) {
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

int main() {
    mt19937 rng(777777);
    const double TOL = 1e-5;

    for (bool mis_only : {true, false}) {
        cout << "=== ATTACKING subset_cov ON " << (mis_only ? "MIS_QK(D)" : "Q(D)") << " ===\n";
        vector<int> ns = mis_only ? vector<int>{6, 7, 8, 9, 10, 11} : vector<int>{6, 7, 8, 9};
        for (int n : ns) {
            double gmin = 1.0;
            int evals = 0;
            bool found = false;
            int restarts = (n <= 8) ? 25 : 15;
            int steps = (n <= 8) ? 150 : 80;
            uniform_real_distribution<double> U(0.0, 1.0);

            for (int r = 0; r < restarts && !found; ++r) {
                Digraph D(n);
                double p = 0.25 + 0.50 * ((double)(r % 5) / 4.0);
                bool oriented = (r % 2 == 0);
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
                auto cur = eval_q(D, mis_only);
                if (!cur.ok) continue;
                evals++;

                for (int s = 0; s < steps && !found; ++s) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    bool old_uv = D.has_arc(u, v);
                    D.set_arc(u, v, !old_uv);
                    auto nxt = eval_q(D, mis_only);
                    if (!nxt.ok) { D.set_arc(u, v, old_uv); continue; }
                    evals++;
                    if (nxt.worst_cov < gmin) gmin = nxt.worst_cov;
                    if (nxt.worst_cov < 0.5 - TOL) {
                        auto full = eval_q(D, mis_only, true);
                        cout << "*** COUNTEREXAMPLE! n=" << n << " K=" << full.K
                             << " worst_cov=" << fixed << setprecision(6) << full.worst_cov
                             << " best_cov=" << full.best_cov << "\nArcs: ";
                        for (int a = 0; a < n; ++a)
                            for (int b = 0; b < n; ++b)
                                if (D.has_arc(a, b)) cout << a << "->" << b << " ";
                        cout << "\n";
                        for (int i = 0; i < full.K; ++i) {
                            if (i < (int)full.witness_p.size() && full.witness_p[i] > 1e-6) {
                                cout << "  p=" << full.witness_p[i] << " Q={";
                                bool f = true;
                                for (int a = 0; a < n; ++a) if ((full.F[i] >> a) & 1u) {
                                    if (!f) cout << ","; cout << a; f = false;
                                }
                                cout << "}\n";
                            }
                        }
                        found = true;
                    }
                    double T = 0.04 * (1.0 - (double)s / steps) + 0.002;
                    if (nxt.worst_cov <= cur.worst_cov || U(rng) < exp((cur.worst_cov - nxt.worst_cov) / T)) {
                        cur = nxt;
                    } else {
                        D.set_arc(u, v, old_uv);
                    }
                }
            }
            cout << "n=" << n << " evals=" << evals << " global_min_cov=" << fixed << setprecision(5) << gmin << "\n" << flush;
        }
    }
    return 0;
}
