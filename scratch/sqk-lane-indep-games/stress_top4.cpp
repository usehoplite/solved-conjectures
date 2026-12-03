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
            if (++iters > 300000) return false;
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
    for (int i = 1; i < m; ++i) {
        if (D[i][n + 1] < D[r][n + 1]) r = i;
    }
    if (D[r][n + 1] < -EPS) {
        pivot(r, n);
        if (!simplex(1) || D[m + 1][n + 1] < -1e-7) {
            LPResult res;
            res.feasible = false;
            return res;
        }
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
    if (!simplex(2)) {
        LPResult res;
        res.feasible = true;
        res.bounded = false;
        return res;
    }
    LPResult res;
    res.feasible = true;
    res.bounded = true;
    res.x.assign(n, 0.0);
    for (int i = 0; i < m; ++i) {
        if (B[i] >= 0 && B[i] < n) res.x[B[i]] = max(0.0, D[i][n + 1]);
    }
    res.val = D[m][n + 1];
    return res;
}

struct Digraph {
    int n;
    vector<uint32_t> out, in, adj;
    Digraph(int n_) : n(n_), out(n_, 0), in(n_, 0), adj(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
        adj[u] |= (1u << v);
        adj[v] |= (1u << u);
    }
    uint32_t closed_out(uint32_t mask) const {
        uint32_t res = mask;
        for (int u = 0; u < n; ++u) if ((mask >> u) & 1u) res |= out[u];
        return res;
    }
    uint32_t two_out(uint32_t mask) const {
        return closed_out(closed_out(mask));
    }
    bool is_indep(uint32_t mask) const {
        for (int u = 0; u < n; ++u) if (((mask >> u) & 1u) && (adj[u] & mask)) return false;
        return true;
    }
    bool is_mis(uint32_t mask) const {
        if (!is_indep(mask)) return false;
        uint32_t dom = mask;
        for (int u = 0; u < n; ++u) if ((mask >> u) & 1u) dom |= adj[u];
        return dom == ((1u << n) - 1u);
    }
    vector<uint32_t> all_nonempty_indep() const {
        vector<uint32_t> res;
        uint32_t full = 1u << n;
        for (uint32_t m = 1; m < full; ++m) if (is_indep(m)) res.push_back(m);
        return res;
    }
    vector<uint32_t> all_mis() const {
        vector<uint32_t> res;
        for (uint32_t m : all_nonempty_indep()) if (is_mis(m)) res.push_back(m);
        return res;
    }
};

inline int popcnt(uint32_t x) { return __builtin_popcount(x); }
inline double sgn(double x) { return (x > 1e-12) ? 1.0 : ((x < -1e-12) ? -1.0 : 0.0); }

double eval_game(int gid, uint32_t I, uint32_t J,
                 uint32_t NpI, uint32_t NpJ, uint32_t N2I, uint32_t N2J) {
    int szI = popcnt(I), szJ = popcnt(J);
    switch (gid) {
        case 0: // subset_cov
            return ((J & ~NpI) == 0 ? 1.0 : 0.0) - ((I & ~NpJ) == 0 ? 1.0 : 0.0);
        case 1: // hit_frac
            return (double)popcnt(NpI & J) / szJ - (double)popcnt(NpJ & I) / szI;
        case 2: // hit_frac_sign
            return sgn((double)popcnt(NpI & J) / szJ - (double)popcnt(NpJ & I) / szI);
        case 3: { // 2cov_lex_subset
            double t1 = ((J & ~N2I) == 0 ? 1.0 : 0.0) - ((I & ~N2J) == 0 ? 1.0 : 0.0);
            double t2 = ((J & ~NpI) == 0 ? 1.0 : 0.0) - ((I & ~NpJ) == 0 ? 1.0 : 0.0);
            return 10.0 * t1 + t2;
        }
    }
    return 0.0;
}

struct CheckRes {
    bool ok = true;
    double worst_cov = 1.0;
    double best_cov = 1.0;
    double max_nonqk = 0.0;
    double min_nonqk = 0.0;
    vector<double> witness_p;
    vector<uint32_t> F;
};

CheckRes check_graph(const Digraph& D, int gid, bool use_mis) {
    CheckRes out;
    out.F = use_mis ? D.all_mis() : D.all_nonempty_indep();
    int K = (int)out.F.size();
    if (K == 0 || K > 100) { out.ok = false; return out; }

    vector<uint32_t> Np(K), N2(K);
    vector<bool> isQK(K);
    for (int i = 0; i < K; ++i) {
        Np[i] = D.closed_out(out.F[i]);
        N2[i] = D.two_out(out.F[i]);
        isQK[i] = (N2[i] == ((1u << D.n) - 1u));
    }

    vector<vector<double>> G(K, vector<double>(K, 0.0));
    for (int i = 0; i < K; ++i) {
        for (int j = i + 1; j < K; ++j) {
            double val = eval_game(gid, out.F[i], out.F[j], Np[i], Np[j], N2[i], N2[j]);
            G[i][j] = val;
            G[j][i] = -val;
        }
    }

    vector<vector<double>> A;
    vector<double> b;
    vector<double> r1(K, 1.0), r2(K, -1.0);
    A.push_back(r1); b.push_back(1.0);
    A.push_back(r2); b.push_back(-1.0);
    for (int j = 0; j < K; ++j) {
        vector<double> row(K, 0.0);
        for (int i = 0; i < K; ++i) row[i] = -G[i][j];
        A.push_back(row);
        b.push_back(1e-9);
    }

    // Worst coverage across all NE
    for (int v = 0; v < D.n; ++v) {
        vector<double> c(K, 0.0);
        for (int i = 0; i < K; ++i) if ((Np[i] >> v) & 1u) c[i] = -1.0;
        auto res = solve_lp_max(A, b, c);
        if (!res.feasible || !res.bounded) { out.ok = false; return out; }
        double cov = -res.val;
        if (cov < out.worst_cov) {
            out.worst_cov = cov;
            out.witness_p = res.x;
        }
    }

    // Max non-QK mass across all NE
    bool any_nonqk = false;
    vector<double> c_max(K, 0.0), c_min(K, 0.0);
    for (int i = 0; i < K; ++i) {
        if (!isQK[i]) { c_max[i] = 1.0; c_min[i] = -1.0; any_nonqk = true; }
    }
    if (any_nonqk) {
        auto rmax = solve_lp_max(A, b, c_max);
        if (!rmax.feasible || !rmax.bounded) { out.ok = false; return out; }
        out.max_nonqk = max(0.0, rmax.val);
        if (out.max_nonqk > 1e-5) out.witness_p = rmax.x;

        auto rmin = solve_lp_max(A, b, c_min);
        if (!rmin.feasible || !rmin.bounded) { out.ok = false; return out; }
        out.min_nonqk = max(0.0, -rmin.val);
    }

    // Best coverage across all NE (only compute if worst_cov < 0.5)
    if (out.worst_cov < 0.5 - 1e-6) {
        vector<vector<double>> A2;
        vector<double> b2;
        for (size_t i = 0; i < A.size(); ++i) {
            auto row = A[i];
            row.push_back(0.0);
            A2.push_back(row);
            b2.push_back(b[i]);
        }
        for (int v = 0; v < D.n; ++v) {
            vector<double> row(K + 1, 0.0);
            row[K] = 1.0;
            for (int i = 0; i < K; ++i) if ((Np[i] >> v) & 1u) row[i] = -1.0;
            A2.push_back(row);
            b2.push_back(0.0);
        }
        vector<double> c2(K + 1, 0.0);
        c2[K] = 1.0;
        auto res = solve_lp_max(A2, b2, c2);
        if (res.feasible && res.bounded) out.best_cov = res.val;
    } else {
        out.best_cov = out.worst_cov;
    }
    return out;
}

void print_digraph(const Digraph& D) {
    cout << "  Digraph n=" << D.n << " arcs: ";
    for (int u = 0; u < D.n; ++u) {
        for (int v = 0; v < D.n; ++v) {
            if ((D.out[u] >> v) & 1u) cout << u << "->" << v << " ";
        }
    }
    cout << "\n";
}

void print_witness(const Digraph& D, const CheckRes& cr) {
    cout << "  worst_cov=" << cr.worst_cov << " best_cov=" << cr.best_cov
         << " min_nonqk=" << cr.min_nonqk << " max_nonqk=" << cr.max_nonqk << "\n";
    cout << "  NE support:\n";
    for (size_t i = 0; i < cr.F.size(); ++i) {
        if (i < cr.witness_p.size() && cr.witness_p[i] > 1e-6) {
            uint32_t m = cr.F[i];
            bool qk = (D.two_out(m) == ((1u << D.n) - 1u));
            cout << "    p=" << fixed << setprecision(4) << cr.witness_p[i] << " I={";
            bool first = true;
            for (int u = 0; u < D.n; ++u) if ((m >> u) & 1u) {
                if (!first) cout << ",";
                cout << u;
                first = false;
            }
            cout << "} QK=" << (qk ? "YES" : "NO") << " N+={";
            uint32_t np = D.closed_out(m);
            first = true;
            for (int u = 0; u < D.n; ++u) if ((np >> u) & 1u) {
                if (!first) cout << ",";
                cout << u;
                first = false;
            }
            cout << "}\n";
        }
    }
}

int main() {
    const char* gnames[4] = {"subset_cov", "hit_frac", "hit_frac_sign", "2cov_lex_subset"};
    const double TOL = 1e-5;

    // 1. Exhaustive n=4 (all 4096 labeled digraphs)
    cout << "=== PHASE 1: Exhaustive n=4 (all 4096 digraphs) on I*(D) ===\n";
    for (int gid = 0; gid < 4; ++gid) {
        int fail_cov = 0, fail_best_cov = 0, fail_nonqk = 0, fail_exists_qk = 0;
        double min_wc = 1.0, max_nq = 0.0;
        bool printed = false;
        for (uint32_t code = 0; code < 4096; ++code) {
            Digraph D(4);
            int bit = 0;
            for (int u = 0; u < 4; ++u) {
                for (int v = 0; v < 4; ++v) {
                    if (u == v) continue;
                    if ((code >> bit) & 1u) D.add_arc(u, v);
                    bit++;
                }
            }
            auto cr = check_graph(D, gid, false);
            if (!cr.ok) continue;
            min_wc = min(min_wc, cr.worst_cov);
            max_nq = max(max_nq, cr.max_nonqk);
            if (cr.worst_cov < 0.5 - TOL) {
                fail_cov++;
                if (cr.best_cov < 0.5 - TOL) fail_best_cov++;
                if (!printed) {
                    cout << "[COUNTEREXAMPLE COV] " << gnames[gid] << ":\n";
                    print_digraph(D);
                    print_witness(D, cr);
                    printed = true;
                }
            }
            if (cr.max_nonqk > TOL) {
                fail_nonqk++;
                if (cr.min_nonqk > TOL) fail_exists_qk++;
                if (!printed) {
                    cout << "[COUNTEREXAMPLE NON-QK] " << gnames[gid] << ":\n";
                    print_digraph(D);
                    print_witness(D, cr);
                    printed = true;
                }
            }
        }
        cout << left << setw(18) << gnames[gid]
             << " min_wc=" << fixed << setprecision(4) << min_wc
             << " max_nq=" << max_nq
             << " failCov=" << fail_cov << " (best=" << fail_best_cov << ")"
             << " failNonQK=" << fail_nonqk << " (exists=" << fail_exists_qk << ")\n";
    }

    // 2. Random digraphs n=5,6,7,8 (2000 graphs total across densities)
    cout << "\n=== PHASE 2: Random digraphs n=5..8 (2000 graphs) on I*(D) and MIS(D) ===\n";
    mt19937 rng(12345);
    vector<Digraph> rgs;
    for (int n : {5, 6, 7, 8}) {
        for (double p : {0.15, 0.28, 0.45}) {
            for (int dig : {0, 1}) {
                int cnt = (n <= 6) ? 100 : (n == 7 ? 70 : 40);
                uniform_real_distribution<double> U(0.0, 1.0);
                for (int k = 0; k < cnt; ++k) {
                    Digraph D(n);
                    for (int u = 0; u < n; ++u) {
                        for (int v = u + 1; v < n; ++v) {
                            if (dig) {
                                if (U(rng) < p) D.add_arc(u, v);
                                if (U(rng) < p) D.add_arc(v, u);
                            } else {
                                double r = U(rng);
                                if (r < p) D.add_arc(u, v);
                                else if (r < 2.0 * p) D.add_arc(v, u);
                            }
                        }
                    }
                    rgs.push_back(D);
                }
            }
        }
    }
    cout << "Generated " << rgs.size() << " random digraphs.\n";

    for (bool use_mis : {false, true}) {
        cout << "--- Family: " << (use_mis ? "MIS(D)" : "I*(D)") << " ---\n";
        for (int gid = 0; gid < 4; ++gid) {
            int tested = 0, fail_cov = 0, fail_best_cov = 0, fail_nonqk = 0, fail_exists_qk = 0;
            double min_wc = 1.0, max_nq = 0.0;
            bool printed_cov = false, printed_nq = false;
            for (const auto& D : rgs) {
                auto cr = check_graph(D, gid, use_mis);
                if (!cr.ok) continue;
                tested++;
                min_wc = min(min_wc, cr.worst_cov);
                max_nq = max(max_nq, cr.max_nonqk);
                if (cr.worst_cov < 0.5 - TOL) {
                    fail_cov++;
                    if (cr.best_cov < 0.5 - TOL) fail_best_cov++;
                    if (!printed_cov) {
                        cout << "  [CE COV] " << gnames[gid] << ":\n";
                        print_digraph(D);
                        print_witness(D, cr);
                        printed_cov = true;
                    }
                }
                if (cr.max_nonqk > TOL) {
                    fail_nonqk++;
                    if (cr.min_nonqk > TOL) fail_exists_qk++;
                    if (!printed_nq) {
                        cout << "  [CE NON-QK] " << gnames[gid] << ":\n";
                        print_digraph(D);
                        print_witness(D, cr);
                        printed_nq = true;
                    }
                }
            }
            cout << left << setw(18) << gnames[gid]
                 << " tested=" << setw(5) << tested
                 << " min_wc=" << fixed << setprecision(4) << min_wc
                 << " max_nq=" << max_nq
                 << " failCov=" << fail_cov << " (best=" << fail_best_cov << ")"
                 << " failNonQK=" << fail_nonqk << " (exists=" << fail_exists_qk << ")\n";
        }
    }
    return 0;
}
