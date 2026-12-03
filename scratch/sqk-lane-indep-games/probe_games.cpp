#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <limits>
#include <numeric>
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
    string name;
    int n;
    vector<uint32_t> out;
    vector<uint32_t> in;
    vector<uint32_t> adj;

    Digraph(string nm, int n_) : name(nm), n(n_), out(n_, 0), in(n_, 0), adj(n_, 0) {}

    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
        adj[u] |= (1u << v);
        adj[v] |= (1u << u);
    }

    uint32_t closed_out(uint32_t mask) const {
        uint32_t res = mask;
        for (int u = 0; u < n; ++u) {
            if ((mask >> u) & 1u) res |= out[u];
        }
        return res;
    }

    uint32_t two_out(uint32_t mask) const {
        uint32_t c1 = closed_out(mask);
        return closed_out(c1);
    }

    bool is_indep(uint32_t mask) const {
        for (int u = 0; u < n; ++u) {
            if (((mask >> u) & 1u) && (adj[u] & mask)) return false;
        }
        return true;
    }

    bool is_mis(uint32_t mask) const {
        if (!is_indep(mask)) return false;
        uint32_t dom = mask;
        for (int u = 0; u < n; ++u) {
            if ((mask >> u) & 1u) dom |= adj[u];
        }
        return dom == ((1u << n) - 1u);
    }

    bool is_qk(uint32_t mask) const {
        return is_indep(mask) && (two_out(mask) == ((1u << n) - 1u));
    }

    vector<uint32_t> all_nonempty_indep() const {
        vector<uint32_t> res;
        uint32_t full = 1u << n;
        for (uint32_t m = 1; m < full; ++m) {
            if (is_indep(m)) res.push_back(m);
        }
        return res;
    }

    vector<uint32_t> all_mis() const {
        vector<uint32_t> res;
        for (uint32_t m : all_nonempty_indep()) {
            if (is_mis(m)) res.push_back(m);
        }
        return res;
    }

    vector<uint32_t> all_qks() const {
        vector<uint32_t> res;
        for (uint32_t m : all_nonempty_indep()) {
            if (is_qk(m)) res.push_back(m);
        }
        return res;
    }
};

Digraph make_circulant(const string& name, int n, const vector<int>& jumps) {
    Digraph D(name, n);
    for (int i = 0; i < n; ++i) {
        for (int j : jumps) {
            D.add_arc(i, (i + j) % n);
        }
    }
    return D;
}

vector<Digraph> build_benchmark_digraphs() {
    vector<Digraph> gs;
    gs.push_back(make_circulant("C5", 5, {1}));
    {
        Digraph D("C3+sinks", 6);
        D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
        D.add_arc(0, 3); D.add_arc(1, 4); D.add_arc(2, 5);
        gs.push_back(D);
    }
    {
        Digraph D("C3+sources", 6);
        D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
        D.add_arc(3, 0); D.add_arc(4, 1); D.add_arc(5, 2);
        gs.push_back(D);
    }
    {
        Digraph D("digon+C3_n6", 6);
        D.add_arc(1, 2); D.add_arc(2, 3); D.add_arc(3, 1);
        D.add_arc(4, 5); D.add_arc(5, 4);
        D.add_arc(0, 1); D.add_arc(0, 2); D.add_arc(0, 3);
        D.add_arc(4, 0); D.add_arc(5, 0);
        D.add_arc(1, 4); D.add_arc(2, 4); D.add_arc(3, 4);
        gs.push_back(D);
    }
    {
        Digraph D("C3+C3", 6);
        D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
        D.add_arc(3, 4); D.add_arc(4, 5); D.add_arc(5, 3);
        gs.push_back(D);
    }
    gs.push_back(make_circulant("C6(1)", 6, {1}));
    gs.push_back(make_circulant("C6(1,2)", 6, {1, 2}));
    gs.push_back(make_circulant("Paley_T7", 7, {1, 2, 4}));
    {
        Digraph D("C3_blocker_n7", 7);
        D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
        D.add_arc(3, 0); D.add_arc(3, 1); D.add_arc(3, 2);
        D.add_arc(4, 5); D.add_arc(5, 6); D.add_arc(6, 4);
        D.add_arc(4, 3); D.add_arc(5, 3); D.add_arc(6, 3);
        D.add_arc(0, 4); D.add_arc(1, 5); D.add_arc(2, 6);
        gs.push_back(D);
    }
    gs.push_back(make_circulant("C7(1,2)", 7, {1, 2}));
    gs.push_back(make_circulant("C9(1,4)", 9, {1, 4}));
    gs.push_back(make_circulant("C11(1,3,4,5)", 11, {1, 3, 4, 5}));
    {
        Digraph D("q->T7+digon", 10);
        for (int i = 0; i < 7; ++i) {
            for (int j : {1, 2, 4}) D.add_arc(1 + i, 1 + (i + j) % 7);
        }
        for (int i = 1; i <= 7; ++i) D.add_arc(0, i);
        D.add_arc(8, 9); D.add_arc(9, 8);
        D.add_arc(8, 0); D.add_arc(9, 0);
        for (int i = 1; i <= 7; ++i) D.add_arc(i, 8);
        gs.push_back(D);
    }

    mt19937 rng(42);
    auto add_rand = [&](const string& tag, int n, double p_arc, bool allow_digon, int count) {
        uniform_real_distribution<double> U(0.0, 1.0);
        for (int k = 0; k < count; ++k) {
            Digraph D(tag + "_" + to_string(k), n);
            for (int u = 0; u < n; ++u) {
                for (int v = u + 1; v < n; ++v) {
                    if (allow_digon) {
                        if (U(rng) < p_arc) D.add_arc(u, v);
                        if (U(rng) < p_arc) D.add_arc(v, u);
                    } else {
                        double r = U(rng);
                        if (r < p_arc) D.add_arc(u, v);
                        else if (r < 2.0 * p_arc) D.add_arc(v, u);
                    }
                }
            }
            gs.push_back(D);
        }
    };
    add_rand("rand_ori_n5", 5, 0.30, false, 15);
    add_rand("rand_gen_n5", 5, 0.35, true, 15);
    add_rand("rand_ori_n6", 6, 0.30, false, 20);
    add_rand("rand_gen_n6", 6, 0.35, true, 20);
    add_rand("rand_ori_n7", 7, 0.32, false, 15);
    add_rand("rand_gen_n7", 7, 0.35, true, 15);

    return gs;
}

inline int popcnt(uint32_t x) { return __builtin_popcount(x); }
inline double sgn(double x) { return (x > 1e-12) ? 1.0 : ((x < -1e-12) ? -1.0 : 0.0); }

struct GameDef {
    string name;
    int id;
};

double eval_game(int gid, const Digraph& D, uint32_t I, uint32_t J,
                 uint32_t NpI, uint32_t NpJ, uint32_t N2I, uint32_t N2J) {
    uint32_t outI = NpI & ~I;
    uint32_t outJ = NpJ & ~J;
    int szI = popcnt(I), szJ = popcnt(J);
    switch (gid) {
        case 0:
            return ((J & ~NpI) == 0 ? 1.0 : 0.0) - ((I & ~NpJ) == 0 ? 1.0 : 0.0);
        case 1:
            return ((NpI & J) != 0 ? 1.0 : 0.0) - ((NpJ & I) != 0 ? 1.0 : 0.0);
        case 2:
            return ((outI & J) != 0 ? 1.0 : 0.0) - ((outJ & I) != 0 ? 1.0 : 0.0);
        case 3:
            return ((outI & (J & ~I)) != 0 ? 1.0 : 0.0) - ((outJ & (I & ~J)) != 0 ? 1.0 : 0.0);
        case 4:
            return (double)popcnt(NpI & J) - (double)popcnt(NpJ & I);
        case 5:
            return sgn((double)popcnt(NpI & J) - (double)popcnt(NpJ & I));
        case 6:
            return (double)popcnt(NpI & J) / szJ - (double)popcnt(NpJ & I) / szI;
        case 7:
            return (double)popcnt(outI & J) / szJ - (double)popcnt(outJ & I) / szI;
        case 8:
            return sgn((double)popcnt(NpI & J) / szJ - (double)popcnt(NpJ & I) / szI);
        case 9: {
            int s = 0;
            for (int u = 0; u < D.n; ++u) if ((I >> u) & 1u) {
                s += popcnt(D.out[u] & J) - popcnt(D.in[u] & J);
            }
            return (double)s;
        }
        case 10: {
            int s = 0;
            for (int u = 0; u < D.n; ++u) if ((I >> u) & 1u) {
                s += popcnt(D.out[u] & J) - popcnt(D.in[u] & J);
            }
            return (double)s / (szI * szJ);
        }
        case 11: {
            int s = 0;
            for (int u = 0; u < D.n; ++u) if ((I >> u) & 1u) {
                s += popcnt(D.out[u] & J) - popcnt(D.in[u] & J);
            }
            return sgn((double)s);
        }
        case 12:
            return ((J & ~N2I) == 0 ? 1.0 : 0.0) - ((I & ~N2J) == 0 ? 1.0 : 0.0);
        case 13: {
            double t1 = ((J & ~N2I) == 0 ? 1.0 : 0.0) - ((I & ~N2J) == 0 ? 1.0 : 0.0);
            double t2 = ((NpI & J) != 0 ? 1.0 : 0.0) - ((NpJ & I) != 0 ? 1.0 : 0.0);
            return 10.0 * t1 + t2;
        }
        case 14: {
            double t1 = ((J & ~N2I) == 0 ? 1.0 : 0.0) - ((I & ~N2J) == 0 ? 1.0 : 0.0);
            double t2 = ((J & ~NpI) == 0 ? 1.0 : 0.0) - ((I & ~NpJ) == 0 ? 1.0 : 0.0);
            return 10.0 * t1 + t2;
        }
        case 15: {
            double t1 = ((NpI & J) != 0 ? 1.0 : 0.0) - ((NpJ & I) != 0 ? 1.0 : 0.0);
            double t2 = ((J & ~NpI) == 0 ? 1.0 : 0.0) - ((I & ~NpJ) == 0 ? 1.0 : 0.0);
            return t1 + t2;
        }
        case 16: {
            bool a = ((NpI & J) != 0) && ((outJ & I) == 0);
            bool b = ((NpJ & I) != 0) && ((outI & J) == 0);
            return (a ? 1.0 : 0.0) - (b ? 1.0 : 0.0);
        }
        case 17:
            return sgn((double)popcnt(NpI & ~NpJ) - (double)popcnt(NpJ & ~NpI));
    }
    return 0.0;
}

struct EvalStats {
    double worst_best_NE_cov = 1.0;
    string worst_best_NE_graph;
    double worst_all_NE_cov = 1.0;
    string worst_all_NE_graph;
    double max_min_nonQK = 0.0;
    string worst_min_nonQK_graph;
    double max_max_nonQK = 0.0;
    string worst_max_nonQK_graph;
    int fail_best_cov = 0;
    int fail_all_cov = 0;
    int fail_exists_QK_NE = 0;
    int fail_all_QK_NE = 0;
    int tested = 0;
};

void analyze_game_on_family(const vector<Digraph>& gs, int gid, int fam_mode, EvalStats& st) {
    const double TOL = 1e-6;
    for (const auto& D : gs) {
        vector<uint32_t> F;
        if (fam_mode == 0) F = D.all_nonempty_indep();
        else if (fam_mode == 1) F = D.all_mis();
        else F = D.all_qks();
        int K = (int)F.size();
        if (K == 0 || K > 160) continue;
        st.tested++;

        vector<uint32_t> Np(K), N2(K);
        vector<bool> isQK(K);
        for (int i = 0; i < K; ++i) {
            Np[i] = D.closed_out(F[i]);
            N2[i] = D.two_out(F[i]);
            isQK[i] = (N2[i] == ((1u << D.n) - 1u));
        }

        vector<vector<double>> G(K, vector<double>(K, 0.0));
        for (int i = 0; i < K; ++i) {
            for (int j = i + 1; j < K; ++j) {
                double val = eval_game(gid, D, F[i], F[j], Np[i], Np[j], N2[i], N2[j]);
                G[i][j] = val;
                G[j][i] = -val;
            }
        }

        auto make_ne_constraints = [&](int extra_vars) {
            vector<vector<double>> A;
            vector<double> b;
            vector<double> r1(K + extra_vars, 0.0), r2(K + extra_vars, 0.0);
            for (int i = 0; i < K; ++i) { r1[i] = 1.0; r2[i] = -1.0; }
            A.push_back(r1); b.push_back(1.0);
            A.push_back(r2); b.push_back(-1.0);
            for (int j = 0; j < K; ++j) {
                vector<double> row(K + extra_vars, 0.0);
                for (int i = 0; i < K; ++i) row[i] = -G[i][j];
                A.push_back(row);
                b.push_back(1e-9);
            }
            return make_pair(A, b);
        };

        {
            auto [A, b] = make_ne_constraints(1);
            for (int v = 0; v < D.n; ++v) {
                vector<double> row(K + 1, 0.0);
                row[K] = 1.0;
                for (int i = 0; i < K; ++i) {
                    if ((Np[i] >> v) & 1u) row[i] = -1.0;
                }
                A.push_back(row);
                b.push_back(0.0);
            }
            vector<double> c(K + 1, 0.0);
            c[K] = 1.0;
            auto res = solve_lp_max(A, b, c);
            if (!res.feasible) {
                cerr << "WARNING: NE infeasible on " << D.name << " gid=" << gid << "\n";
                continue;
            }
            double best_cov = res.val;
            if (best_cov < st.worst_best_NE_cov) {
                st.worst_best_NE_cov = best_cov;
                st.worst_best_NE_graph = D.name;
            }
            if (best_cov < 0.5 - TOL) st.fail_best_cov++;
        }

        {
            double worst_v_cov = 1.0;
            auto [A, b] = make_ne_constraints(0);
            for (int v = 0; v < D.n; ++v) {
                vector<double> c(K, 0.0);
                for (int i = 0; i < K; ++i) {
                    if ((Np[i] >> v) & 1u) c[i] = -1.0;
                }
                auto res = solve_lp_max(A, b, c);
                if (res.feasible) {
                    worst_v_cov = min(worst_v_cov, -res.val);
                }
            }
            if (worst_v_cov < st.worst_all_NE_cov) {
                st.worst_all_NE_cov = worst_v_cov;
                st.worst_all_NE_graph = D.name;
            }
            if (worst_v_cov < 0.5 - TOL) st.fail_all_cov++;
        }

        if (fam_mode != 2) {
            auto [A, b] = make_ne_constraints(0);
            vector<double> c_max(K, 0.0), c_min(K, 0.0);
            bool any_nonqk = false;
            for (int i = 0; i < K; ++i) {
                if (!isQK[i]) {
                    c_max[i] = 1.0;
                    c_min[i] = -1.0;
                    any_nonqk = true;
                }
            }
            if (any_nonqk) {
                auto rmin = solve_lp_max(A, b, c_min);
                double min_nq = rmin.feasible ? max(0.0, -rmin.val) : 1.0;
                if (min_nq > st.max_min_nonQK) {
                    st.max_min_nonQK = min_nq;
                    st.worst_min_nonQK_graph = D.name;
                }
                if (min_nq > TOL) st.fail_exists_QK_NE++;

                auto rmax = solve_lp_max(A, b, c_max);
                double max_nq = rmax.feasible ? max(0.0, rmax.val) : 1.0;
                if (max_nq > st.max_max_nonQK) {
                    st.max_max_nonQK = max_nq;
                    st.worst_max_nonQK_graph = D.name;
                }
                if (max_nq > TOL) st.fail_all_QK_NE++;
            }
        }
    }
}

int main() {
    auto gs = build_benchmark_digraphs();
    cout << "Loaded " << gs.size() << " test digraphs.\n\n";

    vector<GameDef> games = {
        {"subset_cov", 0},
        {"hit_any", 1},
        {"hit_strict", 2},
        {"excl_hit", 3},
        {"hit_count_diff", 4},
        {"hit_sign", 5},
        {"hit_frac", 6},
        {"hit_frac_strict", 7},
        {"hit_frac_sign", 8},
        {"arc_balance", 9},
        {"arc_balance_norm", 10},
        {"arc_balance_sign", 11},
        {"dominate_2cov", 12},
        {"2cov_lex_hit", 13},
        {"2cov_lex_subset", 14},
        {"hit_plus_subset", 15},
        {"strong_hit", 16},
        {"Np_asym_sign", 17},
    };

    const char* fam_names[3] = {"I*(D)", "MIS(D)", "Q(D)"};

    for (int fm = 0; fm < 3; ++fm) {
        cout << "==================== FAMILY: " << fam_names[fm] << " ====================\n";
        cout << left << setw(18) << "Game"
             << setw(5) << "N"
             << setw(14) << "bestNE_cov"
             << setw(14) << "worstNE_cov"
             << setw(11) << "failBestC"
             << setw(11) << "failAllC"
             << setw(13) << "maxMinNonQK"
             << setw(13) << "maxMaxNonQK"
             << "worst_cov_graph / worst_nonQK_graph\n";
        cout << string(120, '-') << "\n";
        for (const auto& gd : games) {
            EvalStats st;
            analyze_game_on_family(gs, gd.id, fm, st);
            cout << left << setw(18) << gd.name
                 << setw(5) << st.tested
                 << fixed << setprecision(4)
                 << setw(14) << st.worst_best_NE_cov
                 << setw(14) << st.worst_all_NE_cov
                 << setw(11) << st.fail_best_cov
                 << setw(11) << st.fail_all_cov
                 << setw(13) << st.max_min_nonQK
                 << setw(13) << st.max_max_nonQK
                 << st.worst_all_NE_graph << " / " << st.worst_min_nonQK_graph << "\n";
        }
        cout << "\n";
    }
    return 0;
}
