#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <utility>
#include <vector>

using namespace std;

struct LPResult {
    bool feasible;
    double obj;
    vector<double> x;
};

struct Simplex {
    int m, n;
    vector<vector<double>> T;
    vector<int> B, N;
    static constexpr double EPS = 1e-10;

    void pivot(int r, int s) {
        double inv = 1.0 / T[r][s];
        for (int i = 0; i <= m + 1; ++i) {
            if (i == r) continue;
            double f = T[i][s] * inv;
            if (fabs(f) < 1e-18) continue;
            for (int j = 0; j <= n + 1; ++j) if (j != s) T[i][j] -= f * T[r][j];
        }
        for (int j = 0; j <= n + 1; ++j) if (j != s) T[r][j] *= inv;
        for (int i = 0; i <= m + 1; ++i) if (i != r) T[i][s] *= -inv;
        T[r][s] = inv;
        swap(B[r], N[s]);
    }

    bool simplex_phase(int phase) {
        int x = (phase == 1 ? m + 1 : m);
        while (true) {
            int s = -1;
            for (int j = 0; j <= n; ++j) {
                if (phase == 2 && N[j] == -1) continue;
                if (s == -1 || T[x][j] < T[x][s] - EPS ||
                    (fabs(T[x][j] - T[x][s]) <= EPS && N[j] < N[s])) s = j;
            }
            if (T[x][s] >= -EPS) return true;
            int r = -1;
            for (int i = 0; i < m; ++i) {
                if (T[i][s] <= EPS) continue;
                if (r == -1) r = i;
                else {
                    double lhs = T[i][n + 1] / T[i][s];
                    double rhs = T[r][n + 1] / T[r][s];
                    if (lhs < rhs - EPS || (fabs(lhs - rhs) <= EPS && B[i] < B[r])) r = i;
                }
            }
            if (r == -1) return false;
            pivot(r, s);
        }
    }

    LPResult solve(const vector<vector<double>>& A, const vector<double>& b, const vector<double>& c) {
        m = (int)A.size();
        n = (int)c.size();
        T.assign(m + 2, vector<double>(n + 2, 0.0));
        B.resize(m);
        N.resize(n + 1);
        for (int i = 0; i < m; ++i) {
            for (int j = 0; j < n; ++j) T[i][j] = A[i][j];
            T[i][n] = -1.0;
            T[i][n + 1] = b[i];
            B[i] = n + i;
        }
        for (int j = 0; j < n; ++j) { T[m][j] = -c[j]; N[j] = j; }
        N[n] = -1;
        T[m + 1][n] = 1.0;

        int r = 0;
        for (int i = 1; i < m; ++i) if (T[i][n + 1] < T[r][n + 1]) r = i;
        if (T[r][n + 1] < -EPS) {
            pivot(r, n);
            if (!simplex_phase(1) || T[m + 1][n + 1] < -EPS) return {false, 0.0, {}};
            for (int i = 0; i < m; ++i) {
                if (B[i] == -1) {
                    int s = -1;
                    for (int j = 0; j <= n; ++j) {
                        if (s == -1 || T[i][j] < T[i][s] - EPS ||
                            (fabs(T[i][j] - T[i][s]) <= EPS && N[j] < N[s])) s = j;
                    }
                    pivot(i, s);
                }
            }
        }
        if (!simplex_phase(2)) return {false, 0.0, {}};
        vector<double> x(n, 0.0);
        for (int i = 0; i < m; ++i) if (B[i] >= 0 && B[i] < n) x[B[i]] = T[i][n + 1];
        return {true, T[m][n + 1], x};
    }
};

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool is_sc() const {
        for (int s = 0; s < n; ++s) {
            uint32_t vis = (1u << s), q = vis;
            while (q) {
                uint32_t nq = 0;
                for (int u = 0; u < n; ++u) if (q & (1u << u)) nq |= out[u];
                nq &= ~vis;
                vis |= nq;
                q = nq;
            }
            if (vis != ((1u << n) - 1)) return false;
        }
        return true;
    }
};

vector<uint32_t> all_qks(const Digraph& D) {
    int n = D.n;
    uint32_t full = (1u << n) - 1;
    vector<uint32_t> res;
    for (uint32_t m = 1; m <= full; ++m) {
        bool indep = true;
        uint32_t np = m;
        for (int u = 0; u < n; ++u) {
            if (m & (1u << u)) {
                if (D.out[u] & m) { indep = false; break; }
                np |= D.out[u];
            }
        }
        if (!indep) continue;
        uint32_t npp = np;
        for (int u = 0; u < n; ++u) if (np & (1u << u)) npp |= D.out[u];
        if (npp == full) res.push_back(m);
    }
    return res;
}

struct StrongSimInterval {
    bool feasible;
    double p_min, p_max;
};

StrongSimInterval strongsim_interval(const Digraph& D, int c) {
    auto qks = all_qks(D);
    int k = (int)qks.size(), n = D.n;
    if (k == 0) return {false, 0, 0};
    vector<vector<double>> A;
    vector<double> b;
    A.push_back(vector<double>(k, 1.0)); b.push_back(1.0);
    A.push_back(vector<double>(k, -1.0)); b.push_back(-1.0);
    for (int v = 0; v < n; ++v) {
        vector<double> r_in(k, 0.0), r_cov(k, 0.0);
        for (int j = 0; j < k; ++j) {
            if (qks[j] & (1u << v)) r_in[j] = 1.0;
            uint32_t np = qks[j];
            for (int u = 0; u < n; ++u) if (qks[j] & (1u << u)) np |= D.out[u];
            if (np & (1u << v)) r_cov[j] = -1.0;
        }
        A.push_back(r_in); b.push_back(0.5);
        A.push_back(r_cov); b.push_back(-0.5);
    }
    vector<double> obj_pos(k, 0.0), obj_neg(k, 0.0);
    for (int j = 0; j < k; ++j) {
        if (qks[j] & (1u << c)) { obj_pos[j] = 1.0; obj_neg[j] = -1.0; }
    }
    Simplex sp;
    auto rmax = sp.solve(A, b, obj_pos);
    if (!rmax.feasible) return {false, 0, 0};
    auto rmin = sp.solve(A, b, obj_neg);
    return {true, -rmin.obj, rmax.obj};
}

bool has_zero_c_split(const Digraph& D, int c) {
    int n = D.n;
    uint32_t full = (1u << n) - 1;
    uint32_t vc = full ^ (1u << c);
    uint32_t need_alpha = vc & ~D.out[c];
    uint32_t need_beta = vc;

    vector<uint32_t> qa, qb;
    for (uint32_t m = 0; m <= vc; ++m) {
        if (m & (1u << c)) continue;
        bool indep = true;
        uint32_t np = m;
        for (int u = 0; u < n; ++u) {
            if (m & (1u << u)) {
                if (D.out[u] & m) { indep = false; break; }
                np |= (D.out[u] & vc);
            }
        }
        if (!indep) continue;
        uint32_t npp = np;
        for (int u = 0; u < n; ++u) if (np & (1u << u)) npp |= (D.out[u] & vc);
        if ((npp & need_alpha) == need_alpha) qa.push_back(m);
        if ((npp & need_beta) == need_beta) qb.push_back(m);
    }
    int ka = (int)qa.size(), kb = (int)qb.size();
    if (ka == 0 || kb == 0) return false;
    int K = ka + kb;
    vector<vector<double>> A;
    vector<double> b;
    auto add_eq = [&](const vector<double>& row, double rhs) {
        A.push_back(row); b.push_back(rhs);
        vector<double> neg(K);
        for (int i = 0; i < K; ++i) neg[i] = -row[i];
        A.push_back(neg); b.push_back(-rhs);
    };
    {
        vector<double> ra(K, 0.0), rb(K, 0.0);
        for (int i = 0; i < ka; ++i) ra[i] = 1.0;
        for (int i = 0; i < kb; ++i) rb[ka + i] = 1.0;
        add_eq(ra, 0.5);
        add_eq(rb, 0.5);
    }
    for (int v = 0; v < n; ++v) {
        if (v == c) continue;
        vector<double> r_in(K, 0.0), r_cov(K, 0.0);
        for (int i = 0; i < ka; ++i) {
            if (qa[i] & (1u << v)) r_in[i] = 1.0;
            uint32_t np = qa[i];
            for (int u = 0; u < n; ++u) if (qa[i] & (1u << u)) np |= (D.out[u] & vc);
            if (np & (1u << v)) r_cov[i] = -1.0;
        }
        for (int i = 0; i < kb; ++i) {
            if (qb[i] & (1u << v)) r_in[ka + i] = 1.0;
            uint32_t np = qb[i];
            for (int u = 0; u < n; ++u) if (qb[i] & (1u << u)) np |= (D.out[u] & vc);
            if (np & (1u << v)) r_cov[ka + i] = -1.0;
        }
        A.push_back(r_in); b.push_back(0.5);
        A.push_back(r_cov); b.push_back(-0.5);
    }
    Simplex sp;
    vector<double> zero(K, 0.0);
    return sp.solve(A, b, zero).feasible;
}

int main() {
    mt19937 rng(42);
    cout << "=== Probing StrongSim(D) feasible interval I(D, c) & zero-c split ===\n";
    int total_sc = 0, pmin_gt_0 = 0, pmax_lt_half = 0, zero_c_fails = 0;

    for (int n = 3; n <= 7; ++n) {
        int trials = (n <= 5 ? 300 : 150);
        int sc_cnt = 0, pmin_pos = 0, pmax_low = 0, zc_fail = 0;
        for (int t = 0; t < trials; ++t) {
            Digraph D(n);
            for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
            int extra = rng() % (n * (n - 1) / 2);
            for (int e = 0; e < extra; ++e) {
                int u = rng() % n, v = rng() % n;
                if (u != v && !(D.out[u] & (1u << v)) && !(D.out[v] & (1u << u))) D.add_arc(u, v);
            }
            if (!D.is_sc()) continue;
            sc_cnt++;
            total_sc++;
            for (int c = 0; c < n; ++c) {
                auto iv = strongsim_interval(D, c);
                if (!iv.feasible) { cout << "UNEXPECTED StrongSim FAIL at n=" << n << "\n"; return 1; }
                if (iv.p_min > 1e-6) { pmin_pos++; pmin_gt_0++; }
                if (iv.p_max < 0.5 - 1e-6) { pmax_low++; pmax_lt_half++; }
                if (!has_zero_c_split(D, c)) {
                    zc_fail++;
                    zero_c_fails++;
                    if (zero_c_fails <= 5) {
                        cout << "  zero-c split FAIL: n=" << n << " c=" << c
                             << " I=[" << iv.p_min << "," << iv.p_max << "] arcs:";
                        for (int u = 0; u < n; ++u)
                            for (int v = 0; v < n; ++v)
                                if (D.out[u] & (1u << v)) cout << " " << u << "->" << v;
                        cout << "\n";
                    }
                }
            }
        }
        cout << "n=" << n << ": sc=" << sc_cnt
             << ", (v with p_min>0)=" << pmin_pos
             << ", (v with p_max<0.5)=" << pmax_low
             << ", zero_c_split_fails=" << zc_fail << "\n";
    }
    cout << "TOTAL: sc=" << total_sc
         << ", p_min>0=" << pmin_gt_0
         << ", p_max<0.5=" << pmax_lt_half
         << ", zero_c_split_fails=" << zero_c_fails << "\n";
    return 0;
}
