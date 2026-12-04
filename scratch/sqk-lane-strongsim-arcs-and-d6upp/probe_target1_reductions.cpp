#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>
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

// Check if StrongSim(D) has a solution with c NEVER in Q (p_min == 0)
// AND also test: for any p0 in [0, 0.5], does D admit a "generalized cut-vertex profile"
// (p0 of QKs with c in Q, (0.5-p0) of QKs with c not in Q & 2-dom V\{c} in D-{c},
//  and 0.5 of indep sets in D-{c} 2-dom V\N^+[c])?
// Wait: even simpler! Test if EVERY D with p_min > 0 ALSO satisfies:
// "has a StrongSim(D-{c}) split with alpha (prob q >= 0.5) on 2-dom(V\N^+[c])
//  and beta (prob 1-q <= 0.5) on 2-dom(V\{c})"? We ALREADY tested q=0.5, 1-q=0.5 -> 0 fails!
// NOW TEST: what if we require Pr_alpha[c in N^+(Q)] + Pr_beta[c in N^+(Q)]?
// Wait: for a general cut-vertex D = D_1 v_c D_2, we want to know:
//   Does EVERY D_2 admit a (p_target)-split for EVERY p_target in [0, 0.5]?!
//   Wait: what is a p_target-split of D_2?
//   We have 3 buckets:
//     Bucket 0 (mass p_target): Q_2 in Q(D_2) with c in Q_2
//     Bucket 1 (mass 0.5 - p_target): Q_2 <= V_2 indep, 2-dom V_2 \ N^+(c) in D_2-{c}
//     Bucket 2 (mass 0.5): Q_2 <= V_2 indep, 2-dom V_2 in D_2-{c}
//   Wait: if we have a 0-split (p_target = 0) AND a StrongSim(D_2) with p_2 = p_max,
//   then by convex combination we can match ANY p_1 in [0, p_max(D_2)]!!
//   AND symmetrically, if D_1 has a 0-split AND StrongSim(D_1) with p_1 = p_max(D_1),
//   wait: to pair D_1 (p_1 = 0) with D_2 (0-split), we just use lambda_1 (with p_1 = 0)
//   on D_1 and the 0-split on D_2!!
//   WAIT A SECOND!! What if p_1 > 0 in EVERY StrongSim(D_1) AND p_2 > 0 in EVERY StrongSim(D_2)?
//   Then BOTH have p_min > 0! What is the MINIMUM of p_max over all D with p_min > 0?!
//   LET'S CHECK IF p_min > 0 ALWAYS IMPLIES p_max == 0.5!!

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

pair<double, double> strongsim_interval(const Digraph& D, int c) {
    auto qks = all_qks(D);
    int k = (int)qks.size(), n = D.n;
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
    auto rmin = sp.solve(A, b, obj_neg);
    return {-rmin.obj, rmax.obj};
}

int main() {
    mt19937 rng(777);
    int strict_interior = 0;
    double min_pmax_when_pmin_pos = 1.0;
    double max_pmin_when_pmax_lt_half = 0.0;
    int total_v = 0;
    for (int n = 4; n <= 8; ++n) {
        int trials = (n <= 6 ? 300 : 120);
        for (int t = 0; t < trials; ++t) {
            Digraph D(n);
            for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
            int extra = rng() % (n * (n - 1) / 2);
            for (int e = 0; e < extra; ++e) {
                int u = rng() % n, v = rng() % n;
                if (u != v && !(D.out[u] & (1u << v)) && !(D.out[v] & (1u << u))) D.add_arc(u, v);
            }
            if (!D.is_sc()) continue;
            for (int c = 0; c < n; ++c) {
                total_v++;
                auto [pmin, pmax] = strongsim_interval(D, c);
                if (pmin > 1e-6 && pmax < 0.5 - 1e-6) {
                    strict_interior++;
                    min_pmax_when_pmin_pos = min(min_pmax_when_pmin_pos, pmax);
                    max_pmin_when_pmax_lt_half = max(max_pmin_when_pmax_lt_half, pmin);
                    if (strict_interior <= 5) {
                        cout << "STRICT INTERIOR: n=" << n << " c=" << c
                             << " I=[" << pmin << ", " << pmax << "]\n";
                    }
                }
            }
        }
    }
    cout << "Checked " << total_v << " (D,c) pairs (n=4..8): strict_interior(0<pmin<=pmax<0.5) = "
         << strict_interior << "\n";
    if (strict_interior > 0) {
        cout << "  min p_max when p_min>0: " << min_pmax_when_pmin_pos
             << ", max p_min when p_max<0.5: " << max_pmin_when_pmax_lt_half << "\n";
    }
    return 0;
}
