#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <random>
#include <string>
#include <vector>

using namespace std;

struct LPResult { bool feasible = false, bounded = true; double val = 0.0; vector<double> x; };

LPResult solve_lp_max(const vector<vector<double>>& A_in, const vector<double>& b_in, const vector<double>& c_in) {
    const double EPS = 1e-9;
    int m = (int)A_in.size(), n = (int)c_in.size();
    vector<int> B(m), N(n + 1);
    vector<vector<double>> D(m + 2, vector<double>(n + 2, 0.0));
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < n; ++j) D[i][j] = A_in[i][j];
        B[i] = n + i; D[i][n] = -1.0; D[i][n + 1] = b_in[i];
    }
    for (int j = 0; j < n; ++j) { N[j] = j; D[m][j] = -c_in[j]; }
    N[n] = -1; D[m + 1][n] = 1.0;
    auto pivot = [&](int r, int s) {
        double inv = 1.0 / D[r][s];
        for (int i = 0; i < m + 2; ++i) if (i != r && fabs(D[i][s]) > 1e-12) {
            double f = D[i][s] * inv;
            for (int j = 0; j < n + 2; ++j) if (j != s) D[i][j] -= D[r][j] * f;
            D[i][s] = -f;
        }
        for (int j = 0; j < n + 2; ++j) if (j != s) D[r][j] *= inv;
        D[r][s] = inv; swap(B[r], N[s]);
    };
    auto simplex = [&](int phase) -> bool {
        int xrow = (phase == 1) ? m + 1 : m;
        for (int it = 0; it < 200000; ++it) {
            int s = -1;
            for (int j = 0; j <= n; ++j) {
                if (phase == 2 && N[j] == -1) continue;
                if (s == -1 || D[xrow][j] < D[xrow][s] - EPS || (fabs(D[xrow][j] - D[xrow][s]) <= EPS && N[j] < N[s])) s = j;
            }
            if (s == -1 || D[xrow][s] >= -EPS) return true;
            int r = -1;
            for (int i = 0; i < m; ++i) {
                if (D[i][s] <= EPS) continue;
                if (r == -1 || D[i][n + 1] / D[i][s] < D[r][n + 1] / D[r][s] - EPS ||
                    (fabs(D[i][n + 1] / D[i][s] - D[r][n + 1] / D[r][s]) <= EPS && B[i] < B[r])) r = i;
            }
            if (r == -1) return false;
            pivot(r, s);
        }
        return false;
    };
    int r = 0;
    for (int i = 1; i < m; ++i) if (D[i][n + 1] < D[r][n + 1]) r = i;
    if (D[r][n + 1] < -EPS) {
        pivot(r, n);
        if (!simplex(1) || D[m + 1][n + 1] < -1e-7) return LPResult{};
        for (int i = 0; i < m; ++i) if (B[i] == -1) {
            int s = -1;
            for (int j = 0; j <= n; ++j) if (s == -1 || D[i][j] < D[i][s] - EPS || (fabs(D[i][j] - D[i][s]) <= EPS && N[j] < N[s])) s = j;
            pivot(i, s);
        }
    }
    if (!simplex(2)) { LPResult res; res.feasible = true; res.bounded = false; return res; }
    LPResult res; res.feasible = true; res.bounded = true; res.x.assign(n, 0.0);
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
    vector<uint32_t> all_indep(int limit = 90) const {
        vector<uint32_t> res;
        auto dfs = [&](auto& self, int idx, uint32_t cur, uint32_t allowed) -> void {
            if ((int)res.size() > limit) return;
            if (cur) res.push_back(cur);
            uint32_t m = allowed >> idx;
            while (m) {
                int off = __builtin_ctz(m);
                int v = idx + off;
                self(self, v + 1, cur | (1u << v), allowed & ~(adj[v] | (1u << v)));
                m &= m - 1;
            }
        };
        dfs(dfs, 0, 0, (1u << n) - 1u);
        return res;
    }
};

inline int popcnt(uint32_t x) { return __builtin_popcount(x); }

double eval_g(int gid, uint32_t I, uint32_t J, uint32_t NpI, uint32_t NpJ) {
    if (gid == 0) { // hit_frac_sign
        int a = popcnt(NpI & J) * popcnt(I);
        int b = popcnt(NpJ & I) * popcnt(J);
        return (a > b) ? 1.0 : ((a < b) ? -1.0 : 0.0);
    } else { // subset_or_hit
        bool ic = ((J & ~NpI) == 0), jc = ((I & ~NpJ) == 0);
        if (ic && !jc) return 1.0;
        if (jc && !ic) return -1.0;
        bool ih = ((NpI & J) != 0), jh = ((NpJ & I) != 0);
        if (ih && !jh) return 1.0;
        if (jh && !ih) return -1.0;
        return 0.0;
    }
}

struct Res {
    bool ok = false;
    double worst_cov = 1.0;
    double max_nonext = 0.0;
    double min_nonext = 0.0;
    double max_nonmis = 0.0;
    vector<uint32_t> F;
    vector<bool> isQK, isExt, isMIS;
    vector<double> wp;
};

Res evaluate(const Digraph& D, int gid) {
    Res r;
    r.F = D.all_indep(85);
    int K = (int)r.F.size();
    if (K == 0 || K > 80) return r;

    vector<uint32_t> Np(K), N2(K);
    r.isQK.assign(K, false);
    r.isExt.assign(K, false);
    r.isMIS.assign(K, false);
    uint32_t full = (1u << D.n) - 1u;
    vector<uint32_t> qks;
    for (int i = 0; i < K; ++i) {
        Np[i] = D.closed_out(r.F[i]);
        N2[i] = D.two_out(r.F[i]);
        r.isQK[i] = (N2[i] == full);
        if (r.isQK[i]) qks.push_back(r.F[i]);
        uint32_t dom = r.F[i];
        for (int u = 0; u < D.n; ++u) if ((r.F[i] >> u) & 1u) dom |= D.adj[u];
        r.isMIS[i] = (dom == full);
    }
    for (int i = 0; i < K; ++i) {
        for (uint32_t q : qks) {
            if ((r.F[i] & ~q) == 0) { r.isExt[i] = true; break; }
        }
    }

    vector<vector<double>> G(K, vector<double>(K, 0.0));
    for (int i = 0; i < K; ++i)
        for (int j = i + 1; j < K; ++j) {
            double v = eval_g(gid, r.F[i], r.F[j], Np[i], Np[j]);
            G[i][j] = v; G[j][i] = -v;
        }

    vector<vector<double>> A; vector<double> b;
    A.push_back(vector<double>(K, 1.0)); b.push_back(1.0);
    A.push_back(vector<double>(K, -1.0)); b.push_back(-1.0);
    for (int j = 0; j < K; ++j) {
        vector<double> row(K, 0.0);
        for (int i = 0; i < K; ++i) row[i] = -G[i][j];
        A.push_back(row); b.push_back(1e-9);
    }

    bool any_ne = false;
    vector<double> c_max_ne(K, 0.0), c_min_ne(K, 0.0);
    for (int i = 0; i < K; ++i) if (!r.isExt[i]) { c_max_ne[i] = 1.0; c_min_ne[i] = -1.0; any_ne = true; }
    if (any_ne) {
        auto rx = solve_lp_max(A, b, c_max_ne);
        if (!rx.feasible || !rx.bounded) return r;
        r.max_nonext = max(0.0, rx.val);
        if (r.max_nonext > 1e-5) r.wp = rx.x;
        auto rm = solve_lp_max(A, b, c_min_ne);
        if (!rm.feasible || !rm.bounded) return r;
        r.min_nonext = max(0.0, -rm.val);
    }

    // max non-MIS mass
    vector<double> c_nm(K, 0.0);
    bool any_nm = false;
    for (int i = 0; i < K; ++i) if (!r.isMIS[i]) { c_nm[i] = 1.0; any_nm = true; }
    if (any_nm) {
        auto rnm = solve_lp_max(A, b, c_nm);
        if (rnm.feasible && rnm.bounded) r.max_nonmis = max(0.0, rnm.val);
    }

    for (int v = 0; v < D.n; ++v) {
        vector<double> c(K, 0.0);
        for (int i = 0; i < K; ++i) if ((Np[i] >> v) & 1u) c[i] = -1.0;
        auto rc = solve_lp_max(A, b, c);
        if (!rc.feasible || !rc.bounded) return r;
        double cov = -rc.val;
        if (cov < r.worst_cov) {
            r.worst_cov = cov;
            if (cov < 0.5 - 1e-5) r.wp = rc.x;
        }
    }
    r.ok = true;
    return r;
}

void dump(const string& tag, const Digraph& D, const Res& r) {
    cout << "\n*** CE [" << tag << "] n=" << D.n
         << " worst_cov=" << fixed << setprecision(5) << r.worst_cov
         << " min_nonext=" << r.min_nonext << " max_nonext=" << r.max_nonext
         << " max_nonmis=" << r.max_nonmis << "\nArcs: ";
    for (int u = 0; u < D.n; ++u)
        for (int v = 0; v < D.n; ++v)
            if (D.has_arc(u, v)) cout << u << "->" << v << " ";
    cout << "\nSupport:\n";
    for (size_t i = 0; i < r.F.size(); ++i) {
        if (i < r.wp.size() && r.wp[i] > 1e-5) {
            cout << "  p=" << r.wp[i] << " I={";
            bool f = true;
            for (int u = 0; u < D.n; ++u) if ((r.F[i] >> u) & 1u) { if (!f) cout << ","; cout << u; f = false; }
            cout << "} QK=" << r.isQK[i] << " Ext=" << r.isExt[i] << " MIS=" << r.isMIS[i] << "\n";
        }
    }
    cout << flush;
}

int main() {
    // First check the n=7 graph from earlier!
    {
        Digraph D7(7);
        vector<pair<int,int>> a = {{0,1},{0,2},{0,3},{0,4},{0,6},{1,4},{1,6},{2,1},{2,5},{2,6},{3,2},{3,4},{4,2},{4,3},{4,6},{5,0},{5,3},{5,6}};
        for (auto [u, v] : a) D7.set_arc(u, v, true);
        for (int gid = 0; gid < 2; ++gid) {
            auto r = evaluate(D7, gid);
            cout << "D7_n7_prev | " << (gid == 0 ? "hit_frac_sign" : "subset_or_hit")
                 << " worst_cov=" << r.worst_cov << " min_nonext=" << r.min_nonext
                 << " max_nonext=" << r.max_nonext << " max_nonmis=" << r.max_nonmis << "\n";
        }
    }

    mt19937 rng(314159);
    const char* gnames[2] = {"hit_frac_sign", "subset_or_hit"};
    const double TOL = 1e-5;

    for (int gid = 0; gid < 2; ++gid) {
        cout << "\n================ SA ATTACK: " << gnames[gid] << " ON I*(D) ================\n";
        for (int n : {6, 7, 8, 9}) {
            double gmin_cov = 1.0, gmax_ne = 0.0, gmax_min_ne = 0.0, gmax_nm = 0.0;
            int evals = 0;
            bool f_cov = false, f_ne = false;
            int restarts = (n <= 7) ? 35 : (n == 8 ? 25 : 15);
            int steps = (n <= 7) ? 160 : (n == 8 ? 100 : 60);
            uniform_real_distribution<double> U(0.0, 1.0);

            for (int rep = 0; rep < restarts && (!f_cov || !f_ne); ++rep) {
                Digraph D(n);
                double p = 0.30 + 0.45 * ((double)(rep % 5) / 4.0);
                bool ori = (rep % 2 == 0);
                for (int u = 0; u < n; ++u)
                    for (int v = u + 1; v < n; ++v) {
                        if (ori) {
                            double x = U(rng);
                            if (x < p * 0.5) D.set_arc(u, v, true);
                            else if (x < p) D.set_arc(v, u, true);
                        } else {
                            if (U(rng) < p) D.set_arc(u, v, true);
                            if (U(rng) < p) D.set_arc(v, u, true);
                        }
                    }
                auto cur = evaluate(D, gid);
                if (!cur.ok) continue;
                evals++;
                for (int s = 0; s < steps; ++s) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    bool old = D.has_arc(u, v);
                    D.set_arc(u, v, !old);
                    auto nxt = evaluate(D, gid);
                    if (!nxt.ok) { D.set_arc(u, v, old); continue; }
                    evals++;
                    gmin_cov = min(gmin_cov, nxt.worst_cov);
                    gmax_ne = max(gmax_ne, nxt.max_nonext);
                    gmax_min_ne = max(gmax_min_ne, nxt.min_nonext);
                    gmax_nm = max(gmax_nm, nxt.max_nonmis);
                    if (!f_cov && nxt.worst_cov < 0.5 - TOL) {
                        dump(string(gnames[gid]) + " COV", D, nxt);
                        f_cov = true;
                    }
                    if (!f_ne && nxt.max_nonext > TOL) {
                        dump(string(gnames[gid]) + " NON_EXT", D, nxt);
                        f_ne = true;
                    }
                    double ec = cur.worst_cov - 3.0 * cur.max_nonext - 0.3 * cur.max_nonmis;
                    double en = nxt.worst_cov - 3.0 * nxt.max_nonext - 0.3 * nxt.max_nonmis;
                    double T = 0.05 * (1.0 - (double)s / steps) + 0.002;
                    if (en <= ec || U(rng) < exp((ec - en) / T)) cur = nxt;
                    else D.set_arc(u, v, old);
                }
            }
            cout << "n=" << n << " evals=" << evals
                 << " min_cov=" << fixed << setprecision(5) << gmin_cov
                 << " max_nonext=" << gmax_ne
                 << " max_min_nonext=" << gmax_min_ne
                 << " max_nonmis=" << gmax_nm << "\n" << flush;
        }
    }
    return 0;
}
