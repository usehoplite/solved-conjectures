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
    vector<uint32_t> out, adj;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), adj(n_, 0) {}
    void set_arc(int u, int v, bool on) {
        if (u == v) return;
        if (on) out[u] |= (1u << v); else out[u] &= ~(1u << v);
        bool e = (((out[u] >> v) & 1u) || ((out[v] >> u) & 1u));
        if (e) { adj[u] |= (1u << v); adj[v] |= (1u << u); }
        else { adj[u] &= ~(1u << v); adj[v] &= ~(1u << u); }
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    uint32_t closed_out(uint32_t mask) const {
        uint32_t r = mask;
        for (int u = 0; u < n; ++u) if ((mask >> u) & 1u) r |= out[u];
        return r;
    }
    vector<uint32_t> all_indep(int limit = 85) const {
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

pair<bool, double> eval_min_nonext(const Digraph& D, int gid, vector<uint32_t>& F_out, vector<bool>& isExt_out, vector<double>& wp_out) {
    F_out = D.all_indep(80);
    int K = (int)F_out.size();
    if (K == 0 || K > 75) return {false, 0.0};
    uint32_t full = (1u << D.n) - 1u;
    vector<uint32_t> Np(K);
    vector<uint32_t> qks;
    for (int i = 0; i < K; ++i) {
        Np[i] = D.closed_out(F_out[i]);
        if (D.closed_out(Np[i]) == full) qks.push_back(F_out[i]);
    }
    isExt_out.assign(K, false);
    bool any_ne = false;
    for (int i = 0; i < K; ++i) {
        for (uint32_t q : qks) if ((F_out[i] & ~q) == 0) { isExt_out[i] = true; break; }
        if (!isExt_out[i]) any_ne = true;
    }
    if (!any_ne) return {true, 0.0};

    vector<vector<double>> A; vector<double> b;
    A.push_back(vector<double>(K, 1.0)); b.push_back(1.0);
    A.push_back(vector<double>(K, -1.0)); b.push_back(-1.0);
    for (int j = 0; j < K; ++j) {
        vector<double> row(K, 0.0);
        for (int i = 0; i < K; ++i) {
            if (i == j) continue;
            double val = 0.0;
            if (gid == 0) { // hit_frac_sign
                int a = popcnt(Np[i] & F_out[j]) * popcnt(F_out[i]);
                int c = popcnt(Np[j] & F_out[i]) * popcnt(F_out[j]);
                val = (a > c) ? 1.0 : ((a < c) ? -1.0 : 0.0);
            } else { // subset_or_hit
                bool ic = ((F_out[j] & ~Np[i]) == 0), jc = ((F_out[i] & ~Np[j]) == 0);
                if (ic && !jc) val = 1.0;
                else if (jc && !ic) val = -1.0;
                else {
                    bool ih = ((Np[i] & F_out[j]) != 0), jh = ((Np[j] & F_out[i]) != 0);
                    if (ih && !jh) val = 1.0;
                    else if (jh && !ih) val = -1.0;
                }
            }
            row[i] = -val;
        }
        A.push_back(row); b.push_back(1e-9);
    }
    vector<double> c_min(K, 0.0);
    for (int i = 0; i < K; ++i) if (!isExt_out[i]) c_min[i] = -1.0;
    auto rm = solve_lp_max(A, b, c_min);
    if (!rm.feasible || !rm.bounded) return {false, 0.0};
    wp_out = rm.x;
    return {true, max(0.0, -rm.val)};
}

int main() {
    mt19937 rng(2026);
    const char* gnames[2] = {"hit_frac_sign", "subset_or_hit"};
    uniform_real_distribution<double> U(0.0, 1.0);

    for (int gid = 0; gid < 2; ++gid) {
        cout << "=== Searching for min_nonext > 0 on " << gnames[gid] << " (I*(D)) ===\n";
        bool found = false;
        for (int n : {7, 8}) {
            if (found) break;
            int evals = 0;
            double best = 0.0;
            for (int rep = 0; rep < 60 && !found; ++rep) {
                Digraph D(n);
                double p = 0.45 + 0.30 * (rep % 3) / 2.0;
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
                vector<uint32_t> F; vector<bool> isExt; vector<double> wp;
                auto [ok, cur] = eval_min_nonext(D, gid, F, isExt, wp);
                if (!ok) continue;
                evals++;
                for (int s = 0; s < 120 && !found; ++s) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    bool old = D.has_arc(u, v);
                    D.set_arc(u, v, !old);
                    auto [ok2, nxt] = eval_min_nonext(D, gid, F, isExt, wp);
                    if (!ok2) { D.set_arc(u, v, old); continue; }
                    evals++;
                    best = max(best, nxt);
                    if (nxt > 1e-4) {
                        cout << "*** FOUND min_nonext=" << fixed << setprecision(5) << nxt
                             << " at n=" << n << " (" << gnames[gid] << ") ***\nArcs: ";
                        for (int a = 0; a < n; ++a)
                            for (int b = 0; b < n; ++b)
                                if (D.has_arc(a, b)) cout << a << "->" << b << " ";
                        cout << "\nSupport:\n";
                        for (size_t i = 0; i < F.size(); ++i) if (wp[i] > 1e-5) {
                            cout << "  p=" << wp[i] << " I={";
                            bool f = true;
                            for (int a = 0; a < n; ++a) if ((F[i] >> a) & 1u) { if (!f) cout << ","; cout << a; f = false; }
                            cout << "} Ext=" << isExt[i] << "\n";
                        }
                        found = true;
                    }
                    double T = 0.03 * (1.0 - (double)s / 120.0) + 0.002;
                    if (nxt >= cur || U(rng) < exp((nxt - cur) / T)) cur = nxt;
                    else D.set_arc(u, v, old);
                }
            }
            cout << "n=" << n << " evals=" << evals << " best_min_nonext=" << best << "\n" << flush;
        }
    }
    return 0;
}
