#include <algorithm>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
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

inline int popcnt(uint32_t x) { return __builtin_popcount(x); }

int main(int argc, char** argv) {
    string fname = argv[1];
    ifstream fin(fname);
    int n, m;
    fin >> n >> m;
    vector<uint32_t> out(n, 0), adj(n, 0);
    for (int i = 0; i < m; ++i) {
        int u, v; fin >> u >> v;
        out[u] |= (1u << v);
        adj[u] |= (1u << v);
        adj[v] |= (1u << u);
    }
    auto closed_out = [&](uint32_t mask) {
        uint32_t r = mask;
        for (int u = 0; u < n; ++u) if ((mask >> u) & 1u) r |= out[u];
        return r;
    };
    vector<uint32_t> F;
    auto dfs = [&](auto& self, int idx, uint32_t cur, uint32_t allowed) -> void {
        if (cur) F.push_back(cur);
        uint32_t mm = allowed >> idx;
        while (mm) {
            int off = __builtin_ctz(mm);
            int v = idx + off;
            self(self, v + 1, cur | (1u << v), allowed & ~(adj[v] | (1u << v)));
            mm &= mm - 1;
        }
    };
    dfs(dfs, 0, 0, (1u << n) - 1u);
    int K = (int)F.size();
    uint32_t full = (1u << n) - 1u;
    vector<uint32_t> Np(K), N2(K);
    vector<bool> isQK(K);
    for (int i = 0; i < K; ++i) {
        Np[i] = closed_out(F[i]);
        N2[i] = closed_out(Np[i]);
        isQK[i] = (N2[i] == full);
    }

    const char* gnames[3] = {"subset_cov", "hit_frac_sign", "subset_or_hit"};
    for (int gid = 0; gid < 3; ++gid) {
        vector<vector<double>> G(K, vector<double>(K, 0.0));
        for (int i = 0; i < K; ++i) for (int j = i + 1; j < K; ++j) {
            double val = 0.0;
            if (gid == 0) {
                val = ((F[j] & ~Np[i]) == 0 ? 1.0 : 0.0) - ((F[i] & ~Np[j]) == 0 ? 1.0 : 0.0);
            } else if (gid == 1) {
                int a = popcnt(Np[i] & F[j]) * popcnt(F[i]);
                int b = popcnt(Np[j] & F[i]) * popcnt(F[j]);
                val = (a > b) ? 1.0 : ((a < b) ? -1.0 : 0.0);
            } else {
                bool ic = ((F[j] & ~Np[i]) == 0), jc = ((F[i] & ~Np[j]) == 0);
                if (ic && !jc) val = 1.0;
                else if (jc && !ic) val = -1.0;
                else {
                    bool ih = ((Np[i] & F[j]) != 0), jh = ((Np[j] & F[i]) != 0);
                    if (ih && !jh) val = 1.0;
                    else if (jh && !ih) val = -1.0;
                }
            }
            G[i][j] = val; G[j][i] = -val;
        }
        vector<vector<double>> A; vector<double> b;
        A.push_back(vector<double>(K, 1.0)); b.push_back(1.0);
        A.push_back(vector<double>(K, -1.0)); b.push_back(-1.0);
        for (int j = 0; j < K; ++j) {
            vector<double> row(K, 0.0);
            for (int i = 0; i < K; ++i) row[i] = -G[i][j];
            A.push_back(row); b.push_back(1e-9);
        }
        vector<double> c_min(K, 0.0), c_max(K, 0.0);
        for (int i = 0; i < K; ++i) if (!isQK[i]) { c_min[i] = -1.0; c_max[i] = 1.0; }
        auto rmin = solve_lp_max(A, b, c_min);
        auto rmax = solve_lp_max(A, b, c_max);
        double worst_cov = 1.0;
        for (int v = 0; v < n; ++v) {
            vector<double> c(K, 0.0);
            for (int i = 0; i < K; ++i) if ((Np[i] >> v) & 1u) c[i] = -1.0;
            auto rc = solve_lp_max(A, b, c);
            worst_cov = min(worst_cov, -rc.val);
        }
        cout << fname << " | " << left << setw(15) << gnames[gid]
             << " worst_cov=" << fixed << setprecision(5) << worst_cov
             << " min_nonqk=" << max(0.0, -rmin.val)
             << " max_nonqk=" << max(0.0, rmax.val) << "\n";
        if (rmin.val < -1e-5 || worst_cov < 0.5 - 1e-5) {
            cout << "   Witness NE (from min_nonqk):\n";
            for (int i = 0; i < K; ++i) if (rmin.x[i] > 1e-5) {
                cout << "     p=" << rmin.x[i] << " I={";
                bool f = true;
                for (int u = 0; u < n; ++u) if ((F[i] >> u) & 1u) { if (!f) cout << ","; cout << u; f = false; }
                cout << "} QK=" << (isQK[i] ? "YES" : "NO") << "\n";
            }
        }
    }
    return 0;
}
