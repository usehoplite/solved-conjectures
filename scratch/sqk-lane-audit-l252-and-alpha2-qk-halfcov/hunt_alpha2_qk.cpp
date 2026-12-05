#include <bits/stdc++.h>
using namespace std;

// Simple Simplex for:
// Maximize sum_i 1 * x_i  ? No:
// Given m x n payoff matrix A (rows = QKs, cols = vertices, A[j][i] >= 0):
// We want v* = max_{p >= 0, sum p = 1} min_i (p^T A)_i
// Equivalently: minimize sum_j y_j s.t. A^T y >= 1, y >= 0; then v* = 1 / (sum_j y_j).
// Dual: maximize sum_i z_i s.t. A z <= 1, z >= 0; then v* = 1 / (sum_i z_i) and w_i = z_i / sum z_i!
// Standard form for Dual: max c^T z s.t. A z <= 1, z >= 0, c = 1 (since A >= 0 and each col has >=1 positive entry, bounded and feasible at z=0!).
// That has NO phase-1 needed! Just standard simplex starting at z=0!

struct LPResult {
    double val; // v* = 1 / opt
    vector<double> w; // optimal vertex weights summing to 1
};

LPResult solve_game_dual(int n, const vector<vector<double>>& A) {
    // A is m x n, A[j][i] >= 0
    int m = (int)A.size();
    if (m == 0) return {0.0, vector<double>(n, 1.0/n)};
    // Tableau: (m+1) x (n + m + 1)
    // Rows 0..m-1: A[j][0..n-1] | I_m | 1
    // Row m: -1..-1 | 0..0 | 0
    int cols = n + m + 1;
    vector<vector<double>> T(m + 1, vector<double>(cols, 0.0));
    vector<int> basis(m);
    for (int j = 0; j < m; ++j) {
        for (int i = 0; i < n; ++i) T[j][i] = A[j][i];
        T[j][n + j] = 1.0;
        T[j][cols - 1] = 1.0;
        basis[j] = n + j;
    }
    for (int i = 0; i < n; ++i) T[m][i] = -1.0;

    const double EPS = 1e-11;
    for (int iter = 0; iter < 5000; ++iter) {
        // Bland's rule or Dantzig's rule
        int enter = -1;
        double best_c = -EPS;
        for (int c = 0; c < cols - 1; ++c) {
            if (T[m][c] < best_c) {
                best_c = T[m][c];
                enter = c;
            }
        }
        if (enter == -1) break;
        int leave = -1;
        double best_r = 1e100;
        for (int r = 0; r < m; ++r) {
            if (T[r][enter] > EPS) {
                double ratio = T[r][cols - 1] / T[r][enter];
                if (ratio < best_r - EPS || (fabs(ratio - best_r) <= EPS && basis[r] < basis[leave])) {
                    best_r = ratio;
                    leave = r;
                }
            }
        }
        if (leave == -1) return {0.0, vector<double>(n, 1.0/n)};
        basis[leave] = enter;
        double piv = T[leave][enter];
        for (int c = 0; c < cols; ++c) T[leave][c] /= piv;
        for (int r = 0; r <= m; ++r) {
            if (r == leave) continue;
            double f = T[r][enter];
            if (fabs(f) < EPS) continue;
            for (int c = 0; c < cols; ++c) T[r][c] -= f * T[leave][c];
        }
    }
    double opt = T[m][cols - 1];
    vector<double> z(n, 0.0);
    for (int r = 0; r < m; ++r) {
        if (basis[r] < n) z[basis[r]] = max(0.0, T[r][cols - 1]);
    }
    double sumz = 0;
    for (double x : z) sumz += x;
    if (sumz <= 1e-12) return {1.0, vector<double>(n, 1.0/n)};
    for (double& x : z) x /= sumz;
    return {1.0 / opt, z};
}

bool is_sc(int n, const vector<int>& adj) {
    int full = (1 << n) - 1;
    for (int s = 0; s < n; ++s) {
        int vis = 1 << s;
        int q[32], qh = 0, qt = 0;
        q[qt++] = s;
        while (qh < qt) {
            int u = q[qh++];
            int nxt = adj[u] & ~vis;
            while (nxt) {
                int v = __builtin_ctz(nxt);
                vis |= (1 << v);
                q[qt++] = v;
                nxt &= nxt - 1;
            }
        }
        if (vis != full) return false;
    }
    return true;
}

vector<pair<int,int>> grotzsch_nonedges() {
    vector<pair<int,int>> e;
    for (int i = 0; i < 5; ++i) {
        e.push_back({i, (i+1)%5});
        e.push_back({i, 5+(i+1)%5});
        e.push_back({i, 5+(i+4)%5});
        e.push_back({5+i, 10});
    }
    return e;
}

vector<pair<int,int>> petersen_nonedges() {
    vector<pair<int,int>> e;
    for (int i = 0; i < 5; ++i) {
        e.push_back({i, (i+1)%5});
        e.push_back({i, 5+i});
        e.push_back({5+i, 5+(i+2)%5});
    }
    return e;
}

int main() {
    mt19937 rng(20261205);
    int tested = 0, sc_kf_nku = 0;
    double min_cov = 1.0, min_phi = 2.0;
    int cov_fails = 0, phi_fails = 0;
    int best_n = 0;
    vector<int> best_adj;
    vector<double> best_w;

    for (int trial = 0; trial < 20000; ++trial) {
        int n;
        vector<pair<int,int>> ne;
        int kind = trial % 5;
        if (kind == 0) {
            n = 11; ne = grotzsch_nonedges();
        } else if (kind == 1) {
            n = 10; ne = petersen_nonedges();
        } else if (kind == 2) {
            n = 7 + (rng() % 6); // 7..12
            vector<int> g(n, 0);
            vector<pair<int,int>> pairs;
            for (int u = 0; u < n; ++u)
                for (int v = u+1; v < n; ++v) pairs.push_back({u,v});
            shuffle(pairs.begin(), pairs.end(), rng);
            double p = 0.25 + 0.7 * (rng() % 100) / 100.0;
            for (auto [u,v] : pairs) {
                if ((rng() % 1000) / 1000.0 < p && (g[u] & g[v]) == 0) {
                    g[u] |= (1 << v); g[v] |= (1 << u);
                    ne.push_back({u,v});
                }
            }
        } else if (kind == 3) {
            // C5 blowup: 5 parts of sizes 1..3
            int sz[5]; n = 0;
            for (int i = 0; i < 5; ++i) { sz[i] = 1 + (rng() % 3); n += sz[i]; }
            if (n > 14) { n = 10; for (int i = 0; i < 5; ++i) sz[i] = 2; }
            int off[5]; off[0] = 0;
            for (int i = 1; i < 5; ++i) off[i] = off[i-1] + sz[i-1];
            for (int i = 0; i < 5; ++i) {
                int j = (i+1)%5;
                for (int a = 0; a < sz[i]; ++a)
                    for (int b = 0; b < sz[j]; ++b)
                        ne.push_back({off[i]+a, off[j]+b});
            }
        } else {
            // Bipartite non-edge graph K_{a,b} minus random edges
            int a = 3 + (rng() % 4), b = 3 + (rng() % 4);
            n = a + b;
            for (int u = 0; u < a; ++u)
                for (int v = a; v < n; ++v)
                    if ((rng() % 100) < 70) ne.push_back({u, v});
        }

        vector<int> non(n, 0);
        for (auto [u,v] : ne) { non[u] |= (1<<v); non[v] |= (1<<u); }

        vector<int> adj(n, 0);
        double dig_p = (trial % 4 == 0) ? 0.15 : 0.0;
        for (int u = 0; u < n; ++u) {
            for (int v = u+1; v < n; ++v) {
                if ((non[u] >> v) & 1) continue;
                if ((rng() % 1000) / 1000.0 < dig_p) {
                    adj[u] |= (1<<v); adj[v] |= (1<<u);
                } else if (rng() & 1) {
                    adj[u] |= (1<<v);
                } else {
                    adj[v] |= (1<<u);
                }
            }
        }
        tested++;
        if (!is_sc(n, adj)) continue;
        int full = (1 << n) - 1;
        vector<int> out1(n), out2(n);
        for (int u = 0; u < n; ++u) {
            out1[u] = adj[u] | (1 << u);
            int m = out1[u], x = adj[u];
            while (x) { int v = __builtin_ctz(x); m |= adj[v]; x &= x - 1; }
            out2[u] = m;
        }
        bool has_kern = false;
        int n_kings = 0;
        vector<pair<int,int>> qks; // (u, -1) or (u, v)
        for (int u = 0; u < n; ++u) {
            if (out1[u] == full) { has_kern = true; break; }
            if (out2[u] == full) { n_kings++; qks.push_back({u, -1}); }
        }
        if (has_kern || n_kings == n) continue;
        for (int u = 0; u < n && !has_kern; ++u) {
            int x = non[u] & ~((1 << (u+1)) - 1);
            while (x) {
                int v = __builtin_ctz(x);
                if ((out1[u] | out1[v]) == full) { has_kern = true; break; }
                if ((out2[u] | out2[v]) == full) qks.push_back({u, v});
                x &= x - 1;
            }
        }
        if (has_kern) continue;
        sc_kf_nku++;

        int m = (int)qks.size();
        vector<vector<double>> Acov(m, vector<double>(n, 0.0));
        vector<vector<double>> Aphi(m, vector<double>(n, 0.0));
        for (int j = 0; j < m; ++j) {
            int u = qks[j].first, v = qks[j].second;
            int cov = out1[u] | (v >= 0 ? out1[v] : 0);
            int smask = (1 << u) | (v >= 0 ? (1 << v) : 0);
            for (int i = 0; i < n; ++i) {
                if ((cov >> i) & 1) {
                    Acov[j][i] = 1.0;
                    Aphi[j][i] = ((smask >> i) & 1) ? 1.0 : 2.0;
                }
            }
        }
        auto rcov = solve_game_dual(n, Acov);
        auto rphi = solve_game_dual(n, Aphi);
        if (rcov.val < min_cov) {
            min_cov = rcov.val;
            best_n = n; best_adj = adj; best_w = rcov.w;
        }
        if (rphi.val < min_phi) min_phi = rphi.val;
        if (rcov.val < 0.5 - 1e-7) cov_fails++;
        if (rphi.val < 1.0 - 1e-7) phi_fails++;
    }

    cout << "Tested: " << tested << ", SC+KF+NKU: " << sc_kf_nku << "\n";
    cout << fixed << setprecision(6);
    cout << "min_cov = " << min_cov << " (fails < 0.5: " << cov_fails << ")\n";
    cout << "min_phi = " << min_phi << " (fails < 1.0: " << phi_fails << ")\n";
    if (best_n > 0) {
        cout << "Worst cov graph n=" << best_n << " adj: ";
        for (int x : best_adj) cout << x << " ";
        cout << "\nw: ";
        for (double x : best_w) cout << x << " ";
        cout << "\n";
    }
    return 0;
}
