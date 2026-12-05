#include <bits/stdc++.h>
using namespace std;

struct LPResult { double val; vector<double> w; };

LPResult solve_game_dual(int n, const vector<vector<double>>& A) {
    int m = (int)A.size();
    if (m == 0) return {0.0, vector<double>(n, 1.0/n)};
    int cols = n + m + 1;
    vector<vector<double>> T(m + 1, vector<double>(cols, 0.0));
    vector<int> basis(m);
    for (int j = 0; j < m; ++j) {
        for (int i = 0; i < n; ++i) T[j][i] = A[j][i];
        T[j][n + j] = 1.0; T[j][cols - 1] = 1.0; basis[j] = n + j;
    }
    for (int i = 0; i < n; ++i) T[m][i] = -1.0;
    const double EPS = 1e-11;
    for (int iter = 0; iter < 5000; ++iter) {
        int enter = -1; double best_c = -EPS;
        for (int c = 0; c < cols - 1; ++c) if (T[m][c] < best_c) { best_c = T[m][c]; enter = c; }
        if (enter == -1) break;
        int leave = -1; double best_r = 1e100;
        for (int r = 0; r < m; ++r) {
            if (T[r][enter] > EPS) {
                double ratio = T[r][cols - 1] / T[r][enter];
                if (ratio < best_r - EPS || (fabs(ratio - best_r) <= EPS && basis[r] < basis[leave])) {
                    best_r = ratio; leave = r;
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
    for (int r = 0; r < m; ++r) if (basis[r] < n) z[basis[r]] = max(0.0, T[r][cols - 1]);
    double sumz = 0; for (double x : z) sumz += x;
    if (sumz <= 1e-12) return {1.0, vector<double>(n, 1.0/n)};
    for (double& x : z) x /= sumz;
    return {1.0 / opt, z};
}

bool is_sc(int n, const vector<int>& adj) {
    int full = (1 << n) - 1;
    for (int s = 0; s < n; ++s) {
        int vis = 1 << s, q[32], qh = 0, qt = 0; q[qt++] = s;
        while (qh < qt) {
            int u = q[qh++]; int nxt = adj[u] & ~vis;
            while (nxt) { int v = __builtin_ctz(nxt); vis |= (1 << v); q[qt++] = v; nxt &= nxt - 1; }
        }
        if (vis != full) return false;
    }
    return true;
}

int main() {
    mt19937 rng(777777);
    double min_allgood_psi = 1.0, min_qkking = 1.0;
    int allgood_fails = 0, qkking_fails = 0, evals = 0;
    int allgood_empty = 0;

    for (int trial = 0; trial < 10000; ++trial) {
        int n = 6 + (trial % 7); // 6..12
        vector<int> non(n, 0);
        vector<pair<int,int>> pairs;
        for (int u = 0; u < n; ++u) for (int v = u+1; v < n; ++v) pairs.push_back({u,v});
        shuffle(pairs.begin(), pairs.end(), rng);
        double p = 0.25 + 0.7 * (rng() % 100) / 100.0;
        for (auto [u,v] : pairs) {
            if ((rng() % 1000) / 1000.0 < p && (non[u] & non[v]) == 0) {
                non[u] |= (1 << v); non[v] |= (1 << u);
            }
        }
        vector<int> adj(n, 0);
        for (int u = 0; u < n; ++u) {
            for (int v = u+1; v < n; ++v) {
                if ((non[u] >> v) & 1) continue;
                if (rng() & 1) adj[u] |= (1 << v); else adj[v] |= (1 << u);
            }
        }
        if (!is_sc(n, adj)) continue;
        evals++;
        int full = (1 << n) - 1;
        vector<int> out1(n), out2(n);
        for (int u = 0; u < n; ++u) {
            out1[u] = adj[u] | (1 << u);
            int m = out1[u], x = adj[u];
            while (x) { int v = __builtin_ctz(x); m |= adj[v]; x &= x - 1; }
            out2[u] = m;
        }
        vector<int> allgood;
        vector<pair<int,int>> qkking;
        for (int u = 0; u < n; ++u) {
            int ng = non[u];
            if (ng == 0) {
                if (out2[u] == full) { allgood.push_back(u); qkking.push_back({u, -1}); }
            } else {
                bool all_ok = true;
                int x = ng;
                while (x) {
                    int k = __builtin_ctz(x);
                    int r2 = out1[k] & ng;
                    int y = adj[k] & ng;
                    while (y) { int v = __builtin_ctz(y); r2 |= (adj[v] & ng); y &= y - 1; }
                    if (r2 == ng) {
                        if ((out2[u] | out2[k]) == full) qkking.push_back({u, k});
                        else all_ok = false;
                    }
                    x &= x - 1;
                }
                if (all_ok) allgood.push_back(u);
            }
        }
        if (allgood.empty()) { allgood_empty++; }
        else {
            vector<vector<double>> A(allgood.size(), vector<double>(n, 0.0));
            for (size_t j = 0; j < allgood.size(); ++j) {
                int u = allgood[j];
                for (int i = 0; i < n; ++i) {
                    if ((out1[u] >> i) & 1) A[j][i] = 1.0;
                    else if ((non[u] >> i) & 1) A[j][i] = 0.5;
                }
            }
            auto r = solve_game_dual(n, A);
            if (r.val < min_allgood_psi) min_allgood_psi = r.val;
            if (r.val < 0.5 - 1e-7) allgood_fails++;
        }
        {
            vector<vector<double>> A(qkking.size(), vector<double>(n, 0.0));
            for (size_t j = 0; j < qkking.size(); ++j) {
                int u = qkking[j].first, v = qkking[j].second;
                int cov = out1[u] | (v >= 0 ? out1[v] : 0);
                for (int i = 0; i < n; ++i) if ((cov >> i) & 1) A[j][i] = 1.0;
            }
            auto r = solve_game_dual(n, A);
            if (r.val < min_qkking) min_qkking = r.val;
            if (r.val < 0.5 - 1e-7) qkking_fails++;
        }
    }
    cout << fixed << setprecision(6);
    cout << "Evals: " << evals << "\n";
    cout << "allgood_empty: " << allgood_empty << ", allgood_fails: " << allgood_fails << ", min_allgood_psi: " << min_allgood_psi << "\n";
    cout << "qkking_fails: " << qkking_fails << ", min_qkking: " << min_qkking << "\n";
    return 0;
}
