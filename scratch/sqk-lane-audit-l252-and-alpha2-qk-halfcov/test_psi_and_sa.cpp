#include <bits/stdc++.h>
using namespace std;

struct LPResult {
    double val;
    vector<double> w;
};

LPResult solve_game_dual(int n, const vector<vector<double>>& A) {
    int m = (int)A.size();
    if (m == 0) return {0.0, vector<double>(n, 1.0/n)};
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
        int enter = -1;
        double best_c = -EPS;
        for (int c = 0; c < cols - 1; ++c) {
            if (T[m][c] < best_c) { best_c = T[m][c]; enter = c; }
        }
        if (enter == -1) break;
        int leave = -1;
        double best_r = 1e100;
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
        int vis = 1 << s, q[32], qh = 0, qt = 0;
        q[qt++] = s;
        while (qh < qt) {
            int u = q[qh++];
            int nxt = adj[u] & ~vis;
            while (nxt) { int v = __builtin_ctz(nxt); vis |= (1 << v); q[qt++] = v; nxt &= nxt - 1; }
        }
        if (vis != full) return false;
    }
    return true;
}

double eval_qk_cov(int n, const vector<int>& adj, const vector<int>& non, vector<double>& out_w, bool* psi_max_ok = nullptr) {
    int full = (1 << n) - 1;
    vector<int> out1(n), out2(n);
    for (int u = 0; u < n; ++u) {
        out1[u] = adj[u] | (1 << u);
        int m = out1[u], x = adj[u];
        while (x) { int v = __builtin_ctz(x); m |= adj[v]; x &= x - 1; }
        out2[u] = m;
    }
    vector<pair<int,int>> qks;
    for (int u = 0; u < n; ++u) if (out2[u] == full) qks.push_back({u, -1});
    for (int u = 0; u < n; ++u) {
        int x = non[u] & ~((1 << (u+1)) - 1);
        while (x) {
            int v = __builtin_ctz(x);
            if ((out2[u] | out2[v]) == full) qks.push_back({u, v});
            x &= x - 1;
        }
    }
    int m = (int)qks.size();
    vector<vector<double>> A(m, vector<double>(n, 0.0));
    for (int j = 0; j < m; ++j) {
        int u = qks[j].first, v = qks[j].second;
        int cov = out1[u] | (v >= 0 ? out1[v] : 0);
        for (int i = 0; i < n; ++i) if ((cov >> i) & 1) A[j][i] = 1.0;
    }
    auto res = solve_game_dual(n, A);
    out_w = res.w;

    if (psi_max_ok) {
        // Check if Psi-maximizer u* gives a QK {u*, k(u*)}!
        int best_u = -1;
        double best_psi = -1.0;
        int best_cnt = -1;
        for (int u = 0; u < n; ++u) {
            double psi = 0.0;
            int cnt = 0;
            for (int i = 0; i < n; ++i) {
                if ((out1[u] >> i) & 1) { psi += res.w[i]; cnt += 2; }
                else if ((non[u] >> i) & 1) { psi += 0.5 * res.w[i]; cnt += 1; }
            }
            if (psi > best_psi + 1e-12 || (fabs(psi - best_psi) <= 1e-12 && cnt > best_cnt)) {
                best_psi = psi; best_cnt = cnt; best_u = u;
            }
        }
        // Pick king k of N_G(best_u) maximizing w(N^+_{N_G}[k])
        int ng = non[best_u];
        if (ng == 0) {
            *psi_max_ok = (out2[best_u] == full);
        } else {
            int best_k = -1; double best_kw = -1.0; int best_kc = -1;
            int x = ng;
            while (x) {
                int k = __builtin_ctz(x);
                int cov = (out1[k] & ng);
                double kw = 0.0; int kc = __builtin_popcount(cov);
                for (int i = 0; i < n; ++i) if ((cov >> i) & 1) kw += res.w[i];
                if (kw > best_kw + 1e-12 || (fabs(kw - best_kw) <= 1e-12 && kc > best_kc)) {
                    best_kw = kw; best_kc = kc; best_k = k;
                }
                x &= x - 1;
            }
            *psi_max_ok = ((out2[best_u] | out2[best_k]) == full);
        }
    }
    return res.val;
}

int main() {
    mt19937 rng(987654321);
    double global_min = 1.0;
    int global_n = 0;
    vector<int> global_adj, global_non;
    vector<double> global_w;
    int psi_ok = 0, psi_fail = 0;
    int total_evals = 0;

    // SA over alpha<=2 digraphs (n=7..12) minimizing QK half-coverage!
    for (int restart = 0; restart < 120; ++restart) {
        int n = 7 + (restart % 6); // 7..12
        vector<int> non(n, 0);
        // Generate random maximal-ish triangle-free non-edge graph
        vector<pair<int,int>> pairs;
        for (int u = 0; u < n; ++u) for (int v = u+1; v < n; ++v) pairs.push_back({u,v});
        shuffle(pairs.begin(), pairs.end(), rng);
        double p = 0.3 + 0.65 * (rng() % 100) / 100.0;
        for (auto [u,v] : pairs) {
            if ((rng() % 1000) / 1000.0 < p && (non[u] & non[v]) == 0) {
                non[u] |= (1 << v); non[v] |= (1 << u);
            }
        }
        vector<int> adj(n, 0);
        for (int u = 0; u < n; ++u) {
            for (int v = u+1; v < n; ++v) {
                if ((non[u] >> v) & 1) continue;
                if (rng() & 1) adj[u] |= (1 << v);
                else adj[v] |= (1 << u);
            }
        }
        vector<double> cur_w;
        bool pok = false;
        double cur_val = eval_qk_cov(n, adj, non, cur_w, &pok);
        total_evals++;
        if (pok) psi_ok++; else psi_fail++;

        for (int step = 0; step < 250; ++step) {
            double temp = 0.05 * pow(0.01, step / 250.0);
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            if (u > v) swap(u, v);
            vector<int> nadj = adj, nnon = non;
            int move = rng() % 3;
            if ((non[u] >> v) & 1) {
                // remove non-edge, add arc
                nnon[u] &= ~(1 << v); nnon[v] &= ~(1 << u);
                if (rng() & 1) nadj[u] |= (1 << v); else nadj[v] |= (1 << u);
            } else if (move == 0 && (non[u] & non[v]) == 0) {
                // make non-edge
                nadj[u] &= ~(1 << v); nadj[v] &= ~(1 << u);
                nnon[u] |= (1 << v); nnon[v] |= (1 << u);
            } else {
                // flip arc (keep oriented)
                if ((adj[u] >> v) & 1) { nadj[u] &= ~(1 << v); nadj[v] |= (1 << u); }
                else { nadj[v] &= ~(1 << u); nadj[u] |= (1 << v); }
            }
            if (!is_sc(n, nadj)) continue;
            vector<double> nw;
            bool npok = false;
            double nval = eval_qk_cov(n, nadj, nnon, nw, &npok);
            total_evals++;
            if (npok) psi_ok++; else psi_fail++;
            if (nval < cur_val || exp((cur_val - nval) / temp) > (rng() % 10000) / 10000.0) {
                adj = nadj; non = nnon; cur_val = nval; cur_w = nw;
            }
            if (nval < global_min) {
                global_min = nval; global_n = n; global_adj = nadj; global_non = nnon; global_w = nw;
            }
        }
    }

    cout << fixed << setprecision(6);
    cout << "Total SA evals: " << total_evals << "\n";
    cout << "Global min QK cov: " << global_min << "\n";
    cout << "Psi-maximizer Q(u*) is QK: " << psi_ok << " ok, " << psi_fail << " fail\n";
    cout << "Worst graph n=" << global_n << " adj: ";
    for (int x : global_adj) cout << x << " ";
    cout << "\nnon: ";
    for (int x : global_non) cout << x << " ";
    cout << "\nw: ";
    for (double x : global_w) cout << x << " ";
    cout << "\n";
    return 0;
}
