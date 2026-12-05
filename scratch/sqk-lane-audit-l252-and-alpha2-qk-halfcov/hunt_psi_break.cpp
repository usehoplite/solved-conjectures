#include <bits/stdc++.h>
using namespace std;

// Direct check: given D (alpha<=2), let Good = {u : there exists a king k of D[N_G(u)] (or empty if N_G(u)=0) s.t. {u,k} is a QK of D}.
// Wait: what if we use Simplex to find min_w max_{u in Good} Psi(u) / W?!
// Note Psi(u) is LINEAR in w!
// Psi(u) = sum_{i in out1[u]} 1 * w[i] + sum_{i in non[u]} 0.5 * w[i]!
// So we can solve the EXACT worst-case w for max_{u in Good} Psi(u) via Simplex in 0.1ms!!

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

double eval_good_psi(int n, const vector<int>& adj, const vector<int>& non, vector<double>& out_w, int& ngood) {
    int full = (1 << n) - 1;
    vector<int> out1(n), out2(n);
    for (int u = 0; u < n; ++u) {
        out1[u] = adj[u] | (1 << u);
        int m = out1[u], x = adj[u];
        while (x) { int v = __builtin_ctz(x); m |= adj[v]; x &= x - 1; }
        out2[u] = m;
    }
    // Good(D) = {u : exists king k of D[non[u]] (or none if non[u]==0) s.t. {u,k} is QK}
    // Note: if u is Good AND we need {u, k*(u)} to be QK, wait: here we check if SOME king k works,
    // AND even stronger, whether ALL kings k of D[non[u]] work!
    vector<int> good_u;
    for (int u = 0; u < n; ++u) {
        int ng = non[u];
        if (ng == 0) {
            if (out2[u] == full) good_u.push_back(u);
        } else {
            bool ok = false;
            int x = ng;
            while (x) {
                int k = __builtin_ctz(x);
                int r2 = out1[k] & ng;
                int y = adj[k] & ng;
                while (y) { int v = __builtin_ctz(y); r2 |= (adj[v] & ng); y &= y - 1; }
                if (r2 == ng && (out2[u] | out2[k]) == full) { ok = true; break; }
                x &= x - 1;
            }
            if (ok) good_u.push_back(u);
        }
    }
    ngood = (int)good_u.size();
    vector<vector<double>> A(ngood, vector<double>(n, 0.0));
    for (int j = 0; j < ngood; ++j) {
        int u = good_u[j];
        for (int i = 0; i < n; ++i) {
            if ((out1[u] >> i) & 1) A[j][i] = 1.0;
            else if ((non[u] >> i) & 1) A[j][i] = 0.5;
        }
    }
    auto res = solve_game_dual(n, A);
    out_w = res.w;
    return res.val;
}

int main() {
    mt19937 rng(424242);
    double global_min = 1.0;
    int global_n = 0, global_ngood = 0;
    vector<int> global_adj, global_non;
    vector<double> global_w;
    int evals = 0, fails = 0;

    for (int restart = 0; restart < 150; ++restart) {
        int n = 6 + (restart % 7); // 6..12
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
                if (rng() & 1) adj[u] |= (1 << v);
                else adj[v] |= (1 << u);
            }
        }
        vector<double> cur_w; int ng = 0;
        double cur_val = eval_good_psi(n, adj, non, cur_w, ng);
        evals++;
        if (cur_val < 0.5 - 1e-7) fails++;

        for (int step = 0; step < 300; ++step) {
            double temp = 0.05 * pow(0.005, step / 300.0);
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            if (u > v) swap(u, v);
            vector<int> nadj = adj, nnon = non;
            int move = rng() % 3;
            if ((non[u] >> v) & 1) {
                nnon[u] &= ~(1 << v); nnon[v] &= ~(1 << u);
                if (rng() & 1) nadj[u] |= (1 << v); else nadj[v] |= (1 << u);
            } else if (move == 0 && (non[u] & non[v]) == 0) {
                nadj[u] &= ~(1 << v); nadj[v] &= ~(1 << u);
                nnon[u] |= (1 << v); nnon[v] |= (1 << u);
            } else {
                if ((adj[u] >> v) & 1) { nadj[u] &= ~(1 << v); nadj[v] |= (1 << u); }
                else { nadj[v] &= ~(1 << u); nadj[u] |= (1 << v); }
            }
            if (!is_sc(n, nadj)) continue;
            vector<double> nw; int nng = 0;
            double nval = eval_good_psi(n, nadj, nnon, nw, nng);
            evals++;
            if (nval < 0.5 - 1e-7) fails++;
            if (nval < cur_val || exp((cur_val - nval) / temp) > (rng() % 10000) / 10000.0) {
                adj = nadj; non = nnon; cur_val = nval; cur_w = nw; ng = nng;
            }
            if (nval < global_min) {
                global_min = nval; global_n = n; global_adj = nadj; global_non = nnon; global_w = nw; global_ngood = nng;
            }
        }
    }
    cout << fixed << setprecision(6);
    cout << "Evals: " << evals << ", fails (<0.5): " << fails << ", global_min: " << global_min << "\n";
    cout << "Worst n=" << global_n << " ngood=" << global_ngood << " adj: ";
    for (int x : global_adj) cout << x << " ";
    cout << "\nnon: ";
    for (int x : global_non) cout << x << " ";
    cout << "\nw: ";
    for (double x : global_w) cout << x << " ";
    cout << "\n";
    return 0;
}
