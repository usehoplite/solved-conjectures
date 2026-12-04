#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void rem_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    uint32_t mask_all() const { return (n == 32) ? ~0u : ((1u << n) - 1u); }
    uint32_t Nplus_closed(uint32_t S) const {
        uint32_t res = S, tmp = S;
        while (tmp) {
            int u = __builtin_ctz(tmp); tmp &= tmp - 1;
            res |= out[u];
        }
        return res;
    }
    uint32_t Npp(uint32_t S) const { return Nplus_closed(Nplus_closed(S)); }
};

double solve_game_val(const vector<vector<double>>& A) {
    if (A.empty() || A[0].empty()) return -1.0;
    int m = A.size(), k = A[0].size();
    double shift = 1.0;
    int rows = k + 1, cols = m + k + 1;
    vector<vector<double>> T(rows, vector<double>(cols, 0.0));
    vector<int> basis(k);
    for (int j = 0; j < k; j++) {
        for (int i = 0; i < m; i++) T[j][i] = A[i][j] + shift;
        T[j][m + j] = 1.0;
        T[j][cols - 1] = 1.0;
        basis[j] = m + j;
    }
    for (int i = 0; i < m; i++) T[k][i] = -1.0;
    const double EPS = 1e-11;
    for (int iter = 0; iter < 5000; iter++) {
        int enter = -1; double best_neg = -EPS;
        for (int c = 0; c < cols - 1; c++) if (T[k][c] < best_neg) { best_neg = T[k][c]; enter = c; }
        if (enter == -1) break;
        int leave = -1; double best_ratio = 1e18;
        for (int r = 0; r < k; r++) {
            if (T[r][enter] > EPS) {
                double ratio = T[r][cols - 1] / T[r][enter];
                if (ratio < best_ratio - 1e-12 || (fabs(ratio - best_ratio) <= 1e-12 && basis[r] < basis[leave])) {
                    best_ratio = ratio; leave = r;
                }
            }
        }
        if (leave == -1) break;
        double piv = T[leave][enter];
        for (int c = 0; c < cols; c++) T[leave][c] /= piv;
        for (int r = 0; r < rows; r++) {
            if (r == leave) continue;
            double f = T[r][enter];
            if (fabs(f) > 1e-15) for (int c = 0; c < cols; c++) T[r][c] -= f * T[leave][c];
        }
        basis[leave] = enter;
    }
    double opt = T[k][cols - 1];
    return (opt > 1e-12) ? (1.0 / opt - shift) : -1e9;
}

double eval_cobip_qking(const Digraph& D, int n1) {
    int n = D.n;
    uint32_t m1 = (1u << n1) - 1u, m2 = D.mask_all() & ~m1;
    vector<int> k1, k2;
    for (int u = 0; u < n1; u++) {
        uint32_t n1u = (D.out[u] & m1) | (1u << u), n2u = n1u, tmp = n1u;
        while (tmp) { int x = __builtin_ctz(tmp); tmp &= tmp - 1; n2u |= (D.out[x] & m1); }
        if (n2u == m1) k1.push_back(u);
    }
    for (int u = n1; u < n; u++) {
        uint32_t n1u = (D.out[u] & m2) | (1u << u), n2u = n1u, tmp = n1u;
        while (tmp) { int x = __builtin_ctz(tmp); tmp &= tmp - 1; n2u |= (D.out[x] & m2); }
        if (n2u == m2) k2.push_back(u);
    }
    vector<uint32_t> qks;
    uint32_t all = D.mask_all();
    for (int u = 0; u < n; u++) if (D.Npp(1u << u) == all) qks.push_back(1u << u);
    for (int u : k1) for (int v : k2) {
        if (!D.has_arc(u, v) && !D.has_arc(v, u)) qks.push_back((1u << u) | (1u << v));
    }
    if (qks.empty()) return -1.0;
    int k = qks.size();
    vector<vector<double>> A(n, vector<double>(k, 0.0));
    for (int j = 0; j < k; j++) {
        uint32_t cov = D.Nplus_closed(qks[j]);
        for (int v = 0; v < n; v++) if ((cov >> v) & 1u) A[v][j] = 1.0;
    }
    return solve_game_val(A);
}

int main() {
    mt19937 rng(1111);
    int evals = 0, fails = 0;
    double min_val = 1e9;
    for (int n : {5, 6, 7, 8, 9, 10}) {
        for (int restart = 0; restart < 25; restart++) {
            int n1 = uniform_int_distribution<int>(1, n - 1)(rng);
            bool dig = (restart % 3 == 0);
            Digraph cur(n);
            for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
                bool same = (i < n1) == (j < n1);
                if (!same && uniform_real_distribution<double>(0, 1)(rng) < 0.4) continue;
                int c = uniform_int_distribution<int>(0, dig ? 2 : 1)(rng);
                if (c == 0) cur.add_arc(i, j);
                else if (c == 1) cur.add_arc(j, i);
                else { cur.add_arc(i, j); cur.add_arc(j, i); }
            }
            double cv = eval_cobip_qking(cur, n1);
            evals++;
            min_val = min(min_val, cv);
            double T = 0.05;
            for (int step = 0; step < 300; step++) {
                T *= 0.99;
                int u = uniform_int_distribution<int>(0, n - 1)(rng);
                int v = uniform_int_distribution<int>(0, n - 2)(rng);
                if (v >= u) v++;
                bool same = (u < n1) == (v < n1);
                Digraph nxt = cur;
                nxt.rem_arc(u, v); nxt.rem_arc(v, u);
                int lo = same ? 1 : 0;
                int hi = dig ? 3 : 2;
                int c = uniform_int_distribution<int>(lo, hi)(rng);
                if (c == 1) nxt.add_arc(u, v);
                else if (c == 2) nxt.add_arc(v, u);
                else if (c == 3) { nxt.add_arc(u, v); nxt.add_arc(v, u); }
                double nv = eval_cobip_qking(nxt, n1);
                evals++;
                min_val = min(min_val, nv);
                if (nv < 0.5 - 1e-7) {
                    fails++;
                    if (fails == 1) {
                        cout << "FIRST Q_king FAIL at n=" << n << " n1=" << n1 << " val=" << nv << "\n";
                    }
                }
                if (nv <= cv || uniform_real_distribution<double>(0, 1)(rng) < exp(-(nv - cv) / max(T, 1e-6))) {
                    cur = nxt; cv = nv;
                }
            }
        }
    }
    cout << "Co-bipartite Q_king SA: evals=" << evals << " fails=" << fails << " min_val=" << fixed << setprecision(6) << min_val << "\n";
    return 0;
}
