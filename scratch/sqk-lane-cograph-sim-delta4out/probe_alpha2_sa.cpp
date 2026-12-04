#include <bits/stdc++.h>
using namespace std;

struct Simplex {
    int m, n;
    vector<vector<double>> T;
    vector<int> B, N;
    const double EPS = 1e-9;

    Simplex(const vector<vector<double>>& A, const vector<double>& b, const vector<double>& c) {
        m = (int)b.size(); n = (int)c.size();
        N.resize(n + 1); B.resize(m);
        T.assign(m + 2, vector<double>(n + 2, 0.0));
        for (int i = 0; i < m; i++) {
            for (int j = 0; j < n; j++) T[i][j] = A[i][j];
            T[i][n] = -1.0; T[i][n + 1] = b[i]; B[i] = n + i;
        }
        for (int j = 0; j < n; j++) { T[m][j] = -c[j]; N[j] = j; }
        N[n] = -1; T[m + 1][n] = 1.0;
    }
    void pivot(int r, int s) {
        double inv = 1.0 / T[r][s];
        for (int i = 0; i < m + 2; i++) if (i != r) {
            if (fabs(T[i][s]) > EPS) {
                double f = T[i][s] * inv;
                for (int j = 0; j < n + 2; j++) if (j != s) T[i][j] -= f * T[r][j];
                T[i][s] = -f;
            }
        }
        for (int j = 0; j < n + 2; j++) if (j != s) T[r][j] *= inv;
        T[r][s] = inv; swap(B[r], N[s]);
    }
    bool simplex(int phase) {
        int x = (phase == 1 ? m + 1 : m);
        while (true) {
            int s = -1;
            for (int j = 0; j <= n; j++) {
                if (phase == 2 && N[j] == -1) continue;
                if (s == -1 || T[x][j] < T[x][s] - EPS || (fabs(T[x][j] - T[x][s]) <= EPS && N[j] < N[s])) s = j;
            }
            if (T[x][s] >= -EPS) return true;
            int r = -1;
            for (int i = 0; i < m; i++) {
                if (T[i][s] <= EPS) continue;
                if (r == -1 || T[i][n + 1] / T[i][s] < T[r][n + 1] / T[r][s] - EPS ||
                    (fabs(T[i][n + 1] / T[i][s] - T[r][n + 1] / T[r][s]) <= EPS && B[i] < B[r])) r = i;
            }
            if (r == -1) return false;
            pivot(r, s);
        }
    }
    pair<bool, vector<double>> solve_x() {
        int r = 0;
        for (int i = 1; i < m; i++) if (T[i][n + 1] < T[r][n + 1]) r = i;
        if (T[r][n + 1] < -EPS) {
            pivot(r, n);
            if (!simplex(1) || T[m + 1][n + 1] < -EPS) return {false, {}};
            for (int i = 0; i < m; i++) if (B[i] == -1) {
                int s = -1;
                for (int j = 0; j <= n; j++)
                    if (s == -1 || T[i][j] < T[i][s] - EPS || (fabs(T[i][j] - T[i][s]) <= EPS && N[j] < N[s])) s = j;
                pivot(i, s);
            }
        }
        if (!simplex(2)) return {false, {}};
        vector<double> x(n, 0.0);
        for (int i = 0; i < m; i++) if (B[i] < n) x[B[i]] = T[i][n + 1];
        return {true, x};
    }
};

struct Digraph { int n; vector<uint32_t> out; };

bool is_sf_alpha2(const Digraph& D) {
    int n = D.n;
    uint32_t full = (1u << n) - 1u, has_in = 0;
    vector<uint32_t> adj(n, 0);
    for (int i = 0; i < n; i++) {
        has_in |= D.out[i];
        for (int j = 0; j < n; j++)
            if (((D.out[i] >> j) & 1u) || ((D.out[j] >> i) & 1u)) adj[i] |= (1u << j);
    }
    if (has_in != full) return false;
    for (int i = 0; i < n; i++) {
        uint32_t mi = full & ~(adj[i] | (1u << i));
        for (int j = i + 1; j < n; j++) if ((mi >> j) & 1u) {
            if ((mi & ~(adj[j] | (1u << j))) >> (j + 1)) return false;
        }
    }
    return true;
}

double eval_opt_S_ok(const Digraph& D) {
    int n = D.n;
    uint32_t full = (1u << n) - 1u;
    vector<uint32_t> adj(n, 0), reach2(n, 0);
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < n; j++)
            if (((D.out[i] >> j) & 1u) || ((D.out[j] >> i) & 1u)) adj[i] |= (1u << j);
        uint32_t n1 = (1u << i) | D.out[i];
        uint32_t n2 = n1, tmp = n1;
        while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; n2 |= D.out[u]; }
        reach2[i] = n2;
    }
    vector<int> S;
    for (int u = 0; u < n; u++) {
        if (reach2[u] == full) { S.push_back(u); continue; }
        uint32_t mu = full & ~(adj[u] | (1u << u));
        vector<int> M_list, Mqk_list;
        for (int v = 0; v < n; v++) if ((mu >> v) & 1u) {
            M_list.push_back(v);
            if ((reach2[u] | reach2[v]) == full) Mqk_list.push_back(v);
        }
        if (Mqk_list.empty()) continue;
        int k = (int)Mqk_list.size(), m = (int)M_list.size();
        vector<vector<double>> A(m + 2, vector<double>(k + 1, 0.0));
        vector<double> b(m + 2, 0.0), c(k + 1, 0.0);
        c[k] = 1.0;
        for (int j = 0; j < k; j++) { A[0][j] = 1.0; A[1][j] = -1.0; }
        b[0] = 1.0; b[1] = -1.0;
        for (int i = 0; i < m; i++) {
            int v = M_list[i]; A[2 + i][k] = 1.0;
            for (int j = 0; j < k; j++) {
                int w = Mqk_list[j];
                if (w == v || ((D.out[w] >> v) & 1u)) A[2 + i][j] = -1.0;
            }
        }
        Simplex lp(A, b, c);
        auto [ok, x] = lp.solve_x();
        if (ok && x[k] >= 0.5 - 1e-7) S.push_back(u);
    }
    int k = (int)S.size();
    if (k == 0) return -1.0;
    vector<vector<double>> A(n + 2, vector<double>(k + 1, 0.0));
    vector<double> b(n + 2, 0.0), c(k + 1, 0.0);
    c[k] = 1.0;
    for (int j = 0; j < k; j++) { A[0][j] = 1.0; A[1][j] = -1.0; }
    b[0] = 1.0; b[1] = -1.0;
    for (int v = 0; v < n; v++) {
        A[2 + v][k] = 1.0;
        for (int j = 0; j < k; j++) {
            int u = S[j];
            double coeff = 0.0;
            if (u == v || ((D.out[u] >> v) & 1u)) coeff = 1.0;
            else if (!((D.out[v] >> u) & 1u)) coeff = 0.5;
            A[2 + v][j] = -coeff;
        }
    }
    Simplex lpB(A, b, c);
    auto [okB, xB] = lpB.solve_x();
    return okB ? xB[k] : -1.0;
}

int main() {
    mt19937 rng(777);
    for (int dig : {0, 1}) {
        for (int n : {6, 7, 8, 9, 10}) {
            double global_min = 1e9;
            Digraph bestD;
            int fails = 0, evals = 0;
            for (int r = 0; r < 15; r++) {
                Digraph D{n, vector<uint32_t>(n, 0)};
                vector<uint32_t> ne(n, 0);
                for (int s = 0; s < n * 2; s++) {
                    int u = rng() % n, v = rng() % n;
                    if (u != v && !((ne[u] >> v) & 1u) && (ne[u] & ne[v]) == 0) {
                        ne[u] |= (1u << v); ne[v] |= (1u << u);
                    }
                }
                for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) if (!((ne[i] >> j) & 1u)) {
                    if (dig && rng() % 5 == 0) { D.out[i] |= (1u << j); D.out[j] |= (1u << i); }
                    else if (rng() % 2) D.out[i] |= (1u << j);
                    else D.out[j] |= (1u << i);
                }
                if (!is_sf_alpha2(D)) continue;
                double cur = eval_opt_S_ok(D);
                for (int st = 0; st < 800; st++) {
                    double temp = 0.05 * pow(0.01, (double)st / 800);
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    Digraph D2 = D;
                    int mode = rng() % (dig ? 4 : 3);
                    D2.out[u] &= ~(1u << v); D2.out[v] &= ~(1u << u);
                    if (mode == 0) D2.out[u] |= (1u << v);
                    else if (mode == 1) D2.out[v] |= (1u << u);
                    else if (mode == 3) { D2.out[u] |= (1u << v); D2.out[v] |= (1u << u); }
                    if (!is_sf_alpha2(D2)) continue;
                    double nxt = eval_opt_S_ok(D2);
                    evals++;
                    if (nxt <= cur || (double)(rng() % 10000) / 10000.0 < exp((cur - nxt) / temp)) {
                        D = D2; cur = nxt;
                        if (cur < global_min) { global_min = cur; bestD = D; }
                        if (cur < 0.5 - 1e-6) fails++;
                    }
                }
            }
            cout << "SA opt_S_ok dig=" << dig << " n=" << n << " evals=" << evals
                 << " min=" << fixed << setprecision(6) << global_min << " fails=" << fails << "\n";
            if (global_min < 0.5 - 1e-6) {
                cout << "  CE! out=[";
                for (int i = 0; i < n; i++) cout << bestD.out[i] << (i + 1 < n ? "," : "");
                cout << "]\n";
            }
        }
    }
    return 0;
}
