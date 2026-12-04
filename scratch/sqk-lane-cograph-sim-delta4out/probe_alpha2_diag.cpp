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

bool is_alpha2(const Digraph& D) {
    int n = D.n; uint32_t full = (1u << n) - 1u;
    vector<uint32_t> adj(n, 0);
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            if (((D.out[i] >> j) & 1u) || ((D.out[j] >> i) & 1u)) adj[i] |= (1u << j);
    for (int i = 0; i < n; i++) {
        uint32_t mi = full & ~(adj[i] | (1u << i));
        for (int j = i + 1; j < n; j++) if ((mi >> j) & 1u)
            if ((mi & ~(adj[j] | (1u << j))) >> (j + 1)) return false;
    }
    return true;
}

double eval_opt_S_ok(const Digraph& D, int& s_sz) {
    int n = D.n; uint32_t full = (1u << n) - 1u;
    vector<uint32_t> adj(n, 0), reach2(n, 0);
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < n; j++)
            if (((D.out[i] >> j) & 1u) || ((D.out[j] >> i) & 1u)) adj[i] |= (1u << j);
        uint32_t n1 = (1u << i) | D.out[i], n2 = n1, tmp = n1;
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
    s_sz = (int)S.size();
    if (s_sz == 0) return -1.0;
    vector<vector<double>> A(n + 2, vector<double>(s_sz + 1, 0.0));
    vector<double> b(n + 2, 0.0), c(s_sz + 1, 0.0);
    c[s_sz] = 1.0;
    for (int j = 0; j < s_sz; j++) { A[0][j] = 1.0; A[1][j] = -1.0; }
    b[0] = 1.0; b[1] = -1.0;
    for (int v = 0; v < n; v++) {
        A[2 + v][s_sz] = 1.0;
        for (int j = 0; j < s_sz; j++) {
            int u = S[j];
            double coeff = 0.0;
            if (u == v || ((D.out[u] >> v) & 1u)) coeff = 1.0;
            else if (!((D.out[v] >> u) & 1u)) coeff = 0.5;
            A[2 + v][j] = -coeff;
        }
    }
    Simplex lpB(A, b, c);
    auto [okB, xB] = lpB.solve_x();
    return okB ? xB[s_sz] : -1.0;
}

// Also check: is opt_on_S_ok >= 1/2 true when we do NOT require source-free?
// And check: is Plain WLQK >= 1/2 true even if opt_on_S_ok fails?
int main() {
    mt19937 rng(202612);
    for (int dig : {0, 1}) {
        int tested = 0, fails = 0, min_s_sz = 1e9;
        double min_val = 1e9;
        Digraph worstD;
        for (int n = 3; n <= 9; n++) {
            int trials = 3000;
            for (int tr = 0; tr < trials; tr++) {
                Digraph D{n, vector<uint32_t>(n, 0)};
                vector<uint32_t> ne(n, 0);
                int steps = rng() % (n * n / 2 + 1);
                for (int s = 0; s < steps; s++) {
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
                tested++;
                int ssz = 0;
                double v = eval_opt_S_ok(D, ssz);
                if (ssz < min_s_sz) min_s_sz = ssz;
                if (v < min_val) { min_val = v; worstD = D; }
                if (v < 0.5 - 1e-6) {
                    fails++;
                    if (fails <= 3) {
                        cout << "NON-SF FAIL dig=" << dig << " n=" << n << " val=" << v << " |S_ok|=" << ssz << " out=[";
                        for (int i = 0; i < n; i++) cout << D.out[i] << (i + 1 < n ? "," : "");
                        cout << "]\n";
                    }
                }
            }
        }
        cout << "ALL alpha<=2 (incl. with sources, dig=" << dig << "): tested=" << tested
             << " fails=" << fails << " min_val=" << fixed << setprecision(6) << min_val
             << " min_|S_ok|=" << min_s_sz << "\n";
        if (worstD.n > 0) {
            cout << "  worst n=" << worstD.n << " out=[";
            for (int i = 0; i < worstD.n; i++) cout << worstD.out[i] << (i + 1 < worstD.n ? "," : "");
            cout << "]\n";
        }
    }
    return 0;
}
