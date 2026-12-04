#include <bits/stdc++.h>
using namespace std;

// Simple two-phase / big-M simplex LP solver:
// Maximize c^T x subject to A x <= b, x >= 0.
// Actually for Sim(D):
// Variables: lambda_0..lambda_{m-1} >= 0, t >= 0
// Constraints:
//   sum_j lambda_j <= 1
//   -sum_j lambda_j <= -1
//   sum_j |Q_j| lambda_j <= n/2
//   t - sum_{j: v in N+[Q_j]} lambda_j <= 0  for all v=0..n-1
// Maximize t.
// Equivalently: Dual or Phase-I + Phase-II simplex.
struct Simplex {
    int m, n; // m constraints, n vars
    vector<vector<double>> T; // (m+1) x (n+1)
    vector<int> B, N;
    const double EPS = 1e-9;

    Simplex(const vector<vector<double>>& A, const vector<double>& b, const vector<double>& c) {
        m = (int)b.size();
        n = (int)c.size();
        N.resize(n + 1);
        B.resize(m);
        T.assign(m + 2, vector<double>(n + 2, 0.0));
        for (int i = 0; i < m; i++) {
            for (int j = 0; j < n; j++) T[i][j] = A[i][j];
            T[i][n] = -1.0; // artificial var for phase 1
            T[i][n + 1] = b[i];
            B[i] = n + i;
        }
        for (int j = 0; j < n; j++) {
            T[m][j] = -c[j];
            N[j] = j;
        }
        N[n] = -1;
        T[m + 1][n] = 1.0;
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
        T[r][s] = inv;
        swap(B[r], N[s]);
    }

    bool simplex(int phase) {
        int x = (phase == 1 ? m + 1 : m);
        while (true) {
            int s = -1;
            for (int j = 0; j <= n; j++) {
                if (phase == 2 && N[j] == -1) continue;
                if (s == -1 || T[x][j] < T[x][s] - EPS || (fabs(T[x][j] - T[x][s]) <= EPS && N[j] < N[s]))
                    s = j;
            }
            if (T[x][s] >= -EPS) return true;
            int r = -1;
            for (int i = 0; i < m; i++) {
                if (T[i][s] <= EPS) continue;
                if (r == -1 || T[i][n + 1] / T[i][s] < T[r][n + 1] / T[r][s] - EPS ||
                    (fabs(T[i][n + 1] / T[i][s] - T[r][n + 1] / T[r][s]) <= EPS && B[i] < B[r]))
                    r = i;
            }
            if (r == -1) return false;
            pivot(r, s);
        }
    }

    // returns {feasible, opt_val}
    pair<bool, double> solve() {
        int r = 0;
        for (int i = 1; i < m; i++) if (T[i][n + 1] < T[r][n + 1]) r = i;
        if (T[r][n + 1] < -EPS) {
            pivot(r, n);
            if (!simplex(1) || T[m + 1][n + 1] < -EPS) return {false, -1e9};
            for (int i = 0; i < m; i++) if (B[i] == -1) {
                int s = -1;
                for (int j = 0; j <= n; j++)
                    if (s == -1 || T[i][j] < T[i][s] - EPS || (fabs(T[i][j] - T[i][s]) <= EPS && N[j] < N[s])) s = j;
                pivot(i, s);
            }
        }
        if (!simplex(2)) return {false, 1e9};
        return {true, T[m][n + 1]};
    }
};

struct Digraph {
    int n;
    vector<uint32_t> out;
};

vector<uint32_t> get_qks(const Digraph& D) {
    int n = D.n;
    uint32_t full = (1u << n) - 1u;
    vector<uint32_t> adj(n, 0);
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < n; j++) {
            if (((D.out[i] >> j) & 1u) || ((D.out[j] >> i) & 1u)) adj[i] |= (1u << j);
        }
    }
    vector<uint32_t> qks;
    function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forb, uint32_t n1) {
        if (idx == n) {
            if (cur == 0) return;
            uint32_t n2 = n1;
            uint32_t tmp = n1;
            while (tmp) {
                int u = __builtin_ctz(tmp);
                tmp &= tmp - 1;
                n2 |= D.out[u];
            }
            if (n2 == full) qks.push_back(cur);
            return;
        }
        dfs(idx + 1, cur, forb, n1);
        if (!((forb >> idx) & 1u)) {
            dfs(idx + 1, cur | (1u << idx), forb | adj[idx] | (1u << idx), n1 | (1u << idx) | D.out[idx]);
        }
    };
    dfs(0, 0, 0, 0);
    return qks;
}

double solve_sim(const Digraph& D, bool require_fsqk = true) {
    auto qks = get_qks(D);
    int m = (int)qks.size();
    int n = D.n;
    if (m == 0) return -1.0;
    int nvars = m + 1; // 0..m-1: lambda, m: t
    int ncons = n + 2 + (require_fsqk ? 1 : 0);
    vector<vector<double>> A(ncons, vector<double>(nvars, 0.0));
    vector<double> b(ncons, 0.0);
    vector<double> c(nvars, 0.0);
    c[m] = 1.0;

    // sum lambda <= 1
    for (int j = 0; j < m; j++) A[0][j] = 1.0;
    b[0] = 1.0;
    // -sum lambda <= -1
    for (int j = 0; j < m; j++) A[1][j] = -1.0;
    b[1] = -1.0;
    int row = 2;
    if (require_fsqk) {
        for (int j = 0; j < m; j++) A[row][j] = (double)__builtin_popcount(qks[j]);
        b[row] = 0.5 * n;
        row++;
    }
    for (int v = 0; v < n; v++) {
        A[row + v][m] = 1.0;
        for (int j = 0; j < m; j++) {
            uint32_t q = qks[j];
            uint32_t n1 = q;
            uint32_t tmp = q;
            while (tmp) {
                int u = __builtin_ctz(tmp);
                tmp &= tmp - 1;
                n1 |= D.out[u];
            }
            if ((n1 >> v) & 1u) A[row + v][j] = -1.0;
        }
        b[row + v] = 0.0;
    }
    Simplex lp(A, b, c);
    auto [ok, val] = lp.solve();
    if (!ok) return -1.0;
    return val;
}

// Generate random undirected cograph on n vertices as adjacency bitmasks
vector<uint32_t> gen_cograph_undir(int n, mt19937& rng, int depth = 0) {
    vector<uint32_t> adj(n, 0);
    if (n <= 1) return adj;
    // split into k >= 2 parts
    int k = 2 + (rng() % min(3, n - 1));
    vector<int> sizes(k, 1);
    int rem = n - k;
    for (int i = 0; i < rem; i++) sizes[rng() % k]++;
    bool is_join = (depth == 0) ? true : (rng() % 2 == 0);
    int off = 0;
    for (int p = 0; p < k; p++) {
        auto sub = gen_cograph_undir(sizes[p], rng, depth + 1);
        for (int i = 0; i < sizes[p]; i++) {
            adj[off + i] |= (sub[i] << off);
        }
        if (is_join) {
            uint32_t mask_p = ((1u << sizes[p]) - 1u) << off;
            uint32_t mask_other = ((1u << n) - 1u) ^ mask_p;
            for (int i = 0; i < sizes[p]; i++) adj[off + i] |= mask_other;
        }
        off += sizes[p];
    }
    return adj;
}

Digraph orient_cograph(const vector<uint32_t>& undir, bool digons, mt19937& rng) {
    int n = (int)undir.size();
    Digraph D{n, vector<uint32_t>(n, 0)};
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            if ((undir[i] >> j) & 1u) {
                if (digons) {
                    int r = rng() % 5; // 0,1: i->j; 2,3: j->i; 4: digon
                    if (r <= 1) D.out[i] |= (1u << j);
                    else if (r <= 3) D.out[j] |= (1u << i);
                    else { D.out[i] |= (1u << j); D.out[j] |= (1u << i); }
                } else {
                    if (rng() % 2) D.out[i] |= (1u << j);
                    else D.out[j] |= (1u << i);
                }
            }
        }
    }
    return D;
}

bool is_source_free(const Digraph& D) {
    int n = D.n;
    uint32_t has_in = 0;
    for (int i = 0; i < n; i++) has_in |= D.out[i];
    return has_in == ((1u << n) - 1u);
}

int main() {
    mt19937 rng(42);
    for (int dig = 0; dig <= 1; dig++) {
        int tested = 0, fails = 0;
        double min_t = 1e9;
        Digraph worst;
        for (int n = 4; n <= 12; n++) {
            int trials = (n <= 9 ? 600 : (n <= 11 ? 300 : 120));
            for (int tr = 0; tr < trials; tr++) {
                auto u = gen_cograph_undir(n, rng);
                auto D = orient_cograph(u, dig == 1, rng);
                if (!is_source_free(D)) continue;
                tested++;
                double t = solve_sim(D, true);
                if (t < min_t) { min_t = t; worst = D; }
                if (t < 0.5 - 1e-6) {
                    fails++;
                    if (fails <= 3) {
                        cout << "FAIL dig=" << dig << " n=" << n << " t=" << t << " out=[";
                        for (int i = 0; i < n; i++) cout << D.out[i] << (i + 1 < n ? "," : "");
                        cout << "]\n";
                    }
                }
            }
        }
        cout << "Cograph Sim(D') random (dig=" << dig << "): tested=" << tested
             << " fails=" << fails << " min_t=" << fixed << setprecision(6) << min_t << "\n";
        if (worst.n > 0) {
            cout << "  worst n=" << worst.n << " out=[";
            for (int i = 0; i < worst.n; i++) cout << worst.out[i] << (i + 1 < worst.n ? "," : "");
            cout << "]\n";
        }
    }
    return 0;
}
