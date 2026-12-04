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

struct Digraph { int n; vector<uint32_t> out; };

bool is_sf(const Digraph& D) {
    uint32_t has_in = 0;
    for (int i = 0; i < D.n; i++) has_in |= D.out[i];
    return has_in == ((1u << D.n) - 1u);
}

vector<uint32_t> get_qks(const Digraph& D) {
    int n = D.n;
    uint32_t full = (1u << n) - 1u;
    vector<uint32_t> adj(n, 0);
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            if (((D.out[i] >> j) & 1u) || ((D.out[j] >> i) & 1u)) adj[i] |= (1u << j);
    vector<uint32_t> qks;
    function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forb, uint32_t n1) {
        if (idx == n) {
            if (!cur) return;
            uint32_t n2 = n1, tmp = n1;
            while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; n2 |= D.out[u]; }
            if (n2 == full) qks.push_back(cur);
            return;
        }
        dfs(idx + 1, cur, forb, n1);
        if (!((forb >> idx) & 1u))
            dfs(idx + 1, cur | (1u << idx), forb | adj[idx] | (1u << idx), n1 | (1u << idx) | D.out[idx]);
    };
    dfs(0, 0, 0, 0);
    return qks;
}

// Also check: what is max t when we restrict to QKs of size <= n/2?
double solve_sim(const Digraph& D) {
    auto qks = get_qks(D);
    int m = (int)qks.size(), n = D.n;
    if (m == 0) return -1.0;
    vector<vector<double>> A(n + 3, vector<double>(m + 1, 0.0));
    vector<double> b(n + 3, 0.0), c(m + 1, 0.0);
    c[m] = 1.0;
    for (int j = 0; j < m; j++) {
        A[0][j] = 1.0; A[1][j] = -1.0;
        A[2][j] = (double)__builtin_popcount(qks[j]);
    }
    b[0] = 1.0; b[1] = -1.0; b[2] = 0.5 * n;
    for (int v = 0; v < n; v++) {
        A[3 + v][m] = 1.0;
        for (int j = 0; j < m; j++) {
            uint32_t q = qks[j], n1 = q, tmp = q;
            while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; n1 |= D.out[u]; }
            if ((n1 >> v) & 1u) A[3 + v][j] = -1.0;
        }
    }
    Simplex lp(A, b, c);
    auto [ok, val] = lp.solve();
    return ok ? val : -1.0;
}

// Run SA on orientations of a fixed undirected cograph
void sa_on_undir(const string& name, const vector<uint32_t>& undir, bool digons, int restarts, int steps, mt19937& rng) {
    int n = (int)undir.size();
    vector<pair<int,int>> edges;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            if ((undir[i] >> j) & 1u) edges.push_back({i, j});
    double global_min = 1e9;
    Digraph bestD;
    int evals = 0, fails = 0;
    for (int r = 0; r < restarts; r++) {
        Digraph D{n, vector<uint32_t>(n, 0)};
        for (auto [u, v] : edges) {
            if (digons && rng() % 5 == 0) { D.out[u] |= (1u << v); D.out[v] |= (1u << u); }
            else if (rng() % 2) D.out[u] |= (1u << v);
            else D.out[v] |= (1u << u);
        }
        if (!is_sf(D)) continue;
        double cur = solve_sim(D);
        for (int st = 0; st < steps; st++) {
            double temp = 0.04 * pow(0.01, (double)st / steps);
            auto [u, v] = edges[rng() % edges.size()];
            Digraph D2 = D;
            D2.out[u] &= ~(1u << v); D2.out[v] &= ~(1u << u);
            int mode = rng() % (digons ? 3 : 2);
            if (mode == 0) D2.out[u] |= (1u << v);
            else if (mode == 1) D2.out[v] |= (1u << u);
            else { D2.out[u] |= (1u << v); D2.out[v] |= (1u << u); }
            if (!is_sf(D2)) continue;
            double nxt = solve_sim(D2);
            evals++;
            if (nxt <= cur || (double)(rng() % 10000) / 10000.0 < exp((cur - nxt) / temp)) {
                D = D2; cur = nxt;
                if (cur < global_min) { global_min = cur; bestD = D; }
                if (cur < 0.5 - 1e-6) fails++;
            }
        }
    }
    cout << name << " (dig=" << digons << ", n=" << n << "): evals=" << evals
         << " min_Sim=" << fixed << setprecision(6) << global_min << " fails=" << fails << "\n";
    if (global_min < 0.5 - 1e-6) {
        cout << "  CE! out=[";
        for (int i = 0; i < n; i++) cout << bestD.out[i] << (i + 1 < n ? "," : "");
        cout << "]\n";
    }
}

vector<uint32_t> make_join(const vector<vector<uint32_t>>& parts) {
    int n = 0;
    for (auto& p : parts) n += (int)p.size();
    vector<uint32_t> adj(n, 0);
    int off = 0;
    for (auto& p : parts) {
        int sz = (int)p.size();
        uint32_t mask_p = ((1u << sz) - 1u) << off;
        uint32_t mask_o = ((1u << n) - 1u) ^ mask_p;
        for (int i = 0; i < sz; i++) adj[off + i] = (p[i] << off) | mask_o;
        off += sz;
    }
    return adj;
}
vector<uint32_t> make_union(const vector<vector<uint32_t>>& parts) {
    int n = 0;
    for (auto& p : parts) n += (int)p.size();
    vector<uint32_t> adj(n, 0);
    int off = 0;
    for (auto& p : parts) {
        int sz = (int)p.size();
        for (int i = 0; i < sz; i++) adj[off + i] = (p[i] << off);
        off += sz;
    }
    return adj;
}
vector<uint32_t> make_empty(int k) { return vector<uint32_t>(k, 0); }
vector<uint32_t> make_clique(int k) {
    vector<uint32_t> a(k, 0);
    for (int i = 0; i < k; i++) a[i] = ((1u << k) - 1u) ^ (1u << i);
    return a;
}

int main() {
    mt19937 rng(999);
    // 1. Unbalanced complete multipartite: K_{6,2,2}, K_{5,2,2,1}, K_{4,3,3}, K_{3,3,3}
    auto K622 = make_join({make_empty(6), make_empty(2), make_empty(2)});
    auto K5221 = make_join({make_empty(5), make_empty(2), make_empty(2), make_empty(1)});
    auto K333 = make_join({make_empty(3), make_empty(3), make_empty(3)});
    // 2. Depth-3: (K_2 u K_2 u K_2) join K_3 (n=9), (K_3 u K_3) join (K_2 u K_2) (n=10)
    auto D3a = make_join({make_union({make_clique(2), make_clique(2), make_clique(2)}), make_clique(3)});
    auto D3b = make_join({make_union({make_clique(3), make_clique(3)}), make_union({make_clique(2), make_clique(2)})});
    // 3. Depth-4: ((K_2 join K_2) u K_3) join ((K_1 u K_1) join K_2) (n=11)
    auto D4 = make_join({make_union({make_join({make_empty(2), make_empty(2)}), make_clique(3)}),
                         make_join({make_empty(2), make_clique(2)})});

    for (int dig : {0, 1}) {
        sa_on_undir("K_{6,2,2}", K622, dig == 1, 10, 600, rng);
        sa_on_undir("K_{5,2,2,1}", K5221, dig == 1, 10, 600, rng);
        sa_on_undir("K_{3,3,3}", K333, dig == 1, 10, 600, rng);
        sa_on_undir("D3a", D3a, dig == 1, 10, 600, rng);
        sa_on_undir("D3b", D3b, dig == 1, 10, 600, rng);
        sa_on_undir("D4", D4, dig == 1, 8, 400, rng);
    }
    return 0;
}
