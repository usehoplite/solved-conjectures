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

bool is_sf(const Digraph& D) {
    uint32_t has_in = 0;
    for (int i = 0; i < D.n; i++) has_in |= D.out[i];
    return has_in == ((1u << D.n) - 1u);
}

vector<uint32_t> get_qks(const Digraph& D) {
    int n = D.n; uint32_t full = (1u << n) - 1u;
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
    auto [ok, x] = lp.solve_x();
    return ok ? x[m] : -1.0;
}

// Test 1: Does Sim(D1 join D2) ALWAYS hold for ARBITRARY D1, D2?
void test_arbitrary_join(mt19937& rng) {
    int tested = 0, fails = 0;
    double min_t = 1e9;
    for (int dig : {0, 1}) {
        for (int n1 : {2, 3, 4, 5, 6}) {
            for (int n2 : {2, 3, 4, 5}) {
                int n = n1 + n2;
                if (n > 11) continue;
                for (int tr = 0; tr < 120; tr++) {
                    Digraph D{n, vector<uint32_t>(n, 0)};
                    // random sparse D1, D2
                    for (int i = 0; i < n1; i++) for (int j = i + 1; j < n1; j++) {
                        int r = rng() % 5;
                        if (r == 0) D.out[i] |= (1u << j);
                        else if (r == 1) D.out[j] |= (1u << i);
                        else if (dig && r == 2) { D.out[i] |= (1u << j); D.out[j] |= (1u << i); }
                    }
                    for (int i = n1; i < n; i++) for (int j = i + 1; j < n; j++) {
                        int r = rng() % 5;
                        if (r == 0) D.out[i] |= (1u << j);
                        else if (r == 1) D.out[j] |= (1u << i);
                        else if (dig && r == 2) { D.out[i] |= (1u << j); D.out[j] |= (1u << i); }
                    }
                    // complete join between [0, n1) and [n1, n)
                    for (int i = 0; i < n1; i++) for (int j = n1; j < n; j++) {
                        if (dig && rng() % 5 == 0) { D.out[i] |= (1u << j); D.out[j] |= (1u << i); }
                        else if (rng() % 2) D.out[i] |= (1u << j);
                        else D.out[j] |= (1u << i);
                    }
                    if (!is_sf(D)) continue;
                    tested++;
                    double t = solve_sim(D);
                    if (t < min_t) min_t = t;
                    if (t < 0.5 - 1e-6) fails++;
                }
            }
        }
    }
    cout << "Arbitrary join D1 join D2: tested=" << tested << " fails=" << fails
         << " min_Sim=" << fixed << setprecision(6) << min_t << "\n";
}

// Test 2: On alpha<=2, check H1: for every u not in S_ok, does there exist b in B(u) s.t.
// (a) b in S_ok?
// (b) N^-(b) cap M(u) <= M_QK(u)?
// (c) Check if on EVERY alpha<=2 digraph, EVERY vertex in B(u) has some property!
// Even better: check if removing ALL vertices not in S_ok preserves Q(D)? No, check if
// for u not in S_ok, every QK of D-u is a QK of D? (Probably not, let's check!)
void test_alpha2_structure(mt19937& rng) {
    int total_bad_u = 0, b_in_Sok_fail = 0, qk_subset_fail = 0;
    int total_graphs = 0;
    // Also test: does a vertex u not in S_ok EVER have a QK {u, v} (i.e. M_QK(u) != empty)?
    int bad_u_with_Mqk = 0;
    // Also test: if we define S_1 = {u : u is in at least one QK} = V_QK, how often does S_ok != V_QK?
    // And does opt_on_S_ok ALWAYS equal opt_on_V_QK?
    for (int n = 5; n <= 9; n++) {
        for (int tr = 0; tr < 2000; tr++) {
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
                if (rng() % 2) D.out[i] |= (1u << j);
                else D.out[j] |= (1u << i);
            }
            total_graphs++;
            uint32_t full = (1u << n) - 1u;
            vector<uint32_t> adj(n, 0), reach2(n, 0);
            for (int i = 0; i < n; i++) {
                for (int j = 0; j < n; j++)
                    if (((D.out[i] >> j) & 1u) || ((D.out[j] >> i) & 1u)) adj[i] |= (1u << j);
                uint32_t n1 = (1u << i) | D.out[i], n2 = n1, tmp = n1;
                while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; n2 |= D.out[u]; }
                reach2[i] = n2;
            }
            vector<bool> in_Sok(n, false);
            vector<int> Mqk_cnt(n, 0);
            for (int u = 0; u < n; u++) {
                if (reach2[u] == full) { in_Sok[u] = true; continue; }
                uint32_t mu = full & ~(adj[u] | (1u << u));
                vector<int> M_list, Mqk_list;
                for (int v = 0; v < n; v++) if ((mu >> v) & 1u) {
                    M_list.push_back(v);
                    if ((reach2[u] | reach2[v]) == full) Mqk_list.push_back(v);
                }
                Mqk_cnt[u] = (int)Mqk_list.size();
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
                if (ok && x[k] >= 0.5 - 1e-7) in_Sok[u] = true;
            }
            for (int u = 0; u < n; u++) if (!in_Sok[u]) {
                total_bad_u++;
                if (Mqk_cnt[u] > 0) bad_u_with_Mqk++;
                uint32_t Bu = full & ~reach2[u];
                bool has_b_Sok = false;
                for (int b = 0; b < n; b++) if (((Bu >> b) & 1u) && in_Sok[b]) has_b_Sok = true;
                if (!has_b_Sok) b_in_Sok_fail++;
            }
        }
    }
    cout << "alpha<=2 structure: graphs=" << total_graphs << " bad_u=" << total_bad_u
         << " bad_u_with_Mqk>0=" << bad_u_with_Mqk << " (B(u) cap S_ok == empty)=" << b_in_Sok_fail << "\n";
}

int main() {
    mt19937 rng(424242);
    test_arbitrary_join(rng);
    test_alpha2_structure(rng);
    return 0;
}
