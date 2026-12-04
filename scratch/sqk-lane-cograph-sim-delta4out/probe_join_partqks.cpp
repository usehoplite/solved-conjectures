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

vector<uint32_t> get_qks_sub(const Digraph& D, uint32_t mask) {
    vector<int> verts;
    for (int i = 0; i < D.n; i++) if ((mask >> i) & 1u) verts.push_back(i);
    int k = (int)verts.size();
    vector<uint32_t> adj(k, 0);
    for (int i = 0; i < k; i++)
        for (int j = 0; j < k; j++)
            if (((D.out[verts[i]] >> verts[j]) & 1u) || ((D.out[verts[j]] >> verts[i]) & 1u))
                adj[i] |= (1u << j);
    vector<uint32_t> qks;
    function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forb, uint32_t n1) {
        if (idx == k) {
            if (!cur) return;
            uint32_t n2 = n1, tmp = n1;
            while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; n2 |= (D.out[u] & mask); }
            if (n2 == mask) qks.push_back(cur);
            return;
        }
        dfs(idx + 1, cur, forb, n1);
        if (!((forb >> idx) & 1u)) {
            int v = verts[idx];
            dfs(idx + 1, cur | (1u << v), forb | adj[idx] | (1u << idx), n1 | (1u << v) | (D.out[v] & mask));
        }
    };
    dfs(0, 0, 0, 0);
    return qks;
}

bool is_qk_in_H(const Digraph& D, uint32_t q) {
    uint32_t full = (1u << D.n) - 1u;
    uint32_t n1 = q, tmp = q;
    while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; n1 |= D.out[u]; }
    uint32_t n2 = n1; tmp = n1;
    while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; n2 |= D.out[u]; }
    return n2 == full;
}

double solve_sim_restricted(const Digraph& D, const vector<uint32_t>& qks) {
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

vector<uint32_t> gen_cograph(int n, mt19937& rng) {
    vector<uint32_t> adj(n, 0);
    if (n <= 1) return adj;
    int k = 2 + (rng() % min(3, n - 1));
    vector<int> sizes(k, 1);
    for (int i = 0; i < n - k; i++) sizes[rng() % k]++;
    bool is_join = (rng() % 2 == 0);
    int off = 0;
    for (int p = 0; p < k; p++) {
        auto sub = gen_cograph(sizes[p], rng);
        for (int i = 0; i < sizes[p]; i++) adj[off + i] |= (sub[i] << off);
        if (is_join) {
            uint32_t mp = ((1u << sizes[p]) - 1u) << off;
            uint32_t mo = ((1u << n) - 1u) ^ mp;
            for (int i = 0; i < sizes[p]; i++) adj[off + i] |= mo;
        }
        off += sizes[p];
    }
    return adj;
}

int main() {
    mt19937 rng(2026);
    for (int dig : {0, 1}) {
        int tested = 0, fails_part = 0, empty_part = 0;
        double min_part = 1e9;
        for (int n1 = 1; n1 <= 6; n1++) {
            for (int n2 = 1; n2 <= 6; n2++) {
                int n = n1 + n2;
                if (n < 3 || n > 11) continue;
                for (int tr = 0; tr < 120; tr++) {
                    auto u1 = gen_cograph(n1, rng);
                    auto u2 = gen_cograph(n2, rng);
                    Digraph D{n, vector<uint32_t>(n, 0)};
                    auto orient_edge = [&](int i, int j) {
                        if (dig && rng() % 5 == 0) { D.out[i] |= (1u << j); D.out[j] |= (1u << i); }
                        else if (rng() % 2) D.out[i] |= (1u << j);
                        else D.out[j] |= (1u << i);
                    };
                    for (int i = 0; i < n1; i++) for (int j = i + 1; j < n1; j++) if ((u1[i] >> j) & 1u) orient_edge(i, j);
                    for (int i = 0; i < n2; i++) for (int j = i + 1; j < n2; j++) if ((u2[i] >> j) & 1u) orient_edge(n1 + i, n1 + j);
                    for (int i = 0; i < n1; i++) for (int j = 0; j < n2; j++) orient_edge(i, n1 + j);
                    if (!is_sf(D)) continue;
                    tested++;
                    uint32_t m1 = (1u << n1) - 1u;
                    uint32_t m2 = ((1u << n2) - 1u) << n1;
                    auto q1 = get_qks_sub(D, m1);
                    auto q2 = get_qks_sub(D, m2);
                    vector<uint32_t> part_qks;
                    for (uint32_t q : q1) if (is_qk_in_H(D, q)) part_qks.push_back(q);
                    for (uint32_t q : q2) if (is_qk_in_H(D, q)) part_qks.push_back(q);
                    if (part_qks.empty()) { empty_part++; fails_part++; continue; }
                    double t = solve_sim_restricted(D, part_qks);
                    if (t < min_part) min_part = t;
                    if (t < 0.5 - 1e-6) {
                        fails_part++;
                        if (fails_part <= 3) cout << "PART-QK FAIL dig=" << dig << " n1=" << n1 << " n2=" << n2 << " t=" << t << "\n";
                    }
                }
            }
        }
        cout << "Cograph join PART-QK Sim(H) (dig=" << dig << "): tested=" << tested
             << " empty_part=" << empty_part << " fails=" << fails_part
             << " min_t=" << fixed << setprecision(6) << min_part << "\n";
    }
    return 0;
}
