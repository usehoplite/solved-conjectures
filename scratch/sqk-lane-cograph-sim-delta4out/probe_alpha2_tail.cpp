#include <bits/stdc++.h>
using namespace std;

// Simplex LP: max c^T x s.t. A x <= b, x >= 0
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

struct Digraph {
    int n;
    vector<uint32_t> out;
};

bool has_alpha_le_2(const Digraph& D) {
    int n = D.n;
    vector<uint32_t> adj(n, 0);
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            if (((D.out[i] >> j) & 1u) || ((D.out[j] >> i) & 1u)) adj[i] |= (1u << j);
    for (int i = 0; i < n; i++) {
        uint32_t mi = (~(adj[i] | (1u << i))) & ((1u << n) - 1u);
        for (int j = i + 1; j < n; j++) if ((mi >> j) & 1u) {
            uint32_t mij = mi & (~(adj[j] | (1u << j)));
            if (mij >> (j + 1)) return false;
        }
    }
    return true;
}

// Compute M_QK(u) and whether u in S_ok
// u in S_ok iff {u} is a QK OR val_cov(M_QK(u) -> M(u)) >= 1/2
vector<int> compute_S_ok(const Digraph& D) {
    int n = D.n;
    uint32_t full = (1u << n) - 1u;
    vector<uint32_t> adj(n, 0), reach2(n, 0);
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < n; j++)
            if (((D.out[i] >> j) & 1u) || ((D.out[j] >> i) & 1u)) adj[i] |= (1u << j);
        uint32_t n1 = (1u << i) | D.out[i];
        uint32_t n2 = n1;
        uint32_t tmp = n1;
        while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; n2 |= D.out[u]; }
        reach2[i] = n2;
    }
    vector<int> s_ok;
    for (int u = 0; u < n; u++) {
        if (reach2[u] == full) { s_ok.push_back(u); continue; }
        uint32_t mu = full & ~(adj[u] | (1u << u));
        vector<int> M_list, Mqk_list;
        for (int v = 0; v < n; v++) if ((mu >> v) & 1u) {
            M_list.push_back(v);
            if ((reach2[u] | reach2[v]) == full) Mqk_list.push_back(v);
        }
        if (Mqk_list.empty()) continue;
        // LP: max t s.t. sum_{w in Mqk} q_w = 1, t - sum_{w in Mqk: v in N+[w]} q_w <= 0 for v in M(u)
        int k = (int)Mqk_list.size();
        int m = (int)M_list.size();
        vector<vector<double>> A(m + 2, vector<double>(k + 1, 0.0));
        vector<double> b(m + 2, 0.0), c(k + 1, 0.0);
        c[k] = 1.0;
        for (int j = 0; j < k; j++) { A[0][j] = 1.0; A[1][j] = -1.0; }
        b[0] = 1.0; b[1] = -1.0;
        for (int i = 0; i < m; i++) {
            int v = M_list[i];
            A[2 + i][k] = 1.0;
            for (int j = 0; j < k; j++) {
                int w = Mqk_list[j];
                if (w == v || ((D.out[w] >> v) & 1u)) A[2 + i][j] = -1.0;
            }
        }
        Simplex lp(A, b, c);
        auto [ok, x] = lp.solve_x();
        if (ok && x[k] >= 0.5 - 1e-7) s_ok.push_back(u);
    }
    return s_ok;
}

// Check if skew-symmetric game M restricted to S_ok covers ALL v in V at >= 1/2
// Even better: check if there exists p in Delta(S_ok) such that for ALL v in V,
// p(N-[v]) + 0.5 * p(M(v)) >= 0.5!
// Let's check BOTH: (A) ANY M_{S_ok, S_ok} p <= 0, and (B) optimal p in Delta(S_ok) maximizing min_{v in V} (p(N-[v]) + 0.5 p(M(v)))
pair<double, double> test_S_ok_bipartisan(const Digraph& D) {
    int n = D.n;
    auto S = compute_S_ok(D);
    int k = (int)S.size();
    if (k == 0) return {-1.0, -1.0};

    // (B) Max t s.t. p in Delta(S), for all v in V: t - sum_{u in S} coeff(u,v) p_u <= 0
    // where coeff(u,v) = 1 if u == v or u -> v, 0.5 if u in M(v), else 0.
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
            else if (!((D.out[v] >> u) & 1u)) coeff = 0.5; // non-adjacent
            A[2 + v][j] = -coeff;
        }
    }
    Simplex lpB(A, b, c);
    auto [okB, xB] = lpB.solve_x();
    double valB = okB ? xB[k] : -1.0;

    // (A) Solve skew-symmetric game M on S: find p in Delta(S) s.t. M_{S,S} p <= 0 (i.e. sum_{u in S} M_{v,u} p_u <= 0 for all v in S)
    // Wait: M_{vu} = +1 if v->u only, -1 if u->v only, 0 otherwise.
    vector<vector<double>> As(k + 2, vector<double>(k, 0.0));
    vector<double> bs(k + 2, 0.0), cs(k, 0.0);
    for (int j = 0; j < k; j++) { As[0][j] = 1.0; As[1][j] = -1.0; }
    bs[0] = 1.0; bs[1] = -1.0;
    for (int i = 0; i < k; i++) {
        int v = S[i];
        for (int j = 0; j < k; j++) {
            int u = S[j];
            bool vu = (D.out[v] >> u) & 1u;
            bool uv = (D.out[u] >> v) & 1u;
            As[2 + i][j] = (vu && !uv) ? 1.0 : ((uv && !vu) ? -1.0 : 0.0);
        }
    }
    Simplex lpA(As, bs, cs);
    auto [okA, pA] = lpA.solve_x();
    double valA = -1.0;
    if (okA) {
        valA = 1e9;
        for (int v = 0; v < n; v++) {
            double cov = 0.0;
            for (int j = 0; j < k; j++) {
                int u = S[j];
                if (u == v || ((D.out[u] >> v) & 1u)) cov += pA[j];
                else if (!((D.out[v] >> u) & 1u)) cov += 0.5 * pA[j];
            }
            valA = min(valA, cov);
        }
    }
    return {valA, valB};
}

Digraph gen_alpha2(int n, bool digons, mt19937& rng) {
    // Start with a random split into 2 cliques (since every alpha<=2 graph has complement triangle-free;
    // even better: generate random triangle-free graph for non-edges!)
    // Simple: start from complete graph, randomly delete edges while keeping alpha <= 2 (no triangle of non-edges).
    vector<uint32_t> nonedge(n, 0);
    int steps = rng() % (n * n / 2 + 1);
    for (int s = 0; s < steps; s++) {
        int u = rng() % n, v = rng() % n;
        if (u == v || ((nonedge[u] >> v) & 1u)) continue;
        if ((nonedge[u] & nonedge[v]) == 0) {
            nonedge[u] |= (1u << v);
            nonedge[v] |= (1u << u);
        }
    }
    Digraph D{n, vector<uint32_t>(n, 0)};
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            if (!((nonedge[i] >> j) & 1u)) {
                if (digons) {
                    int r = rng() % 5;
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

bool is_sf(const Digraph& D) {
    uint32_t has_in = 0;
    for (int i = 0; i < D.n; i++) has_in |= D.out[i];
    return has_in == ((1u << D.n) - 1u);
}

int main() {
    // Test G6_Bip_NoQK_A and G6_Bip_NoQK_B from Lane 92
    Digraph GA{6, {12, 57, 2, 36, 9, 17}};
    Digraph GB{6, {32, 1, 24, 16, 34, 6}};
    auto [aA, bA] = test_S_ok_bipartisan(GA);
    auto [aB, bB] = test_S_ok_bipartisan(GB);
    cout << "G6_Bip_NoQK_A: S_ok_bip=" << aA << " S_ok_opt=" << bA << " |S_ok|=" << compute_S_ok(GA).size() << "\n";
    cout << "G6_Bip_NoQK_B: S_ok_bip=" << aB << " S_ok_opt=" << bB << " |S_ok|=" << compute_S_ok(GB).size() << "\n";

    mt19937 rng(12345);
    for (int dig = 0; dig <= 1; dig++) {
        int tested = 0, failA = 0, failB = 0, full_S = 0;
        double minA = 1e9, minB = 1e9;
        Digraph worstA, worstB;
        for (int n = 5; n <= 11; n++) {
            int trials = (n <= 8 ? 4000 : 2500);
            for (int tr = 0; tr < trials; tr++) {
                auto D = gen_alpha2(n, dig == 1, rng);
                if (!is_sf(D)) continue;
                tested++;
                auto S = compute_S_ok(D);
                if ((int)S.size() == n) full_S++;
                auto [vA, vB] = test_S_ok_bipartisan(D);
                if (vA < minA) { minA = vA; worstA = D; }
                if (vB < minB) { minB = vB; worstB = D; }
                if (vA < 0.5 - 1e-6) {
                    failA++;
                    if (failA <= 3) {
                        cout << "FAIL_A dig=" << dig << " n=" << n << " vA=" << vA << " vB=" << vB << " |S_ok|=" << S.size() << " out=[";
                        for (int i = 0; i < n; i++) cout << D.out[i] << (i + 1 < n ? "," : "");
                        cout << "]\n";
                    }
                }
                if (vB < 0.5 - 1e-6) {
                    failB++;
                    if (failB <= 3) {
                        cout << "FAIL_B dig=" << dig << " n=" << n << " vB=" << vB << " |S_ok|=" << S.size() << " out=[";
                        for (int i = 0; i < n; i++) cout << D.out[i] << (i + 1 < n ? "," : "");
                        cout << "]\n";
                    }
                }
            }
        }
        cout << "alpha<=2 (dig=" << dig << "): tested=" << tested << " full_S_ok=" << full_S
             << " failA(skew_on_S_ok)=" << failA << " (minA=" << minA << ")"
             << " failB(opt_on_S_ok)=" << failB << " (minB=" << minB << ")\n";
    }
    return 0;
}
