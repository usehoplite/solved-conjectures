#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

using namespace std;

struct LPResult { bool feasible; double obj; vector<double> x; };

struct Simplex {
    int m, n;
    vector<vector<double>> T;
    vector<int> B, N;
    static constexpr double EPS = 1e-10;

    void pivot(int r, int s) {
        double inv = 1.0 / T[r][s];
        for (int i = 0; i <= m + 1; ++i) {
            if (i == r) continue;
            double f = T[i][s] * inv;
            if (fabs(f) < 1e-18) continue;
            for (int j = 0; j <= n + 1; ++j) if (j != s) T[i][j] -= f * T[r][j];
        }
        for (int j = 0; j <= n + 1; ++j) if (j != s) T[r][j] *= inv;
        for (int i = 0; i <= m + 1; ++i) if (i != r) T[i][s] *= -inv;
        T[r][s] = inv;
        swap(B[r], N[s]);
    }

    bool simplex_phase(int phase) {
        int x = (phase == 1 ? m + 1 : m);
        while (true) {
            int s = -1;
            for (int j = 0; j <= n; ++j) {
                if (phase == 2 && N[j] == -1) continue;
                if (s == -1 || T[x][j] < T[x][s] - EPS ||
                    (fabs(T[x][j] - T[x][s]) <= EPS && N[j] < N[s])) s = j;
            }
            if (T[x][s] >= -EPS) return true;
            int r = -1;
            for (int i = 0; i < m; ++i) {
                if (T[i][s] <= EPS) continue;
                if (r == -1) r = i;
                else {
                    double lhs = T[i][n + 1] / T[i][s];
                    double rhs = T[r][n + 1] / T[r][s];
                    if (lhs < rhs - EPS || (fabs(lhs - rhs) <= EPS && B[i] < B[r])) r = i;
                }
            }
            if (r == -1) return false;
            pivot(r, s);
        }
    }

    LPResult solve(const vector<vector<double>>& A, const vector<double>& b, const vector<double>& c) {
        m = (int)A.size(); n = (int)c.size();
        T.assign(m + 2, vector<double>(n + 2, 0.0));
        B.resize(m); N.resize(n + 1);
        for (int i = 0; i < m; ++i) {
            for (int j = 0; j < n; ++j) T[i][j] = A[i][j];
            T[i][n] = -1.0; T[i][n + 1] = b[i]; B[i] = n + i;
        }
        for (int j = 0; j < n; ++j) { T[m][j] = -c[j]; N[j] = j; }
        N[n] = -1; T[m + 1][n] = 1.0;
        int r = 0;
        for (int i = 1; i < m; ++i) if (T[i][n + 1] < T[r][n + 1]) r = i;
        if (T[r][n + 1] < -EPS) {
            pivot(r, n);
            if (!simplex_phase(1) || T[m + 1][n + 1] < -EPS) return {false, 0.0, {}};
            for (int i = 0; i < m; ++i) if (B[i] == -1) {
                int s = -1;
                for (int j = 0; j <= n; ++j)
                    if (s == -1 || T[i][j] < T[i][s] - EPS ||
                        (fabs(T[i][j] - T[i][s]) <= EPS && N[j] < N[s])) s = j;
                pivot(i, s);
            }
        }
        if (!simplex_phase(2)) return {false, 0.0, {}};
        vector<double> x(n, 0.0);
        for (int i = 0; i < m; ++i) if (B[i] >= 0 && B[i] < n) x[B[i]] = T[i][n + 1];
        return {true, T[m][n + 1], x};
    }
};

// Search for a source-free digraph G (with digons & sinks allowed!) on n vertices (vertex 0 = c)
// such that:
//   (1) NO independent set Q of G containing c=0 can 2-dominate V(G) (so c is NEVER in any QK of G v_c D_2),
//   (2) Every StrongSim(G) distribution (even ignoring 2-domination of c if c is covered externally!)
//       has Pr[c in N^+_G(Q)] <= 1/2 (e.g. d^-_G(c) == 1)!
// Wait: in G v_c D_2, c can be 2-dominated by D_2, AND vertices of V(G)\{c} are ONLY 2-dominated by Q cap V(G)
// UNLESS c in N^+_{D_2}(Q_2), in which case N^+_G(c) is ALSO 2-dominated by Q_2!
// Even stronger: if c has NO out-arcs in G (c is a SINK of G!) AND d^-_G(c) == 1 (say 1->c):
// Wait: if c is a SINK of G and 1->c is the only arc incident to c, then if c in Q, 1 not in Q,
// and Q\{c} can just be a QK of G-{c,1} that 2-dominates 1... unless NO indep set of G-{c,1} 2-dominates 1!
// Check! If G has n vertices, c=0 is a sink with N^-(0) = {1}, and we ALSO allow arcs c->y:
// we need: NO indep set Q of G with 0 in Q 2-dominates V(G)\{0}!

int main() {
    mt19937 rng(999);
    cout << "=== Searching for small gadget G (n=3..7, digons & sinks allowed) with d^-_G(0)=1 and 0 never in QK ===\n";
    for (int n = 3; n <= 7; ++n) {
        int found = 0;
        int trials = (n <= 5 ? 50000 : 100000);
        for (int t = 0; t < trials; ++t) {
            vector<uint32_t> out(n, 0), in(n, 0);
            // Vertex 0 = c, unique in-neighbor 1 -> 0
            out[1] |= 1u; in[0] |= 2u;
            // Random arcs among 1..n-1 and from 0 to 1..n-1
            for (int u = 0; u < n; ++u) {
                for (int v = 1; v < n; ++v) {
                    if (u == v) continue;
                    if (u == 0 && v == 1) continue; // avoid digon 0<->1 if we want, or allow? wait 0->1 doesn't hurt d^-(0)=1!
                    if (rng() % 100 < 45) { out[u] |= (1u << v); in[v] |= (1u << u); }
                }
            }
            // Source-free check
            bool sf = true;
            for (int v = 0; v < n; ++v) if (in[v] == 0) { sf = false; break; }
            if (!sf) continue;

            // Check if ANY independent set Q containing 0 2-dominates V(G)
            uint32_t full = (1u << n) - 1;
            bool has_qk_with_0 = false;
            for (uint32_t m = 1; m <= full; m += 2) { // bit 0 set
                bool indep = true;
                uint32_t np = m;
                for (int u = 0; u < n; ++u) {
                    if (m & (1u << u)) {
                        if (out[u] & m) { indep = false; break; }
                        np |= out[u];
                    }
                }
                if (!indep) continue;
                uint32_t npp = np;
                for (int u = 0; u < n; ++u) if (np & (1u << u)) npp |= out[u];
                if (npp == full) { has_qk_with_0 = true; break; }
            }
            if (!has_qk_with_0) {
                found++;
                if (found <= 3) {
                    cout << "  FOUND GADGET n=" << n << " (d^-(0)=1, 0 NEVER in any QK!): arcs:";
                    for (int u = 0; u < n; ++u)
                        for (int v = 0; v < n; ++v)
                            if (out[u] & (1u << v)) cout << " " << u << "->" << v;
                    cout << "\n";
                }
                break;
            }
        }
        cout << "n=" << n << ": found=" << found << "\n";
    }

    // Also test: is there a digraph D where I(D, c) has 0 < p_min <= p_max < 0.5
    // when we allow DIGONS or specific structures (like C_4 + extensions)?
    cout << "\n=== Testing if p_min > 0 ALWAYS implies p_max == 0.5 (including digons, n=4..7) ===\n";
    int interior = 0, tested = 0;
    for (int n = 4; n <= 7; ++n) {
        for (int t = 0; t < 300; ++t) {
            vector<uint32_t> out(n, 0), in(n, 0);
            for (int i = 0; i < n; ++i) { out[i] |= (1u << ((i + 1) % n)); in[(i + 1) % n] |= (1u << i); }
            for (int u = 0; u < n; ++u)
                for (int v = 0; v < n; ++v)
                    if (u != v && rng() % 100 < 25) { out[u] |= (1u << v); in[v] |= (1u << u); }
            // All QKs
            uint32_t full = (1u << n) - 1;
            vector<uint32_t> qks;
            for (uint32_t m = 1; m <= full; ++m) {
                bool indep = true; uint32_t np = m;
                for (int u = 0; u < n; ++u) if (m & (1u << u)) {
                    if (out[u] & m) { indep = false; break; }
                    np |= out[u];
                }
                if (!indep) continue;
                uint32_t npp = np;
                for (int u = 0; u < n; ++u) if (np & (1u << u)) npp |= out[u];
                if (npp == full) qks.push_back(m);
            }
            int k = (int)qks.size();
            vector<vector<double>> A; vector<double> b;
            A.push_back(vector<double>(k, 1.0)); b.push_back(1.0);
            A.push_back(vector<double>(k, -1.0)); b.push_back(-1.0);
            for (int v = 0; v < n; ++v) {
                vector<double> r_in(k, 0.0), r_cov(k, 0.0);
                for (int j = 0; j < k; ++j) {
                    if (qks[j] & (1u << v)) r_in[j] = 1.0;
                    uint32_t np = qks[j];
                    for (int u = 0; u < n; ++u) if (qks[j] & (1u << u)) np |= out[u];
                    if (np & (1u << v)) r_cov[j] = -1.0;
                }
                A.push_back(r_in); b.push_back(0.5);
                A.push_back(r_cov); b.push_back(-0.5);
            }
            for (int c = 0; c < n; ++c) {
                tested++;
                vector<double> op(k, 0.0), on(k, 0.0);
                for (int j = 0; j < k; ++j) if (qks[j] & (1u << c)) { op[j] = 1.0; on[j] = -1.0; }
                Simplex sp;
                auto rmax = sp.solve(A, b, op);
                auto rmin = sp.solve(A, b, on);
                double pmin = -rmin.obj, pmax = rmax.obj;
                if (pmin > 1e-6 && pmax < 0.5 - 1e-6) {
                    interior++;
                    if (interior <= 3) cout << "  INTERIOR n=" << n << " c=" << c << " [" << pmin << "," << pmax << "]\n";
                }
            }
        }
    }
    cout << "Digon-bearing SC tested " << tested << " pairs: strict_interior = " << interior << "\n";
    return 0;
}
