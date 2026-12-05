#include <bits/stdc++.h>
using namespace std;

// Fast exact QK enumeration + LP solver for HDLottery_{-v}(S)
// Maximize t such that exists mu in Delta(QK(S)):
//   for u != v: Pr[u in Q] <= 1 - t   (Wait: we want Pr[u in Q] <= 1/2, Pr[u in N+[Q]] >= 1/2,
//               and 0.5*Pr[v in Q] + Pr[v in N+(Q)] >= 1/2)
// Let's parameterize uniformly by maximizing t such that:
//   for u != v: 1 - Pr[u in Q] >= t  (i.e. Pr[u in Q] <= 1 - t, so t >= 1/2 <=> Pr[u in Q] <= 1/2)
//   for u != v: Pr[u in N+[Q]] >= t
//   for v:      0.5 * Pr[v in Q] + Pr[v in N+(Q)] >= t
// Then HDLottery_{-v}(S) holds iff opt t >= 1/2!

struct Digraph {
    int n;
    uint32_t out[16];
    uint32_t in[16];
};

bool is_source_free(const Digraph& D) {
    for (int i = 0; i < D.n; i++) if (D.in[i] == 0) return false;
    return true;
}

bool is_sc(const Digraph& D) {
    uint32_t full = (1u << D.n) - 1;
    // BFS from 0 forward
    uint32_t vis = 1, q = 1;
    while (q) {
        int u = __builtin_ctz(q); q &= q - 1;
        uint32_t nxt = D.out[u] & ~vis;
        vis |= nxt; q |= nxt;
    }
    if (vis != full) return false;
    // BFS from 0 backward
    vis = 1; q = 1;
    while (q) {
        int u = __builtin_ctz(q); q &= q - 1;
        uint32_t nxt = D.in[u] & ~vis;
        vis |= nxt; q |= nxt;
    }
    return vis == full;
}

void enum_qks(const Digraph& D, vector<uint32_t>& qks) {
    qks.clear();
    int n = D.n;
    uint32_t full = (1u << n) - 1;
    // Precompute N+[u] and N++[u]
    uint32_t np[16], npp[16];
    for (int u = 0; u < n; u++) {
        np[u] = (1u << u) | D.out[u];
        uint32_t s = np[u];
        uint32_t m = D.out[u];
        while (m) {
            int w = __builtin_ctz(m); m &= m - 1;
            s |= D.out[w];
        }
        npp[u] = s;
    }
    // Backtrack independent sets
    function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forbid, uint32_t cov2) {
        if (cov2 == full) {
            // Can still add vertices, so record cur and continue
            qks.push_back(cur);
        }
        if (idx == n) return;
        // Pruning: if even all remaining non-forbidden vertices cannot cover missing vertices
        uint32_t rem_cov = cov2;
        for (int i = idx; i < n; i++) {
            if (!(forbid & (1u << i))) rem_cov |= npp[i];
        }
        if (rem_cov != full) return;
        for (int i = idx; i < n; i++) {
            if (!(forbid & (1u << i))) {
                dfs(i + 1, cur | (1u << i), forbid | (1u << i) | D.out[i] | D.in[i], cov2 | npp[i]);
            }
        }
    };
    dfs(0, 0, 0, 0);
}

// Dual simplex / revised simplex for:
// max t s.t. A * x >= t * 1, sum(x) = 1, x >= 0
// Equivalently: min_{y >= 0, sum(y)=1} max_j (y^T A)_j
// Wait: we can solve standard LP:
// min z = sum_i y_i  s.t.  A^T y >= 1? No, entries of A are in [0, 1.5], all >= 0!
// Since all A_{ij} >= 0, for t > 0: set x' = x / t >= 0.
// Then sum(x') = 1/t, A * x' >= 1.
// So max t  <=>  min sum(x')  s.t.  A * x' >= 1, x' >= 0!
// Dual: max sum(y)  s.t.  A^T y <= 1, y >= 0!
// That's a standard LP with <= constraints and all RHS = 1, feasible at y = 0!
// Let's solve max sum(y) s.t. A^T y <= 1, y >= 0 via standard Simplex!
// Wait: rows of A are constraints (2n - 1 rows), cols of A are QKs (m cols).
// So in the dual, there are (2n - 1) variables y_i and m constraints (A^T y)_j <= 1!
// Usually m <= 200 and 2n-1 <= 23, so dual simplex or primal simplex on m constraints x (2n-1) vars is super fast!

double solve_hdl_minus_v(const Digraph& D, const vector<uint32_t>& qks, int v) {
    int n = D.n;
    int m = (int)qks.size();
    if (m == 0) return 0.0;
    int R = 2 * n - 1; // number of y variables
    // Build A[R][m]
    // Rows 0..n-2: 1 - 1_{u in Q} for u != v
    // Rows n-1..2n-3: 1_{u in N+[Q]} for u != v
    // Row 2n-2: 0.5 * 1_{v in Q} + 1_{v in N+(Q)}
    vector<vector<double>> T(m + 1, vector<double>(R + m + 1, 0.0));
    // Precompute N+(Q) for each Q
    for (int j = 0; j < m; j++) {
        uint32_t Q = qks[j];
        uint32_t nplus = 0;
        uint32_t tmp = Q;
        while (tmp) {
            int w = __builtin_ctz(tmp); tmp &= tmp - 1;
            nplus |= D.out[w];
        }
        uint32_t nclosed = Q | nplus;
        int r = 0;
        for (int u = 0; u < n; u++) {
            if (u == v) continue;
            T[j][r++] = (Q & (1u << u)) ? 0.0 : 1.0;
        }
        for (int u = 0; u < n; u++) {
            if (u == v) continue;
            T[j][r++] = (nclosed & (1u << u)) ? 1.0 : 0.0;
        }
        double val_v = ((Q & (1u << v)) ? 0.5 : 0.0) + ((nplus & (1u << v)) ? 1.0 : 0.0);
        T[j][r++] = val_v;
        T[j][R + j] = 1.0; // slack
        T[j][R + m] = 1.0; // RHS
    }
    // Objective: max sum_{i=0}^{R-1} y_i => minimize -sum y_i => row m has -1 for i=0..R-1
    for (int i = 0; i < R; i++) T[m][i] = -1.0;
    T[m][R + m] = 0.0;

    // Simplex iterations
    int cols = R + m;
    for (int iter = 0; iter < 5000; iter++) {
        int piv_c = -1;
        double best = -1e-9;
        for (int c = 0; c < cols; c++) {
            if (T[m][c] < best) {
                best = T[m][c];
                piv_c = c;
            }
        }
        if (piv_c == -1) break;
        int piv_r = -1;
        double best_ratio = 1e100;
        for (int r = 0; r < m; r++) {
            if (T[r][piv_c] > 1e-9) {
                double ratio = T[r][cols] / T[r][piv_c];
                if (ratio < best_ratio - 1e-12) {
                    best_ratio = ratio;
                    piv_r = r;
                }
            }
        }
        if (piv_r == -1) {
            // Unbounded dual => primal infeasible (t = 0)
            return 0.0;
        }
        double piv = T[piv_r][piv_c];
        for (int c = 0; c <= cols; c++) T[piv_r][c] /= piv;
        for (int r = 0; r <= m; r++) {
            if (r == piv_r) continue;
            double factor = T[r][piv_c];
            if (fabs(factor) > 1e-12) {
                for (int c = 0; c <= cols; c++) T[r][c] -= factor * T[piv_r][c];
            }
        }
    }
    double dual_opt = T[m][cols]; // = 1 / t*
    if (dual_opt <= 1e-9) return 1.0;
    return 1.0 / dual_opt;
}

double min_hdl_minus_v(const Digraph& D, int& best_v, int& nqks) {
    vector<uint32_t> qks;
    enum_qks(D, qks);
    nqks = (int)qks.size();
    if (nqks == 0 || nqks > 400) return 1.0; // skip huge QK sets in SA
    double mn = 1e9;
    best_v = 0;
    for (int v = 0; v < D.n; v++) {
        double val = solve_hdl_minus_v(D, qks, v);
        if (val < mn) {
            mn = val;
            best_v = v;
        }
    }
    return mn;
}

void print_graph(const Digraph& D, int v, double val) {
    cout << "FOUND CE! n=" << D.n << " v=" << v << " val=" << fixed << setprecision(6) << val
         << " sc=" << is_sc(D) << " sf=" << is_source_free(D) << "\nEdges: [";
    bool first = true;
    for (int i = 0; i < D.n; i++) {
        for (int j = 0; j < D.n; j++) {
            if (D.out[i] & (1u << j)) {
                if (!first) cout << ", ";
                cout << "(" << i << "," << j << ")";
                first = false;
            }
        }
    }
    cout << "]\n" << flush;
}

int main() {
    mt19937 rng(42);
    double global_min = 1.0;
    int total_eval = 0;
    auto t0 = chrono::steady_clock::now();

    // Test both oriented and digon graphs, both SC and general source-free, for n=4..10
    for (int round = 0; round < 2000; round++) {
        auto now = chrono::steady_clock::now();
        if (chrono::duration<double>(now - t0).count() > 25.0) break;

        int n = 4 + (round % 7); // n = 4..10
        bool oriented = (round % 3 != 0);
        bool require_sc = (round % 2 == 0);

        Digraph D;
        D.n = n;
        memset(D.out, 0, sizeof(D.out));
        memset(D.in, 0, sizeof(D.in));
        // Start with a directed cycle 0->1->...->n-1->0
        for (int i = 0; i < n; i++) {
            int j = (i + 1) % n;
            D.out[i] |= (1u << j);
            D.in[j] |= (1u << i);
        }
        // Add random edges
        double p = 0.15 + 0.35 * (rng() % 100) / 100.0;
        for (int i = 0; i < n; i++) {
            for (int j = 0; j < n; j++) {
                if (i == j) continue;
                if (D.out[i] & (1u << j)) continue;
                if (oriented && (D.out[j] & (1u << i))) continue;
                if ((rng() % 1000) < p * 1000) {
                    D.out[i] |= (1u << j);
                    D.in[j] |= (1u << i);
                }
            }
        }
        int bv = 0, nq = 0;
        double cur = min_hdl_minus_v(D, bv, nq);
        total_eval++;
        if (cur < global_min - 1e-6) {
            global_min = cur;
            cout << "[round " << round << " n=" << n << " ori=" << oriented << " sc=" << is_sc(D)
                 << " qks=" << nq << "] new min = " << fixed << setprecision(6) << cur << " at v=" << bv << "\n" << flush;
            if (cur < 0.5 - 1e-6) {
                print_graph(D, bv, cur);
                return 0;
            }
        }

        // SA steps
        for (int step = 0; step < 60; step++) {
            Digraph D2 = D;
            int u = rng() % n, w = rng() % n;
            if (u == w) continue;
            if (D2.out[u] & (1u << w)) {
                D2.out[u] &= ~(1u << w);
                D2.in[w] &= ~(1u << u);
            } else {
                if (oriented && (D2.out[w] & (1u << u))) {
                    // reverse
                    D2.out[w] &= ~(1u << u);
                    D2.in[u] &= ~(1u << w);
                }
                D2.out[u] |= (1u << w);
                D2.in[w] |= (1u << u);
            }
            if (!is_source_free(D2)) continue;
            if (require_sc && !is_sc(D2)) continue;
            int bv2 = 0, nq2 = 0;
            double nxt = min_hdl_minus_v(D2, bv2, nq2);
            total_eval++;
            double temp = 0.03 * (1.0 - step / 60.0) + 0.002;
            if (nxt <= cur + 1e-9 || (exp((cur - nxt) / temp) > (rng() % 10000) / 10000.0)) {
                D = D2;
                cur = nxt;
                bv = bv2;
                if (cur < global_min - 1e-6) {
                    global_min = cur;
                    cout << "[round " << round << " step " << step << " n=" << n << " ori=" << oriented
                         << " sc=" << is_sc(D) << " qks=" << nq2 << "] new min = " << fixed << setprecision(6)
                         << cur << " at v=" << bv << "\n" << flush;
                    if (cur < 0.5 - 1e-6) {
                        print_graph(D, bv, cur);
                        return 0;
                    }
                }
            }
        }
    }
    cout << "Done. total_eval=" << total_eval << " global_min=" << fixed << setprecision(6) << global_min << "\n";
    return 0;
}
