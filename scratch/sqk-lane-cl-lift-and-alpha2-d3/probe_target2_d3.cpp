#include <bits/stdc++.h>
using namespace std;

// Fast simplex / LP solver for small rectangular games:
// Maximize v s.t. sum_j p_j A[i][j] >= v for all i, sum p_j = 1, p_j >= 0.
// Here A is n x m, entries in {0, 0.5, 1}.
// Dual: minimize t s.t. sum_i w_i A[i][j] <= t for all j, sum w_i = 1, w_i >= 0.
// Solve by standard two-phase / revised simplex in double (exact verify later).
double solve_game_lp(const vector<vector<double>>& A, vector<double>* out_w = nullptr) {
    int n = (int)A.size();
    int m = (int)A[0].size();
    if (m == 0) return 0.0;
    // Minimize t s.t. sum_i w_i A[i][j] - t <= 0 (m constraints), sum_i w_i = 1, w_i >= 0.
    // Substitute t >= 0: since A >= 0, t in [0, 1].
    // Actually maximize v: dual of min t is max v s.t. A^T p >= v 1, 1^T p = 1, p >= 0.
    // Let's solve Primal: min sum_i y_i s.t. sum_i y_i A[i][j] >= 1? Wait: min t is
    // equivalent to: let x_i = w_i / t, maximize sum x_i s.t. A^T x <= 1, x >= 0!
    // Wait: if optimal t = 0, then some w >= 0 has A^T w <= 0, i.e., a row of A is all 0 -> not possible if each col has >= 0.5?
    // Wait: in V x S_ok, A[i][j] = r_{u_j}(i), where r_u(y) = 1 if y in N+[u], 0.5 if y in M(u), 0 else.
    // Since u_j in N+[u_j], every column has at least one 1, and every row i could have 0s if i not in N+[u] u M(u) for all u in S_ok!
    // If a row i is all 0, then w = e_i gives t = 0!
    // To avoid division by 0, shift A' = A + 1. Then t' = t + 1 >= 1, so x_i = w_i / t' satisfies:
    // Maximize sum_{i=0}^{n-1} x_i subject to sum_i x_i (A[i][j] + 1) <= 1 for j=0..m-1, x_i >= 0.
    // Optimal value is 1 / (t + 1), so t = 1 / opt - 1!
    // Standard simplex tableau: m rows (constraints), n + m + 1 cols (x_0..x_{n-1}, s_0..s_{m-1}, rhs).
    int R = m, C = n + m;
    vector<vector<double>> T(R + 1, vector<double>(C + 1, 0.0));
    for (int j = 0; j < m; ++j) {
        for (int i = 0; i < n; ++i) T[j][i] = A[i][j] + 1.0;
        T[j][n + j] = 1.0;
        T[j][C] = 1.0;
    }
    for (int i = 0; i < n; ++i) T[R][i] = -1.0; // maximize sum x_i -> minimize -sum x_i
    vector<int> basis(R);
    for (int j = 0; j < R; ++j) basis[j] = n + j;

    for (int iter = 0; iter < 500; ++iter) {
        int col = -1;
        double best = -1e-11;
        for (int c = 0; c < C; ++c) {
            if (T[R][c] < best) { best = T[R][c]; col = c; }
        }
        if (col == -1) break;
        int row = -1;
        double min_rat = 1e30;
        for (int r = 0; r < R; ++r) {
            if (T[r][col] > 1e-11) {
                double rat = T[r][C] / T[r][col];
                if (rat < min_rat - 1e-12 || (fabs(rat - min_rat) <= 1e-12 && basis[r] < basis[row])) {
                    min_rat = rat;
                    row = r;
                }
            }
        }
        if (row == -1) break;
        basis[row] = col;
        double piv = T[row][col];
        for (int c = 0; c <= C; ++c) T[row][c] /= piv;
        for (int r = 0; r <= R; ++r) {
            if (r == row) continue;
            double f = T[r][col];
            if (fabs(f) > 1e-14) {
                for (int c = 0; c <= C; ++c) T[r][c] -= f * T[row][c];
            }
        }
    }
    double opt = T[R][C];
    double val = (opt > 1e-12) ? (1.0 / opt - 1.0) : 0.0;
    if (out_w) {
        out_w->assign(n, 0.0);
        for (int r = 0; r < R; ++r) {
            if (basis[r] < n) (*out_w)[basis[r]] = T[r][C] / opt;
        }
    }
    return val;
}

struct Alpha2 {
    int n;
    uint32_t out[20], in[20], nonadj[20];
    Alpha2(int n=0): n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); memset(nonadj, 0, sizeof(nonadj)); }
    void rebuild_nonadj() {
        uint32_t full = (1u << n) - 1;
        for (int i = 0; i < n; ++i) {
            nonadj[i] = full & ~(out[i] | in[i] | (1u << i));
        }
    }
    int max_nonadj_deg() const {
        int d = 0;
        for (int i = 0; i < n; ++i) d = max(d, __builtin_popcount(nonadj[i]));
        return d;
    }
    bool is_alpha2() const {
        for (int i = 0; i < n; ++i) {
            uint32_t mi = nonadj[i];
            for (int j = i + 1; j < n; ++j) {
                if ((mi >> j) & 1) {
                    if (mi & nonadj[j]) return false;
                }
            }
        }
        return true;
    }
    // Check if u is B-covered
    bool is_bcov(int u) const {
        uint32_t full = (1u << n) - 1;
        uint32_t n1 = (1u << u) | out[u];
        uint32_t n2 = n1;
        for (int x = 0; x < n; ++x) if ((n1 >> x) & 1) n2 |= out[x];
        uint32_t B = full & ~n2;
        uint32_t M = nonadj[u];
        for (int b = 0; b < n; ++b) {
            if ((B >> b) & 1) {
                uint32_t nminus_b = (1u << b) | in[b];
                if ((nminus_b & M) == 0) return true;
            }
        }
        return false;
    }
    bool is_bcov_irred() const {
        for (int u = 0; u < n; ++u) if (is_bcov(u)) return false;
        return true;
    }
    // Check if u is in S_ok(D)
    bool is_sok(int u) const {
        uint32_t full = (1u << n) - 1;
        uint32_t n1 = (1u << u) | out[u];
        uint32_t n2 = n1;
        for (int x = 0; x < n; ++x) if ((n1 >> x) & 1) n2 |= out[x];
        uint32_t B = full & ~n2;
        if (B == 0) return true; // king
        uint32_t M = nonadj[u];
        vector<int> mverts, mqk;
        for (int x = 0; x < n; ++x) {
            if ((M >> x) & 1) {
                mverts.push_back(x);
                // Check if {u, x} is QK: B <= N++(x)
                uint32_t x1 = (1u << x) | out[x];
                uint32_t x2 = x1;
                for (int y = 0; y < n; ++y) if ((x1 >> y) & 1) x2 |= out[y];
                if ((B & ~x2) == 0) mqk.push_back(x);
            }
        }
        if (mqk.empty()) return false;
        // Check if M_QK(u) can cover M(u) at >= 1/2
        int mr = (int)mverts.size(), mc = (int)mqk.size();
        vector<vector<double>> A(mr, vector<double>(mc, 0.0));
        for (int i = 0; i < mr; ++i) {
            int y = mverts[i];
            for (int j = 0; j < mc; ++j) {
                int x = mqk[j];
                if (x == y || ((out[x] >> y) & 1)) A[i][j] = 1.0;
            }
        }
        return solve_game_lp(A) >= 0.5 - 1e-9;
    }
    double eval_vsok_lp(int* out_non_sok = nullptr) const {
        vector<int> sok;
        for (int u = 0; u < n; ++u) if (is_sok(u)) sok.push_back(u);
        if (out_non_sok) *out_non_sok = n - (int)sok.size();
        if (sok.empty()) return 0.0;
        vector<vector<double>> A(n, vector<double>(sok.size(), 0.0));
        for (int j = 0; j < (int)sok.size(); ++j) {
            int u = sok[j];
            for (int y = 0; y < n; ++y) {
                if (y == u || ((out[u] >> y) & 1)) A[y][j] = 1.0;
                else if ((nonadj[u] >> y) & 1) A[y][j] = 0.5;
            }
        }
        return solve_game_lp(A);
    }
};

// Generate random Delta(D_bar) <= 3, alpha(D) <= 2 digraph (co-bipartite or general)
Alpha2 rand_d3_alpha2(int n, bool cobip, mt19937& rng) {
    Alpha2 D(n);
    uniform_real_distribution<double> U(0, 1);
    vector<int> side(n);
    for (int i = 0; i < n; ++i) side[i] = (i < n/2) ? 0 : 1;
    // Pick random matching / subcubic triangle-free graph for D_bar
    int deg[20] = {};
    bool na[20][20] = {};
    vector<pair<int,int>> pairs;
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j) {
            if (cobip && side[i] == side[j]) continue;
            pairs.push_back({i, j});
        }
    shuffle(pairs.begin(), pairs.end(), rng);
    for (auto [i, j] : pairs) {
        if (deg[i] >= 3 || deg[j] >= 3) continue;
        bool tri = false;
        if (!cobip) {
            for (int k = 0; k < n; ++k) if (na[i][k] && na[j][k]) { tri = true; break; }
        }
        if (!tri && U(rng) < 0.75) {
            na[i][j] = na[j][i] = true;
            deg[i]++; deg[j]++;
        }
    }
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            if (na[i][j]) continue;
            if (U(rng) < 0.5) { D.out[i] |= (1u<<j); D.in[j] |= (1u<<i); }
            else { D.out[j] |= (1u<<i); D.in[i] |= (1u<<j); }
        }
    }
    D.rebuild_nonadj();
    return D;
}

int main() {
    mt19937 rng(12345);
    uniform_real_distribution<double> U(0, 1);
    cout << "=== Target 2: Deep SA on B-covered-irred alpha<=2 with Delta(D_bar)<=3 ===" << endl;
    for (int n : {7, 8, 9, 10, 11, 12, 13, 14}) {
        double best_irred = 1e9, best_any = 1e9;
        int irred_evals = 0, total_evals = 0, max_nonsok_irred = 0;
        Alpha2 best_D;
        int restarts = (n <= 10 ? 40 : 25);
        int steps = (n <= 10 ? 400 : 300);
        for (int r = 0; r < restarts; ++r) {
            Alpha2 cur = rand_d3_alpha2(n, r % 2 == 0, rng);
            auto score_of = [&](const Alpha2& G) -> double {
                int ns = 0;
                double lp = G.eval_vsok_lp(&ns);
                int bcov_cnt = 0;
                for (int u = 0; u < G.n; ++u) if (G.is_bcov(u)) bcov_cnt++;
                total_evals++;
                if (lp < best_any) best_any = lp;
                if (bcov_cnt == 0) {
                    irred_evals++;
                    max_nonsok_irred = max(max_nonsok_irred, ns);
                    if (lp < best_irred) { best_irred = lp; best_D = G; }
                }
                return lp + 0.08 * bcov_cnt - 0.005 * ns;
            };
            double cur_sc = score_of(cur);
            for (int st = 0; st < steps; ++st) {
                double T = 0.05 * pow(0.01, (double)st / steps);
                Alpha2 nxt = cur;
                int move = rng() % 10;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                bool is_na = (nxt.nonadj[u] >> v) & 1;
                if (move < 7 && !is_na) {
                    // Flip arc between u and v
                    if ((nxt.out[u] >> v) & 1) {
                        nxt.out[u] &= ~(1u<<v); nxt.in[v] &= ~(1u<<u);
                        nxt.out[v] |= (1u<<u); nxt.in[u] |= (1u<<v);
                    } else {
                        nxt.out[v] &= ~(1u<<u); nxt.in[u] &= ~(1u<<v);
                        nxt.out[u] |= (1u<<v); nxt.in[v] |= (1u<<u);
                    }
                } else if (is_na) {
                    // Add arc between u and v
                    if (rng() % 2) { nxt.out[u] |= (1u<<v); nxt.in[v] |= (1u<<u); }
                    else { nxt.out[v] |= (1u<<u); nxt.in[u] |= (1u<<v); }
                    nxt.rebuild_nonadj();
                } else {
                    // Try making u, v non-adjacent if deg<=2 and no triangle in D_bar
                    if (__builtin_popcount(nxt.nonadj[u]) < 3 && __builtin_popcount(nxt.nonadj[v]) < 3 &&
                        (nxt.nonadj[u] & nxt.nonadj[v]) == 0) {
                        nxt.out[u] &= ~(1u<<v); nxt.in[v] &= ~(1u<<u);
                        nxt.out[v] &= ~(1u<<u); nxt.in[u] &= ~(1u<<v);
                        nxt.rebuild_nonadj();
                    } else continue;
                }
                double nxt_sc = score_of(nxt);
                if (nxt_sc < cur_sc || U(rng) < exp((cur_sc - nxt_sc) / T)) {
                    cur = nxt; cur_sc = nxt_sc;
                }
            }
        }
        cout << "n=" << n << " total=" << total_evals << " irred=" << irred_evals
             << " min_irred_LP=" << fixed << setprecision(6) << best_irred
             << " (max_nonSok=" << max_nonsok_irred << ", min_any=" << best_any << ")" << endl;
    }
    return 0;
}
