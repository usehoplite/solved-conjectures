#include <bits/stdc++.h>
using namespace std;

double solve_game_lp(const vector<vector<double>>& A) {
    int n = (int)A.size(), m = (int)A[0].size();
    if (m == 0) return 0.0;
    int R = m, C = n + m;
    vector<vector<double>> T(R + 1, vector<double>(C + 1, 0.0));
    for (int j = 0; j < m; ++j) {
        for (int i = 0; i < n; ++i) T[j][i] = A[i][j] + 1.0;
        T[j][n + j] = 1.0; T[j][C] = 1.0;
    }
    for (int i = 0; i < n; ++i) T[R][i] = -1.0;
    vector<int> basis(R);
    for (int j = 0; j < R; ++j) basis[j] = n + j;
    for (int iter = 0; iter < 600; ++iter) {
        int col = -1; double best = -1e-11;
        for (int c = 0; c < C; ++c) if (T[R][c] < best) { best = T[R][c]; col = c; }
        if (col == -1) break;
        int row = -1; double min_rat = 1e30;
        for (int r = 0; r < R; ++r) if (T[r][col] > 1e-11) {
            double rat = T[r][C] / T[r][col];
            if (rat < min_rat - 1e-12 || (fabs(rat - min_rat) <= 1e-12 && basis[r] < basis[row])) {
                min_rat = rat; row = r;
            }
        }
        if (row == -1) break;
        basis[row] = col;
        double piv = T[row][col];
        for (int c = 0; c <= C; ++c) T[row][c] /= piv;
        for (int r = 0; r <= R; ++r) if (r != row && fabs(T[r][col]) > 1e-14) {
            double f = T[r][col];
            for (int c = 0; c <= C; ++c) T[r][c] -= f * T[row][c];
        }
    }
    double opt = T[R][C];
    return (opt > 1e-12) ? (1.0 / opt - 1.0) : 0.0;
}

struct Alpha2 {
    int n;
    uint32_t out[20], in[20], nonadj[20];
    Alpha2(int n=0): n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); memset(nonadj, 0, sizeof(nonadj)); }
    void rebuild_nonadj() {
        uint32_t full = (1u << n) - 1;
        for (int i = 0; i < n; ++i) nonadj[i] = full & ~(out[i] | in[i] | (1u << i));
    }
    void set_arc(int u, int v) {
        out[u] |= (1u<<v); in[v] |= (1u<<u);
        out[v] &= ~(1u<<u); in[u] &= ~(1u<<v);
    }
    void set_nonadj(int u, int v) {
        out[u] &= ~(1u<<v); in[v] &= ~(1u<<u);
        out[v] &= ~(1u<<u); in[u] &= ~(1u<<v);
    }
    bool is_bcov(int u) const {
        uint32_t full = (1u << n) - 1;
        uint32_t n1 = (1u << u) | out[u], n2 = n1;
        for (int x = 0; x < n; ++x) if ((n1 >> x) & 1) n2 |= out[x];
        uint32_t B = full & ~n2, M = nonadj[u];
        for (int b = 0; b < n; ++b) if ((B >> b) & 1) {
            if ((((1u << b) | in[b]) & M) == 0) return true;
        }
        return false;
    }
    bool is_sok(int u) const {
        uint32_t full = (1u << n) - 1;
        uint32_t n1 = (1u << u) | out[u], n2 = n1;
        for (int x = 0; x < n; ++x) if ((n1 >> x) & 1) n2 |= out[x];
        uint32_t B = full & ~n2;
        if (B == 0) return true;
        uint32_t M = nonadj[u];
        vector<int> mv, mqk;
        for (int x = 0; x < n; ++x) if ((M >> x) & 1) {
            mv.push_back(x);
            uint32_t x1 = (1u<<x)|out[x], x2 = x1;
            for (int y = 0; y < n; ++y) if ((x1>>y)&1) x2 |= out[y];
            if ((B & ~x2) == 0) mqk.push_back(x);
        }
        if (mqk.empty()) return false;
        vector<vector<double>> A(mv.size(), vector<double>(mqk.size(), 0.0));
        for (int i = 0; i < (int)mv.size(); ++i)
            for (int j = 0; j < (int)mqk.size(); ++j)
                if (mqk[j] == mv[i] || ((out[mqk[j]] >> mv[i]) & 1)) A[i][j] = 1.0;
        return solve_game_lp(A) >= 0.5 - 1e-9;
    }
    double eval_vsok_lp(int* out_ns = nullptr) const {
        vector<int> sok;
        for (int u = 0; u < n; ++u) if (is_sok(u)) sok.push_back(u);
        if (out_ns) *out_ns = n - (int)sok.size();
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

// Seed a W7^sharp-like gadget at vertex 0:
// M(0) = {1,2,3} (C3: 1->2->3->1)
// B(0) = {4,5,6} (4,5,6 -> 0; 1->4, 2->5, 3->6; 4->2,3; 5->3,1; 6->1,2)
// Remaining vertices {7..n-1}: random tournament, mostly beaten by 0, and beaten by 4,5,6 so 4,5,6 stay in B(0)!
Alpha2 make_seeded_d3(int n, mt19937& rng) {
    Alpha2 D(n);
    uniform_real_distribution<double> U(0, 1);
    // Start with random tournament on all n
    for (int i = 0; i < n; ++i)
        for (int j = i+1; j < n; ++j)
            if (U(rng) < 0.5) D.set_arc(i, j); else D.set_arc(j, i);
    // M(0) = {1,2,3}
    D.set_nonadj(0, 1); D.set_nonadj(0, 2); D.set_nonadj(0, 3);
    D.set_arc(1, 2); D.set_arc(2, 3); D.set_arc(3, 1);
    // B(0) = {4,5,6}
    for (int b = 4; b <= 6; ++b) D.set_arc(b, 0);
    D.set_arc(1, 4); D.set_arc(4, 2); D.set_arc(4, 3);
    D.set_arc(2, 5); D.set_arc(5, 3); D.set_arc(5, 1);
    D.set_arc(3, 6); D.set_arc(6, 1); D.set_arc(6, 2);
    // Remaining vertices {7..n-1}: 0 -> x, and {4,5,6} -> x so x !-> {4,5,6}
    for (int x = 7; x < n; ++x) {
        D.set_arc(0, x);
        for (int b = 4; b <= 6; ++b) D.set_arc(b, x);
        for (int a = 1; a <= 3; ++a) D.set_arc(x, a); // so a doesn't 2-reach B(0) via x
    }
    D.rebuild_nonadj();
    return D;
}

int main() {
    mt19937 rng(999);
    uniform_real_distribution<double> U(0, 1);
    cout << "=== Seeded SA on B-covered-irred alpha<=2 with Delta(D_bar)<=3 ===" << endl;
    for (int n : {7, 8, 9, 10, 11, 12, 13, 14, 15, 16}) {
        double best_irred = 1e9;
        int irred_cnt = 0;
        Alpha2 best_D;
        int restarts = (n <= 12 ? 60 : 40);
        int steps = (n <= 12 ? 600 : 500);
        for (int r = 0; r < restarts; ++r) {
            Alpha2 cur = make_seeded_d3(n, rng);
            auto score_of = [&](const Alpha2& G) {
                int ns = 0;
                double lp = G.eval_vsok_lp(&ns);
                int bc = 0;
                for (int u = 0; u < G.n; ++u) if (G.is_bcov(u)) bc++;
                if (bc == 0) {
                    irred_cnt++;
                    if (lp < best_irred) { best_irred = lp; best_D = G; }
                }
                return lp + 0.15 * bc - 0.01 * min(ns, 3);
            };
            double cur_sc = score_of(cur);
            for (int st = 0; st < steps; ++st) {
                double T = 0.04 * pow(0.005, (double)st / steps);
                Alpha2 nxt = cur;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                bool is_na = (nxt.nonadj[u] >> v) & 1;
                int mv = rng() % 10;
                if (mv < 7 && !is_na) {
                    if ((nxt.out[u] >> v) & 1) nxt.set_arc(v, u);
                    else nxt.set_arc(u, v);
                } else if (is_na) {
                    if (rng() % 2) nxt.set_arc(u, v); else nxt.set_arc(v, u);
                    nxt.rebuild_nonadj();
                } else {
                    if (__builtin_popcount(nxt.nonadj[u]) < 3 && __builtin_popcount(nxt.nonadj[v]) < 3 &&
                        (nxt.nonadj[u] & nxt.nonadj[v]) == 0) {
                        nxt.set_nonadj(u, v);
                        nxt.rebuild_nonadj();
                    } else continue;
                }
                double nxt_sc = score_of(nxt);
                if (nxt_sc < cur_sc || U(rng) < exp((cur_sc - nxt_sc) / T)) {
                    cur = nxt; cur_sc = nxt_sc;
                }
            }
        }
        int ns = 0;
        double lp = best_D.n ? best_D.eval_vsok_lp(&ns) : 999.0;
        cout << "n=" << n << " irred_evals=" << irred_cnt << " min_irred_LP=" << fixed << setprecision(6) << best_irred
             << " (nonSok=" << ns << ")" << endl;
        if (best_irred < 0.5 - 1e-6) {
            cout << "  !!! COUNTEREXAMPLE TO Delta(D_bar)<=3 V x S_ok LP >= 1/2 at n=" << n << " LP=" << best_irred << endl;
            cout << "  non-edges:";
            for (int i = 0; i < n; ++i) for (int j = i+1; j < n; ++j)
                if ((best_D.nonadj[i] >> j) & 1) cout << " (" << i << "," << j << ")";
            cout << "\n  out_masks:";
            for (int i = 0; i < n; ++i) cout << " " << best_D.out[i];
            cout << endl;
            break;
        }
    }
    return 0;
}
