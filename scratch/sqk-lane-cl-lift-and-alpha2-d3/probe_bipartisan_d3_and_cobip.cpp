#include <bits/stdc++.h>
using namespace std;

double solve_game_lp(const vector<vector<double>>& A, vector<double>* out_w = nullptr) {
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
    for (int iter = 0; iter < 800; ++iter) {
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
    if (out_w) {
        out_w->assign(n, 0.0);
        for (int r = 0; r < R; ++r) if (basis[r] < n) (*out_w)[basis[r]] = T[r][C] / opt;
    }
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
    // Check if there exists a bipartisan distribution p* supported on S_ok:
    // i.e. max_{p in Delta(S_ok)} min_{y in V} sum_{u in S_ok} p(u) * (1_{u->y} + 0.5*1_{u=y or u~y}) >= 1/2
    // Wait: exact bipartisan condition is sum_{u in S_ok} p(u) * (1_{u->y} - 1_{y->u}) >= 0 for all y in V!
    // Equivalently, with B[y][u] = 1 if u->y, 0.5 if u=y or u~y, 0 if y->u:
    // max_{p in Delta(S_ok)} min_y sum_u p(u) B[y][u] >= 0.5!
    double eval_bipartisan_on_sok(int* out_ns = nullptr) const {
        vector<int> sok;
        for (int u = 0; u < n; ++u) if (is_sok(u)) sok.push_back(u);
        if (out_ns) *out_ns = n - (int)sok.size();
        if (sok.empty()) return 0.0;
        vector<vector<double>> B(n, vector<double>(sok.size(), 0.0));
        for (int j = 0; j < (int)sok.size(); ++j) {
            int u = sok[j];
            for (int y = 0; y < n; ++y) {
                bool uy = (out[u] >> y) & 1;
                bool yu = (out[y] >> u) & 1;
                if (uy && !yu) B[y][j] = 1.0;
                else if (yu && !uy) B[y][j] = 0.0;
                else B[y][j] = 0.5;
            }
        }
        return solve_game_lp(B);
    }
};

// Test: in a Delta(D_bar)<=3 B-cov-irred alpha<=2 digraph, can the bipartisan game on S_ok drop < 0.5?
// (Note: B[y][u] <= r_u(y) because B[u][u] = 0.5 whereas r_u(u) = 1.0!)
int main() {
    mt19937 rng(7777);
    uniform_real_distribution<double> U(0, 1);
    cout << "=== Testing Bipartisan Support Closure (supp(p*) <= S_ok) on B-cov-irred Delta(D_bar)<=3 ===" << endl;
    for (int n : {7, 8, 9, 10, 11, 12}) {
        double min_bip = 1e9;
        int valid = 0, fails = 0;
        Alpha2 best_D;
        for (int r = 0; r < 60; ++r) {
            Alpha2 cur(n);
            for (int i = 0; i < n; ++i) for (int j = i+1; j < n; ++j)
                if (U(rng) < 0.5) cur.set_arc(i, j); else cur.set_arc(j, i);
            cur.set_nonadj(0, 1); cur.set_nonadj(0, 2); cur.set_nonadj(0, 3);
            cur.set_arc(1, 2); cur.set_arc(2, 3); cur.set_arc(3, 1);
            cur.set_arc(4, 0); cur.set_arc(5, 0);
            cur.set_arc(1, 4); cur.set_arc(4, 2); cur.set_arc(4, 3);
            cur.set_arc(2, 5); cur.set_arc(5, 1); cur.set_arc(5, 3);
            for (int x = 6; x < n; ++x) {
                cur.set_arc(0, x); cur.set_arc(4, x); cur.set_arc(5, x);
                for (int a = 1; a <= 3; ++a) cur.set_arc(x, a);
            }
            cur.rebuild_nonadj();
            auto sc = [&](const Alpha2& G) {
                int ns = 0;
                double bv = G.eval_bipartisan_on_sok(&ns);
                int bc = 0;
                for (int u = 0; u < G.n; ++u) if (G.is_bcov(u)) bc++;
                if (bc == 0 && ns >= 1) {
                    valid++;
                    if (bv < min_bip) { min_bip = bv; best_D = G; }
                    if (bv < 0.5 - 1e-6) fails++;
                }
                return bv + 0.3 * (ns == 0 ? 1.0 : 0.0) + 0.12 * bc;
            };
            double cur_sc = sc(cur);
            for (int st = 0; st < 500; ++st) {
                double T = 0.03 * pow(0.01, (double)st / 500);
                Alpha2 nxt = cur;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                bool is_na = (nxt.nonadj[u] >> v) & 1;
                int mv = rng() % 10;
                if (mv < 6 && !is_na) {
                    if ((nxt.out[u] >> v) & 1) nxt.set_arc(v, u); else nxt.set_arc(u, v);
                } else if (is_na) {
                    if (rng() % 2) nxt.set_arc(u, v); else nxt.set_arc(v, u);
                    nxt.rebuild_nonadj();
                } else {
                    if (__builtin_popcount(nxt.nonadj[u]) < 3 && __builtin_popcount(nxt.nonadj[v]) < 3 &&
                        (nxt.nonadj[u] & nxt.nonadj[v]) == 0) {
                        nxt.set_nonadj(u, v); nxt.rebuild_nonadj();
                    } else continue;
                }
                double nxt_sc = sc(nxt);
                if (nxt_sc < cur_sc || U(rng) < exp((cur_sc - nxt_sc) / T)) {
                    cur = nxt; cur_sc = nxt_sc;
                }
            }
        }
        cout << "n=" << n << " valid=" << valid << " fails(<0.5)=" << fails
             << " min_bip_S_ok=" << fixed << setprecision(6) << min_bip << endl;
    }
    return 0;
}
