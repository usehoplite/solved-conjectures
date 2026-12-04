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
    double eval_vsok_lp(vector<int>* non_sok = nullptr, vector<double>* out_w = nullptr) const {
        vector<int> sok;
        if (non_sok) non_sok->clear();
        for (int u = 0; u < n; ++u) {
            if (is_sok(u)) sok.push_back(u);
            else if (non_sok) non_sok->push_back(u);
        }
        if (sok.empty()) return 0.0;
        vector<vector<double>> A(n, vector<double>(sok.size(), 0.0));
        for (int j = 0; j < (int)sok.size(); ++j) {
            int u = sok[j];
            for (int y = 0; y < n; ++y) {
                if (y == u || ((out[u] >> y) & 1)) A[y][j] = 1.0;
                else if ((nonadj[u] >> y) & 1) A[y][j] = 0.5;
            }
        }
        return solve_game_lp(A, out_w);
    }
};

// Seed with 2 vertices (0 and 7 if n>=10) having M(u)=C3, or 1 vertex with non-edges on B(0)!
Alpha2 make_adv_seed(int n, int kind, mt19937& rng) {
    Alpha2 D(n);
    uniform_real_distribution<double> U(0, 1);
    for (int i = 0; i < n; ++i)
        for (int j = i+1; j < n; ++j)
            if (U(rng) < 0.5) D.set_arc(i, j); else D.set_arc(j, i);
    // Vertex 0: M(0)={1,2,3} C3, B(0)={4,5} (only 2 blockers! Easier to hide!)
    D.set_nonadj(0, 1); D.set_nonadj(0, 2); D.set_nonadj(0, 3);
    D.set_arc(1, 2); D.set_arc(2, 3); D.set_arc(3, 1);
    D.set_arc(4, 0); D.set_arc(5, 0);
    // 1->4, 4->2,3; 2->5, 5->1,3 (so M_QK(0) = {1}? Wait: 1->2->5 so 1 2-reaches 5! And 1->4!
    // Wait: if 1 2-reaches both 4 and 5, then M_QK(0)={1} (size 1 => 0 not in S_ok!!))
    D.set_arc(1, 4); D.set_arc(4, 2); D.set_arc(4, 3);
    D.set_arc(2, 5); D.set_arc(5, 1); D.set_arc(5, 3);
    // Remaining vertices {6..n-1}: 0 -> x, and for x in {6..n-1}, x !-> {4,5}
    for (int x = 6; x < n; ++x) {
        D.set_arc(0, x);
        // Make 4 and 5 non-adjacent to up to 3 vertices of {6..n-1}!
        D.set_arc(4, x); D.set_arc(5, x);
        for (int a = 1; a <= 3; ++a) D.set_arc(x, a);
    }
    if (kind == 1 && n >= 9) {
        // Give 4 and 5 non-edges into {6,7,8} (valid triangle-free since 0,4,5 all adj to each other!)
        for (int x = 6; x < min(n, 9); ++x) {
            D.set_nonadj(4, x);
            D.set_nonadj(5, x);
        }
    }
    D.rebuild_nonadj();
    return D;
}

int main() {
    mt19937 rng(20261204);
    uniform_real_distribution<double> U(0, 1);
    for (int n : {9, 10, 11, 12, 13, 14}) {
        double best_lp = 1e9;
        Alpha2 best_D;
        int valid = 0;
        bool broken = false;
        int restarts = 120, steps = 1200;
        for (int r = 0; r < restarts && !broken; ++r) {
            Alpha2 cur = make_adv_seed(n, r % 2, rng);
            auto eval_sc = [&](const Alpha2& G) {
                vector<int> ns;
                double lp = G.eval_vsok_lp(&ns);
                int bc = 0;
                for (int u = 0; u < G.n; ++u) if (G.is_bcov(u)) bc++;
                if (bc == 0 && !ns.empty()) {
                    valid++;
                    if (lp < best_lp) { best_lp = lp; best_D = G; }
                    if (lp < 0.5 - 1e-6) broken = true;
                }
                return lp + 0.35 * (ns.empty() ? 1.0 : 0.0) + 0.12 * bc;
            };
            double cur_sc = eval_sc(cur);
            for (int st = 0; st < steps && !broken; ++st) {
                double T = 0.03 * pow(0.005, (double)st / steps);
                Alpha2 nxt = cur;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                bool is_na = (nxt.nonadj[u] >> v) & 1;
                int mv = rng() % 10;
                if (mv < 6 && !is_na) {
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
                double nxt_sc = eval_sc(nxt);
                if (nxt_sc < cur_sc || U(rng) < exp((cur_sc - nxt_sc) / T)) {
                    cur = nxt; cur_sc = nxt_sc;
                }
            }
        }
        vector<int> ns; vector<double> w;
        if (best_D.n) best_D.eval_vsok_lp(&ns, &w);
        cout << "n=" << n << " valid=" << valid << " min_LP=" << fixed << setprecision(6) << best_lp
             << " |nonSok|=" << ns.size() << endl;
        if (broken) {
            cout << "  !!! BROKEN AT n=" << n << " LP=" << best_lp << "\n  nonSok:";
            for (int x : ns) cout << " " << x;
            cout << "\n  non-edges:";
            for (int i = 0; i < n; ++i) for (int j = i+1; j < n; ++j)
                if ((best_D.nonadj[i] >> j) & 1) cout << " (" << i << "," << j << ")";
            cout << "\n  out_masks:";
            for (int i = 0; i < n; ++i) cout << " " << best_D.out[i];
            cout << "\n  w:";
            for (int i = 0; i < n; ++i) cout << " " << setprecision(4) << w[i];
            cout << endl;
            break;
        }
    }
    return 0;
}
