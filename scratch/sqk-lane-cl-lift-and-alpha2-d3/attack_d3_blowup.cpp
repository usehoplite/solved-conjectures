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
    for (int iter = 0; iter < 1500; ++iter) {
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
    uint64_t out[64], in[64], nonadj[64];
    Alpha2(int n=0): n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); memset(nonadj, 0, sizeof(nonadj)); }
    void rebuild_nonadj() {
        uint64_t full = (1ULL << n) - 1;
        for (int i = 0; i < n; ++i) nonadj[i] = full & ~(out[i] | in[i] | (1ULL << i));
    }
    void set_arc(int u, int v) {
        out[u] |= (1ULL<<v); in[v] |= (1ULL<<u);
        out[v] &= ~(1ULL<<u); in[u] &= ~(1ULL<<v);
    }
    void set_nonadj(int u, int v) {
        out[u] &= ~(1ULL<<v); in[v] &= ~(1ULL<<u);
        out[v] &= ~(1ULL<<u); in[u] &= ~(1ULL<<v);
    }
    bool is_alpha2() const {
        for (int i = 0; i < n; ++i)
            for (int j = i+1; j < n; ++j)
                if (((nonadj[i]>>j)&1) && (nonadj[i] & nonadj[j])) return false;
        return true;
    }
    int max_dbar() const {
        int d = 0;
        for (int i = 0; i < n; ++i) d = max(d, (int)__builtin_popcountll(nonadj[i]));
        return d;
    }
    bool is_bcov(int u) const {
        uint64_t full = (1ULL << n) - 1;
        uint64_t n1 = (1ULL << u) | out[u], n2 = n1;
        for (int x = 0; x < n; ++x) if ((n1 >> x) & 1) n2 |= out[x];
        uint64_t B = full & ~n2, M = nonadj[u];
        for (int b = 0; b < n; ++b) if ((B >> b) & 1) {
            if ((((1ULL << b) | in[b]) & M) == 0) return true;
        }
        return false;
    }
    bool is_sok(int u) const {
        uint64_t full = (1ULL << n) - 1;
        uint64_t n1 = (1ULL << u) | out[u], n2 = n1;
        for (int x = 0; x < n; ++x) if ((n1 >> x) & 1) n2 |= out[x];
        uint64_t B = full & ~n2;
        if (B == 0) return true;
        uint64_t M = nonadj[u];
        vector<int> mv, mqk;
        for (int x = 0; x < n; ++x) if ((M >> x) & 1) {
            mv.push_back(x);
            uint64_t x1 = (1ULL<<x)|out[x], x2 = x1;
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
    double eval_vsok(vector<double>* out_w = nullptr) const {
        vector<int> sok;
        for (int u = 0; u < n; ++u) if (is_sok(u)) sok.push_back(u);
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

// Build a structured Delta(D_bar)<=3 candidate directly from the D_7 17/36 blueprint!
// In D_7:
// 6 is non-Sok, M(6)={1,2,3} (C3: 1->3->2->1), B(6)={0,4}, N+(6)={5}.
// What if N+(6) = X is a regular tournament T_k (k=3 or 5), and we have R (vertices beating 6 & 2-reached by 6)?
// Wait: if k=3, X={x1,x2,x3} C3, and 0, 4 are non-adj to ALL of X => deg_Dbar(0)=3, deg_Dbar(4)=3!
// Wait: we ALREADY proved algebraically that if R=empty and M(0)=M(4)=X, then?
// No, in D_7, R=empty, and w* put weight on {1, 2, 5, 6} (M(6)={1,2}, N+(6)={5}, and 6 itself)!!
// Let's blow up 5 into T_3={5,7,8} in D_7, and remove (0,3) so deg_Dbar(0) stays <=3?
// Wait: in D_7: nonadj(0)={1,3,5}, nonadj(4)={2,5}.
// If we blow up 5 into {5,7,8} (C3), and make 0 nonadj to {5,7,8} (so 0->1 or 1->0, 0->3 or 3->0)
// and 4 nonadj to {5,7,8} (so 4->2 or 2->4):
// Wait: in D_7, 1->4? No, 1->4, 2->0, 3->2, 4->3!
// Let's try blowing up 5 into T_3={5,7,8} AND adding extra zero-nonadj vertices!
int main() {
    // Reconstruct exact D_7 from output above:
    // 0: out={4,6}, nonadj={1,3,5} => 2->0
    // 1: out={3,4,5}, nonadj={0,6} => 2->1
    // 2: out={0,1}, nonadj={4,6} => 3->2, 5->2
    // 3: out={2}, nonadj={0,6} => 1->3, 4->3, 5->3
    // 4: out={3,6}, nonadj={2,5} => 0->4, 1->4
    // 5: out={2,3}, nonadj={0,4} => 1->5, 6->5
    // 6: out={5}, nonadj={1,2,3} => 0->6, 4->6
    Alpha2 D7(7);
    vector<pair<int,int>> arcs = {
        {0,4},{0,6}, {1,3},{1,4},{1,5}, {2,0},{2,1},
        {3,2}, {4,3},{4,6}, {5,2},{5,3}, {6,5}
    };
    for (auto [u,v] : arcs) D7.set_arc(u, v);
    D7.rebuild_nonadj();
    cout << "D7 alpha2=" << D7.is_alpha2() << " max_dbar=" << D7.max_dbar()
         << " vsok=" << D7.eval_vsok() << endl;

    // Now test blowing up ONLY vertex 5 into T_k (k=3, 5, 7) -> breaks max_dbar=3 unless we keep deg_Dbar<=3!
    // What if we blow up vertex 5 into T_3={5,7,8} and orient (0,1), (0,3), (4,2) in all 8 ways?
    for (int mask = 0; mask < 8; ++mask) {
        Alpha2 G(9);
        // Copy D7 on 0..6, replace 5 with {5,7,8} C3
        int map_v[9] = {0,1,2,3,4,5,6,5,5};
        for (int i = 0; i < 9; ++i) for (int j = i+1; j < 9; ++j) {
            int a = map_v[i], b = map_v[j];
            if (a == b) continue;
            if ((D7.out[a] >> b) & 1) G.set_arc(i, j);
            else if ((D7.out[b] >> a) & 1) G.set_arc(j, i);
        }
        G.set_arc(5, 7); G.set_arc(7, 8); G.set_arc(8, 5);
        // Resolve (0,1), (0,3), (4,2) so max_dbar = 3
        if (mask & 1) G.set_arc(0, 1); else G.set_arc(1, 0);
        if (mask & 2) G.set_arc(0, 3); else G.set_arc(3, 0);
        if (mask & 4) G.set_arc(4, 2); else G.set_arc(2, 4);
        G.rebuild_nonadj();
        int bc = 0, ns = 0;
        for (int i = 0; i < 9; ++i) { if (G.is_bcov(i)) bc++; if (!G.is_sok(i)) ns++; }
        double lp = G.eval_vsok();
        cout << "  mask=" << mask << " alpha2=" << G.is_alpha2() << " dbar=" << G.max_dbar()
             << " bc=" << bc << " ns=" << ns << " vsok=" << fixed << setprecision(6) << lp << endl;
    }

    // ALSO: what if we blow up 5 into T_3={5,7,8} AND keep 0 nonadj to {1,5,7} and 4 nonadj to {2,5,8} (or similar)?
    // Even better: run SA specifically on n=11,13,15 starting from D7 + T_3/T_5 blowup of 5!
    mt19937 rng(555);
    uniform_real_distribution<double> U(0, 1);
    for (int n : {11, 13, 15}) {
        double best_lp = 1e9;
        Alpha2 best_G;
        for (int r = 0; r < 60; ++r) {
            Alpha2 cur(n);
            // Seed: 0..6 like D7, 7..n-1 copies of 5 (connected as random tournament, nonadj to nothing yet)
            for (int i = 0; i < 7; ++i) for (int j = i+1; j < 7; ++j) {
                if ((D7.out[i] >> j) & 1) cur.set_arc(i, j);
                else if ((D7.out[j] >> i) & 1) cur.set_arc(j, i);
            }
            for (int x = 7; x < n; ++x) {
                for (int i = 0; i < 7; ++i) {
                    if (i == 5) { if (U(rng) < 0.5) cur.set_arc(x, 5); else cur.set_arc(5, x); }
                    else if ((D7.out[5] >> i) & 1) cur.set_arc(x, i);
                    else if ((D7.out[i] >> 5) & 1) cur.set_arc(i, x);
                    else { cur.set_arc(i, x); } // 0->x, 4->x
                }
                for (int y = x+1; y < n; ++y)
                    if (U(rng) < 0.5) cur.set_arc(x, y); else cur.set_arc(y, x);
            }
            cur.rebuild_nonadj();
            auto sc = [&](const Alpha2& G) {
                int bc = 0, ns = 0;
                for (int i = 0; i < G.n; ++i) { if (G.is_bcov(i)) bc++; if (!G.is_sok(i)) ns++; }
                double lp = G.eval_vsok();
                if (bc == 0 && ns >= 1 && lp < best_lp) { best_lp = lp; best_G = G; }
                return lp + 0.3 * (ns == 0 ? 1.0 : 0.0) + 0.12 * bc;
            };
            double cur_sc = sc(cur);
            for (int st = 0; st < 800; ++st) {
                double T = 0.03 * pow(0.005, (double)st / 800);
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
                    if (__builtin_popcountll(nxt.nonadj[u]) < 3 && __builtin_popcountll(nxt.nonadj[v]) < 3 &&
                        (nxt.nonadj[u] & nxt.nonadj[v]) == 0) {
                        nxt.set_nonadj(u, v); nxt.rebuild_nonadj();
                    } else continue;
                }
                double nxt_sc = sc(nxt);
                if (nxt_sc < cur_sc || U(rng) < exp((cur_sc - nxt_sc) / T)) { cur = nxt; cur_sc = nxt_sc; }
            }
        }
        cout << "D7-seeded SA n=" << n << " min_irred_vsok=" << fixed << setprecision(6) << best_lp << endl;
        if (best_lp < 0.5 - 1e-6) {
            cout << "  !!! BROKEN AT n=" << n << " LP=" << best_lp << endl;
            for (int i = 0; i < n; ++i) {
                cout << "  v=" << i << " sok=" << best_G.is_sok(i) << " out=" << best_G.out[i]
                     << " nonadj=" << best_G.nonadj[i] << endl;
            }
            break;
        }
    }
    return 0;
}
