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
    double eval_vsok(int* out_ns = nullptr, vector<double>* out_w = nullptr) const {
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
        return solve_game_lp(A, out_w);
    }
};

// Build P_7 (0..6) u B (7..13) with M(i) = {7+(i-1)%7, 7+(i-2)%7, 7+(i-4)%7}
// and optimize arcs inside B and between P_7 and B (keeping non-edges fixed!)
// Also test P_7 (0..6) u B (7..20) (n=21, 14 vertices in B: 2 copies? No, deg_Dbar(i)<=3!)
// Wait: what if we take P_7 (0..6) u A (7..13) u B (14..20) (n=21)?
// Each i in P_7 has M(i)={a_{i-1}, a_{i-2}, a_{i-4}} (deg 3),
// Each a_j in A has M(a_j)={j+1, j+2, j+4} (deg 3),
// Each b_i in B is adjacent to ALL of P_7 u A! No, then b_i beats N+[i] (4/7 > 1/2)!
// Wait: what if B is ALSO non-adjacent to P_7? No, deg_Dbar(i) is already 3!
// SO the ONLY way b_i in B(i) has f_w(b_i) < 1/2 when w is on P_7 is if b_i IS IN A (i.e. b_i = a_i)!!
// Let's test ALL circulant orientations of B = {7..13} and cross-arcs in P_7 u B (n=14)!
int main() {
    // In P_7 (0..6): i -> i+1, i+2, i+4 (mod 7).
    // Non-edges: i ~ 7 + (i+1)%7, 7 + (i+2)%7, 7 + (i+4)%7? (or i-1, i-2, i-4)
    // Wait: let's test ALL circulant 2-block orientations on Z_7 x {0, 1} (n=14)!
    // Block 0 (P_7): 0->1,2,4.
    // Non-edges between 0 and 1: i ~ (i + s) for s in S (|S| = 3, 35 choices!).
    // Cross arcs (for d not in S, 4 choices of direction: 2^4 = 16).
    // Block 1 (Z_7): circulant tournament (2^3 = 8 choices of signs for diffs 1,2,3!).
    // Total circulants: 35 * 16 * 8 = 4,480! Exhaustive in 0.2 seconds!!
    vector<vector<int>> subsets3;
    for (int a = 0; a < 7; ++a)
        for (int b = a+1; b < 7; ++b)
            for (int c = b+1; c < 7; ++c)
                subsets3.push_back({a, b, c});

    double best_lp = 1e9;
    int valid_irred_ns = 0, broken = 0;
    Alpha2 best_D;
    for (auto& S : subsets3) {
        int inS[7] = {}; for (int x : S) inS[x] = 1;
        vector<int> rem; for (int d = 0; d < 7; ++d) if (!inS[d]) rem.push_back(d);
        for (int cm = 0; cm < 16; ++cm) {
            for (int bm = 0; bm < 8; ++bm) {
                Alpha2 D(14);
                // Block 0: P_7
                for (int i = 0; i < 7; ++i) {
                    D.set_arc(i, (i+1)%7);
                    D.set_arc(i, (i+2)%7);
                    D.set_arc(i, (i+4)%7);
                }
                // Block 1: circulant tournament
                for (int i = 0; i < 7; ++i) {
                    for (int k = 1; k <= 3; ++k) {
                        if ((bm >> (k-1)) & 1) D.set_arc(7+i, 7+(i+k)%7);
                        else D.set_arc(7+(i+k)%7, 7+i);
                    }
                }
                // Cross
                for (int i = 0; i < 7; ++i) {
                    for (int idx = 0; idx < 4; ++idx) {
                        int d = rem[idx];
                        if ((cm >> idx) & 1) D.set_arc(i, 7+(i+d)%7);
                        else D.set_arc(7+(i+d)%7, i);
                    }
                }
                D.rebuild_nonadj();
                // By Z_7 symmetry, just check vertex 0 and vertex 7!
                if (D.is_bcov(0) || D.is_bcov(7)) continue;
                bool s0 = D.is_sok(0), s7 = D.is_sok(7);
                if (s0 && s7) continue;
                valid_irred_ns++;
                int ns = 0;
                double lp = D.eval_vsok(&ns);
                if (lp < best_lp) { best_lp = lp; best_D = D; }
                if (lp < 0.5 - 1e-6) {
                    broken++;
                    if (broken == 1) {
                        cout << "!!! BROKEN Z_7 x {0,1} n=14 Delta(D_bar)=3! LP=" << fixed << setprecision(6) << lp
                             << " nonSok=" << ns << " s0=" << s0 << " s7=" << s7 << endl;
                        cout << "  S={" << S[0] << "," << S[1] << "," << S[2] << "} cm=" << cm << " bm=" << bm << endl;
                    }
                }
            }
        }
    }
    cout << "Z_7 x {0,1} exhaustive (4480): valid_irred_ns=" << valid_irred_ns
         << " broken(<0.5)=" << broken << " min_LP=" << fixed << setprecision(6) << best_lp << endl;

    // Also test Z_5 x {0,1} (n=10) and Z_9 x {0,1} (n=18) circulants!
    for (int m : {5, 9}) {
        vector<vector<int>> sub3;
        for (int a = 0; a < m; ++a)
            for (int b = a+1; b < m; ++b)
                for (int c = b+1; c < m; ++c)
                    sub3.push_back({a, b, c});
        double blp = 1e9; int vins = 0, brk = 0;
        mt19937 rng(m * 100);
        for (int trial = 0; trial < 3000; ++trial) {
            auto& S = sub3[rng() % sub3.size()];
            int inS[16] = {}; for (int x : S) inS[x] = 1;
            vector<int> rem; for (int d = 0; d < m; ++d) if (!inS[d]) rem.push_back(d);
            Alpha2 D(2 * m);
            int half = (m - 1) / 2;
            uint32_t am = rng(), bm = rng(), cm = rng();
            for (int i = 0; i < m; ++i) {
                for (int k = 1; k <= half; ++k) {
                    if ((am >> (k-1)) & 1) D.set_arc(i, (i+k)%m); else D.set_arc((i+k)%m, i);
                    if ((bm >> (k-1)) & 1) D.set_arc(m+i, m+(i+k)%m); else D.set_arc(m+(i+k)%m, m+i);
                }
                for (int idx = 0; idx < (int)rem.size(); ++idx) {
                    int d = rem[idx];
                    if ((cm >> idx) & 1) D.set_arc(i, m+(i+d)%m);
                    else D.set_arc(m+(i+d)%m, i);
                }
            }
            D.rebuild_nonadj();
            if (D.is_bcov(0) || D.is_bcov(m)) continue;
            bool s0 = D.is_sok(0), sm = D.is_sok(m);
            if (s0 && sm) continue;
            vins++;
            int ns = 0;
            double lp = D.eval_vsok(&ns);
            if (lp < blp) blp = lp;
            if (lp < 0.5 - 1e-6) {
                brk++;
                if (brk == 1) cout << "!!! BROKEN Z_" << m << " x {0,1} LP=" << lp << " ns=" << ns << endl;
            }
        }
        cout << "Z_" << m << " x {0,1} (3000 rand): valid_irred_ns=" << vins
             << " broken=" << brk << " min_LP=" << fixed << setprecision(6) << blp << endl;
    }
    return 0;
}
