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
    for (int iter = 0; iter < 1200; ++iter) {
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
    uint32_t out[24], in[24], nonadj[24];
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
    uint32_t blockers(int u) const {
        uint32_t full = (1u << n) - 1;
        uint32_t n1 = (1u << u) | out[u], n2 = n1;
        for (int x = 0; x < n; ++x) if ((n1 >> x) & 1) n2 |= out[x];
        return full & ~n2;
    }
    bool is_bcov(int u) const {
        uint32_t B = blockers(u), M = nonadj[u];
        for (int b = 0; b < n; ++b) if ((B >> b) & 1) {
            if ((((1u << b) | in[b]) & M) == 0) return true;
        }
        return false;
    }
    bool is_sok(int u) const {
        uint32_t B = blockers(u);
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
    double eval_vsok(uint32_t* out_Tmask = nullptr, vector<double>* out_w = nullptr) const {
        vector<int> sok;
        uint32_t Tmask = 0;
        for (int u = 0; u < n; ++u) {
            if (is_sok(u)) sok.push_back(u);
            else Tmask |= (1u << u);
        }
        if (out_Tmask) *out_Tmask = Tmask;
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

// Seed: 3-regular bipartite D_bar on n=2k vertices (or k1+k2), where SA pushes |T|>=2 AND minimizes LP!
int main() {
    mt19937 rng(202699);
    uniform_real_distribution<double> U(0, 1);
    for (int n : {10, 12, 14, 16}) {
        double best_lp_t2 = 1e9;
        int cnt_t2 = 0, cnt_b_in_T = 0, max_T = 0;
        Alpha2 best_D;
        int restarts = 80, steps = 800;
        for (int r = 0; r < restarts; ++r) {
            Alpha2 cur(n);
            for (int i = 0; i < n; ++i) for (int j = i+1; j < n; ++j)
                if (U(rng) < 0.5) cur.set_arc(i, j); else cur.set_arc(j, i);
            int half = n / 2;
            // Random 3-regular bipartite non-edges
            for (int i = 0; i < half; ++i) {
                cur.set_nonadj(i, half + i);
                cur.set_nonadj(i, half + (i + 1) % half);
                cur.set_nonadj(i, half + (i + 2) % half);
            }
            cur.rebuild_nonadj();
            auto sc = [&](const Alpha2& G) {
                uint32_t Tm = 0;
                double lp = G.eval_vsok(&Tm);
                int tsz = __builtin_popcount(Tm);
                int bc = 0;
                for (int u = 0; u < G.n; ++u) if (G.is_bcov(u)) bc++;
                if (bc == 0 && tsz >= 2) {
                    cnt_t2++;
                    max_T = max(max_T, tsz);
                    for (int u = 0; u < G.n; ++u) if ((Tm >> u) & 1) {
                        if (G.blockers(u) & Tm) { cnt_b_in_T++; break; }
                    }
                    if (lp < best_lp_t2) { best_lp_t2 = lp; best_D = G; }
                }
                return lp + 0.15 * bc + 0.25 * max(0, 2 - tsz) - 0.015 * min(tsz, 6);
            };
            double cur_sc = sc(cur);
            for (int st = 0; st < steps; ++st) {
                double T = 0.03 * pow(0.005, (double)st / steps);
                Alpha2 nxt = cur;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                bool is_na = (nxt.nonadj[u] >> v) & 1;
                int mv = rng() % 10;
                if (mv < 7 && !is_na) {
                    if ((nxt.out[u] >> v) & 1) nxt.set_arc(v, u); else nxt.set_arc(u, v);
                } else if (is_na && (r % 2 == 1)) {
                    if (rng() % 2) nxt.set_arc(u, v); else nxt.set_arc(v, u);
                    nxt.rebuild_nonadj();
                } else if (!is_na && (r % 2 == 1)) {
                    if (__builtin_popcount(nxt.nonadj[u]) < 3 && __builtin_popcount(nxt.nonadj[v]) < 3 &&
                        (nxt.nonadj[u] & nxt.nonadj[v]) == 0) {
                        nxt.set_nonadj(u, v); nxt.rebuild_nonadj();
                    } else continue;
                } else continue;
                double nxt_sc = sc(nxt);
                if (nxt_sc < cur_sc || U(rng) < exp((cur_sc - nxt_sc) / T)) { cur = nxt; cur_sc = nxt_sc; }
            }
        }
        uint32_t Tm = 0; vector<double> w;
        if (best_D.n) best_D.eval_vsok(&Tm, &w);
        cout << "n=" << n << " valid(|T|>=2)=" << cnt_t2 << " max_|T|=" << max_T
             << " B(u)capT!=0: " << cnt_b_in_T
             << " min_LP(|T|>=2)=" << fixed << setprecision(6) << best_lp_t2
             << " (|T|_at_min=" << __builtin_popcount(Tm) << ")" << endl;
        if (best_lp_t2 < 0.5 - 1e-6) {
            cout << "  !!! BROKEN AT n=" << n << " LP=" << best_lp_t2 << " |T|=" << __builtin_popcount(Tm) << endl;
            for (int i = 0; i < n; ++i) {
                cout << "  v=" << i << " T=" << ((Tm>>i)&1) << " w=" << setprecision(4) << w[i]
                     << " out=" << best_D.out[i] << " na=" << best_D.nonadj[i] << endl;
            }
            break;
        }
    }
    return 0;
}
