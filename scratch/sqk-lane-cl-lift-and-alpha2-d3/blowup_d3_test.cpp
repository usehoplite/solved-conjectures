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
        uint64_t full = (n == 64 ? ~0ULL : ((1ULL << n) - 1));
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
    double eval_bip_sok(vector<double>* out_w = nullptr, int* out_ns = nullptr) const {
        vector<int> sok;
        for (int u = 0; u < n; ++u) if (is_sok(u)) sok.push_back(u);
        if (out_ns) *out_ns = n - (int)sok.size();
        if (sok.empty()) return 0.0;
        vector<vector<double>> B(n, vector<double>(sok.size(), 0.0));
        for (int j = 0; j < (int)sok.size(); ++j) {
            int u = sok[j];
            for (int y = 0; y < n; ++y) {
                bool uy = (out[u] >> y) & 1, yu = (out[y] >> u) & 1;
                B[y][j] = (uy && !yu) ? 1.0 : ((yu && !uy) ? 0.0 : 0.5);
            }
        }
        return solve_game_lp(B, out_w);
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

// Blow up each vertex i by mult[i] copies (each copy block is a regular tournament if odd)
Alpha2 blowup(const Alpha2& G, const vector<int>& mult) {
    int N = 0; for (int m : mult) N += m;
    Alpha2 H(N);
    vector<int> start(G.n);
    int cur = 0;
    for (int i = 0; i < G.n; ++i) { start[i] = cur; cur += mult[i]; }
    for (int i = 0; i < G.n; ++i) {
        int m = mult[i];
        // Regular tournament inside block i (when m is odd)
        for (int a = 0; a < m; ++a)
            for (int b = 1; b <= m / 2; ++b)
                H.set_arc(start[i] + a, start[i] + (a + b) % m);
        for (int j = i + 1; j < G.n; ++j) {
            if ((G.nonadj[i] >> j) & 1) continue;
            bool ij = (G.out[i] >> j) & 1;
            for (int a = 0; a < mult[i]; ++a)
                for (int b = 0; b < mult[j]; ++b) {
                    if (ij) H.set_arc(start[i] + a, start[j] + b);
                    else H.set_arc(start[j] + b, start[i] + a);
                }
        }
    }
    H.rebuild_nonadj();
    return H;
}

int main() {
    mt19937 rng(7777);
    uniform_real_distribution<double> U(0, 1);
    int n = 7;
    double min_bip = 1e9;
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
        cur.set_arc(0, 6); cur.set_arc(4, 6); cur.set_arc(5, 6);
        for (int a = 1; a <= 3; ++a) cur.set_arc(6, a);
        cur.rebuild_nonadj();
        auto sc = [&](const Alpha2& G) {
            int ns = 0; double bv = G.eval_bip_sok(nullptr, &ns);
            int bc = 0; for (int u = 0; u < G.n; ++u) if (G.is_bcov(u)) bc++;
            if (bc == 0 && ns >= 1 && bv < min_bip) { min_bip = bv; best_D = G; }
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
                if (__builtin_popcountll(nxt.nonadj[u]) < 3 && __builtin_popcountll(nxt.nonadj[v]) < 3 &&
                    (nxt.nonadj[u] & nxt.nonadj[v]) == 0) {
                    nxt.set_nonadj(u, v); nxt.rebuild_nonadj();
                } else continue;
            }
            double nxt_sc = sc(nxt);
            if (nxt_sc < cur_sc || U(rng) < exp((cur_sc - nxt_sc) / T)) { cur = nxt; cur_sc = nxt_sc; }
        }
    }
    vector<double> w;
    double bv = best_D.eval_bip_sok(&w);
    cout << "Found n=7 min_bip_S_ok = " << fixed << setprecision(6) << bv << " (V x S_ok = " << best_D.eval_vsok() << ")" << endl;
    for (int i = 0; i < n; ++i) {
        cout << "  v=" << i << " sok=" << best_D.is_sok(i) << " deg_Dbar=" << __builtin_popcountll(best_D.nonadj[i])
             << " w*=" << setprecision(4) << w[i] << " nonadj={";
        for (int j = 0; j < n; ++j) if ((best_D.nonadj[i] >> j) & 1) cout << j << " ";
        cout << "} out={";
        for (int j = 0; j < n; ++j) if ((best_D.out[i] >> j) & 1) cout << j << " ";
        cout << "}" << endl;
    }
    // Try blowing up all vertices with deg_Dbar == 0 by 3, 5, 7!
    for (int k : {3, 5, 7, 9}) {
        vector<int> mult(n, 1);
        for (int i = 0; i < n; ++i) if (best_D.nonadj[i] == 0 && w[i] > 1e-6) mult[i] = k;
        Alpha2 H = blowup(best_D, mult);
        int maxd = 0, bc = 0, ns = 0;
        for (int i = 0; i < H.n; ++i) {
            maxd = max(maxd, (int)__builtin_popcountll(H.nonadj[i]));
            if (H.is_bcov(i)) bc++;
            if (!H.is_sok(i)) ns++;
        }
        double vsok = H.eval_vsok();
        cout << "Blowup k=" << k << " => N=" << H.n << " Delta(D_bar)=" << maxd
             << " bcov=" << bc << " nonSok=" << ns << " V x S_ok LP = " << setprecision(6) << vsok << endl;
    }
    return 0;
}
