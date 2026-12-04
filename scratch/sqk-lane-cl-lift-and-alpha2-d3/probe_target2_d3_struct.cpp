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
    // Check if bipartisan support supp(p*) <= S_ok(D)
    // p* solves max_{p in Delta(V)} min_y sum_u p(u) r_u(y) (which is >= 1/2!)
    // Actually check min_{p* optimal} sum_{u not in S_ok} p*(u), or check V x S_ok LP!
    double eval_vsok_lp(vector<int>* non_sok = nullptr) const {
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
        return solve_game_lp(A);
    }
};

// Try constructing a 2-gadget or 3-gadget Delta(D_bar)<=3 co-bipartite digraph with |nonSok| >= 2
// Idea: K1 has u1, u2 (and blockers of u1, u2), K2 has M(u1)=C3, M(u2)=C3, etc.
// Test 10,000 random orientations of D_bar = K_{3,3} u K_{3,3} or K_{1,3} u K_{3,3} u ...
int main() {
    mt19937 rng(4242);
    uniform_real_distribution<double> U(0, 1);

    // Test 1: n=10, D_bar = K_{1,3} (0 vs {1,2,3}) + K_{3,3} ({4,5,6} vs {7,8,9})
    // Wait: what if D_bar = K_{3,3} ({0,1,2} vs {3,4,5}) + K_{3,3} ({6,7,8} vs {9,10,11}) (n=12)?
    // Even better: D_bar = 3-regular bipartite graph on 2k vertices (k=4,5,6,7 => n=8,10,12,14)!
    cout << "=== Testing 3-regular bipartite D_bar (co-bipartite Delta(D_bar)=3) ===" << endl;
    for (int k : {4, 5, 6, 7}) {
        int n = 2 * k;
        double min_lp = 1e9;
        int irred = 0, irred_ns = 0, max_ns = 0;
        Alpha2 best_D;
        for (int r = 0; r < 60; ++r) {
            Alpha2 cur(n);
            // Make random 3-regular bipartite D_bar between {0..k-1} and {k..2k-1}
            for (int i = 0; i < n; ++i) for (int j = i+1; j < n; ++j)
                if (U(rng) < 0.5) cur.set_arc(i, j); else cur.set_arc(j, i);
            // 3 cyclic matchings
            for (int i = 0; i < k; ++i) {
                cur.set_nonadj(i, k + i);
                cur.set_nonadj(i, k + (i + 1) % k);
                cur.set_nonadj(i, k + (i + 2) % k);
            }
            cur.rebuild_nonadj();
            auto sc = [&](const Alpha2& G) {
                vector<int> ns;
                double lp = G.eval_vsok_lp(&ns);
                int bc = 0;
                for (int u = 0; u < G.n; ++u) if (G.is_bcov(u)) bc++;
                if (bc == 0) {
                    irred++;
                    if (!ns.empty()) { irred_ns++; max_ns = max(max_ns, (int)ns.size()); }
                    if (lp < min_lp) { min_lp = lp; best_D = G; }
                }
                return lp + 0.15 * bc - 0.02 * (int)ns.size();
            };
            double cur_sc = sc(cur);
            for (int st = 0; st < 500; ++st) {
                double T = 0.03 * pow(0.01, (double)st / 500);
                Alpha2 nxt = cur;
                int u = rng() % n, v = rng() % n;
                if (u == v || ((nxt.nonadj[u] >> v) & 1)) continue;
                if ((nxt.out[u] >> v) & 1) nxt.set_arc(v, u); else nxt.set_arc(u, v);
                double nxt_sc = sc(nxt);
                if (nxt_sc < cur_sc || U(rng) < exp((cur_sc - nxt_sc) / T)) {
                    cur = nxt; cur_sc = nxt_sc;
                }
            }
        }
        vector<int> ns;
        if (best_D.n) best_D.eval_vsok_lp(&ns);
        cout << "3-reg bip n=" << n << " irred=" << irred << " irred_ns=" << irred_ns
             << " max_ns=" << max_ns << " min_LP=" << fixed << setprecision(6) << min_lp
             << " (ns_at_min=" << ns.size() << ")" << endl;
        if (min_lp < 0.5 - 1e-6) {
            cout << "  !!! BROKEN 3-REG BIP AT n=" << n << " LP=" << min_lp << endl;
            cout << "  out_masks:";
            for (int i = 0; i < n; ++i) cout << " " << best_D.out[i];
            cout << endl;
            break;
        }
    }
    return 0;
}
