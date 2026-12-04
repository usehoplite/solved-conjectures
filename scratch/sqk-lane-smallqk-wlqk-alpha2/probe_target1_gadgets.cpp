#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <vector>

using namespace std;

// Targeted probe on B-covered-irreducible alpha<=2 digraphs:
// 1. Seed SA with explicit 2/5-gadget (u not in S_ok while non-B-covered)
// 2. Collect statistics on EVERY B-covered-irreducible alpha<=2 digraph where |V \ S_ok| >= 1:
//    - Does max_{u in S_ok} Phi_w(u) >= 1/2 ALWAYS hold?
//    - Even stronger: for u* = argmax_{v in V} Phi_w(v), if u* not in S_ok,
//      is there ALWAYS a blocker b in B(u*) with b in S_ok and Phi_w(b) >= 1/2?
//      OR is there ALWAYS a vertex in M_QK(u*) union B(u*) with Phi_w >= 1/2?
//      OR what is the exact structural relation between u not in S_ok and S_ok?

static double solve_game_val(int m, int k, const double* M, vector<double>* dual_w = nullptr) {
    if (k == 0) return 0.0;
    for (int i = 0; i < m; ++i) {
        double mx = 0.0;
        for (int j = 0; j < k; ++j) mx = max(mx, M[i * k + j]);
        if (mx <= 1e-12) return 0.0;
    }
    int rows = k + 1;
    int cols = m + k + 1;
    vector<double> T(rows * cols, 0.0);
    vector<int> basis(k);
    for (int j = 0; j < k; ++j) {
        for (int i = 0; i < m; ++i) T[j * cols + i] = M[i * k + j];
        T[j * cols + (m + j)] = 1.0;
        T[j * cols + (cols - 1)] = 1.0;
        basis[j] = m + j;
    }
    for (int i = 0; i < m; ++i) T[k * cols + i] = -1.0;

    for (int iter = 0; iter < 500; ++iter) {
        int enter = -1;
        double best = -1e-11;
        for (int c = 0; c < cols - 1; ++c) {
            if (T[k * cols + c] < best) { best = T[k * cols + c]; enter = c; }
        }
        if (enter == -1) break;
        int leave = -1;
        double min_ratio = 1e100;
        for (int r = 0; r < k; ++r) {
            double a = T[r * cols + enter];
            if (a > 1e-12) {
                double ratio = T[r * cols + (cols - 1)] / a;
                if (ratio < min_ratio - 1e-12 || (fabs(ratio - min_ratio) <= 1e-12 && basis[r] < basis[leave])) {
                    min_ratio = ratio; leave = r;
                }
            }
        }
        if (leave == -1) return 0.0;
        double inv_piv = 1.0 / T[leave * cols + enter];
        for (int c = 0; c < cols; ++c) T[leave * cols + c] *= inv_piv;
        for (int r = 0; r < rows; ++r) {
            if (r == leave) continue;
            double f = T[r * cols + enter];
            if (fabs(f) > 1e-15) {
                for (int c = 0; c < cols; ++c) T[r * cols + c] -= f * T[leave * cols + c];
            }
        }
        basis[leave] = enter;
    }
    double obj = T[k * cols + (cols - 1)];
    if (dual_w) {
        dual_w->assign(m, 0.0);
        for (int r = 0; r < k; ++r) {
            if (basis[r] < m) (*dual_w)[basis[r]] = T[r * cols + (cols - 1)] / obj;
        }
    }
    return (obj > 1e-12) ? (1.0 / obj) : 0.0;
}

struct Digraph {
    int n;
    uint32_t out[20], in[20], all_mask;
    void init(int n_) { n = n_; all_mask = (1u << n) - 1u; memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    void set_arc(int u, int v, bool on) {
        if (u == v) return;
        if (on) { out[u] |= (1u << v); in[v] |= (1u << u); }
        else { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    uint32_t M(int u) const { return all_mask & ~(out[u] | in[u] | (1u << u)); }
    uint32_t Npp(int u) const {
        uint32_t r = out[u] | (1u << u), t = out[u];
        while (t) { int x = __builtin_ctz(t); t &= t - 1; r |= out[x]; }
        return r;
    }
    uint32_t B(int u) const { return all_mask & ~Npp(u); }
    int count_b_cov() const {
        int c = 0;
        for (int u = 0; u < n; ++u) {
            uint32_t bu = B(u), mu = M(u);
            while (bu) { int b = __builtin_ctz(bu); bu &= bu - 1; if (((in[b] | (1u << b)) & mu) == 0) c++; }
        }
        return c;
    }
};

struct Eval {
    double lp_val;
    int not_sok;
    int b_cov;
    uint32_t sok_mask;
    int max_not_sok_size;
};

static Eval eval_D(const Digraph& D, vector<double>* dw = nullptr) {
    int n = D.n;
    uint32_t npp[20], bu[20], mu[20];
    for (int u = 0; u < n; ++u) { npp[u] = D.Npp(u); bu[u] = D.all_mask & ~npp[u]; mu[u] = D.M(u); }
    int b_cov = 0, not_sok = 0;
    uint32_t sok_mask = 0;
    for (int u = 0; u < n; ++u) {
        uint32_t bt = bu[u];
        while (bt) { int b = __builtin_ctz(bt); bt &= bt - 1; if (((D.in[b] | (1u << b)) & mu[u]) == 0) b_cov++; }
        if (bu[u] == 0) { sok_mask |= (1u << u); continue; }
        if (mu[u] == 0) { not_sok++; continue; }
        int mv[20], nm = 0, qv[20], nq = 0;
        uint32_t mt = mu[u];
        while (mt) {
            int x = __builtin_ctz(mt); mt &= mt - 1;
            mv[nm++] = x;
            if ((bu[u] & ~npp[x]) == 0) qv[nq++] = x;
        }
        if (nq == 0) { not_sok++; continue; }
        if (nq == nm) { sok_mask |= (1u << u); continue; }
        double mat[20 * 20];
        for (int i = 0; i < nm; ++i)
            for (int j = 0; j < nq; ++j)
                mat[i * nq + j] = (qv[j] == mv[i] || D.has_arc(qv[j], mv[i])) ? 1.0 : 0.0;
        if (solve_game_val(nm, nq, mat) >= 0.5 - 1e-9) sok_mask |= (1u << u);
        else not_sok++;
    }
    int sv[20], ns = 0;
    for (int u = 0; u < n; ++u) if ((sok_mask >> u) & 1u) sv[ns++] = u;
    if (ns == 0) return {0.0, not_sok, b_cov, sok_mask, not_sok};
    double mat[20 * 20];
    for (int v = 0; v < n; ++v)
        for (int j = 0; j < ns; ++j) {
            int u = sv[j];
            if (u == v || D.has_arc(u, v)) mat[v * ns + j] = 1.0;
            else if (!D.has_arc(v, u)) mat[v * ns + j] = 0.5;
            else mat[v * ns + j] = 0.0;
        }
    return {solve_game_val(n, ns, mat, dw), not_sok, b_cov, sok_mask, not_sok};
}

int main() {
    mt19937_64 rng(998244353ULL);
    int irred_ge2 = 0, irred_ge3 = 0, irred_total = 0;
    double min_lp = 1.0;
    int max_notsok_seen = 0;
    Digraph bestD; bestD.n = 0;
    vector<double> bestDW;

    // Seed with explicit 2/5-gadget embedded in co-bipartite digraphs on n=9..15
    // Side A: 0..a-1, Side B: a..n-1.
    // Embed gadget for u=0 (in A): M(0) subset of B = {a, a+1, a+2, a+3, a+4}
    // x = a, z = a+1, Y = {a+2, a+3, a+4} (3-cycle), x->z, z->Y, Y->x.
    // Blocker b = 1 (in A): b->0, x->b, b->z, b->Y.
    for (int n = 9; n <= 15; ++n) {
        int a = n - 5; // |B| = 5 or 6
        if (n >= 12) a = n / 2;
        for (int r = 0; r < 200; ++r) {
            Digraph D;
            D.init(n);
            // Random co-bipartite base
            for (int u = 0; u < n; ++u) {
                for (int v = u + 1; v < n; ++v) {
                    bool same = (u < a && v < a) || (u >= a && v >= a);
                    int st = same ? (rng() % 2) : (rng() % 3);
                    if (st == 0) D.set_arc(u, v, true);
                    else if (st == 1) D.set_arc(v, u, true);
                }
            }
            // Plant 2/5-gadget for u=0, blocker b=1, M(0) containing a..a+4
            int x = a, z = a+1, y1 = a+2, y2 = a+3, y3 = a+4;
            D.set_arc(0, 1, false); D.set_arc(1, 0, true); // b->0
            for (int v : {x, z, y1, y2, y3}) {
                D.set_arc(0, v, false); D.set_arc(v, 0, false); // in M(0)
            }
            // Tournament on {x, z, y1, y2, y3}: x->z, z->Y, Y->x, Y=3-cycle
            D.set_arc(x, z, true); D.set_arc(z, x, false);
            for (int y : {y1, y2, y3}) {
                D.set_arc(z, y, true); D.set_arc(y, z, false);
                D.set_arc(y, x, true); D.set_arc(x, y, false);
            }
            D.set_arc(y1, y2, true); D.set_arc(y2, y1, false);
            D.set_arc(y2, y3, true); D.set_arc(y3, y2, false);
            D.set_arc(y3, y1, true); D.set_arc(y1, y3, false);
            // Arcs with b=1: x->b, b->z, b->Y
            D.set_arc(x, 1, true); D.set_arc(1, x, false);
            for (int v : {z, y1, y2, y3}) { D.set_arc(1, v, true); D.set_arc(v, 1, false); }
            // Ensure 0 does not 2-dominate 1 via A
            for (int w = 2; w < a; ++w) {
                if (D.has_arc(0, w) && D.has_arc(w, 1)) {
                    D.set_arc(w, 1, false); D.set_arc(1, w, true);
                }
            }

            Eval cur = eval_D(D);
            auto energy = [](const Eval& e) {
                // Heavily reward not_sok >= 2 and b_cov == 0 and low lp_val
                return e.lp_val + 0.12 * e.b_cov - 0.04 * min(e.not_sok, 5);
            };
            double curE = energy(cur);

            for (int s = 0; s < 400; ++s) {
                double T = 0.05 * pow(0.01, (double)s / 400.0);
                int u = rng() % n, v = rng() % (n - 1);
                if (v >= u) v++;
                if (u > v) swap(u, v);
                bool o1 = D.has_arc(u, v), o2 = D.has_arc(v, u);
                int ost = (o1 ? 1 : 0) | (o2 ? 2 : 0);
                bool same = (u < a && v < a) || (u >= a && v >= a);
                int nst = same ? (ost == 1 ? 2 : 1) : (rng() % 3);
                if (nst == ost) continue;
                D.set_arc(u, v, (nst & 1) != 0);
                D.set_arc(v, u, (nst & 2) != 0);

                Eval nxt = eval_D(D);
                if (nxt.b_cov == 0) {
                    irred_total++;
                    if (nxt.not_sok >= 2) irred_ge2++;
                    if (nxt.not_sok >= 3) irred_ge3++;
                    if (nxt.not_sok > max_notsok_seen) max_notsok_seen = nxt.not_sok;
                    if (nxt.lp_val < min_lp) {
                        min_lp = nxt.lp_val;
                        bestD = D;
                        eval_D(D, &bestDW);
                        if (min_lp < 0.5 - 1e-9) {
                            printf("\n!!! B-COVERED-IRREDUCIBLE CE FOUND (n=%d, lp=%.9f, not_sok=%d) !!!\n",
                                   n, min_lp, nxt.not_sok);
                            printf("arcs = [");
                            bool first = true;
                            for (int i = 0; i < D.n; ++i)
                                for (int j = 0; j < D.n; ++j)
                                    if (D.has_arc(i, j)) { printf("%s(%d,%d)", first ? "" : ", ", i, j); first = false; }
                            printf("]\n");
                            printf("dual_w = [");
                            for (int i = 0; i < D.n; ++i) printf("%s%.6f", i ? ", " : "", bestDW[i]);
                            printf("]\n");
                            return 0;
                        }
                    }
                }
                double nxtE = energy(nxt);
                if (nxtE <= curE || uniform_real_distribution<double>(0, 1)(rng) < exp((curE - nxtE) / T)) {
                    cur = nxt; curE = nxtE;
                } else {
                    D.set_arc(u, v, o1); D.set_arc(v, u, o2);
                }
            }
        }
        printf("n=%d done: irred_total=%d, ge2=%d, ge3=%d, max_notsok=%d, min_lp=%.6f\n",
               n, irred_total, irred_ge2, irred_ge3, max_notsok_seen, min_lp);
        fflush(stdout);
    }
    return 0;
}
