#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <vector>

using namespace std;

// Test structural properties of B-covered-irreducible alpha<=2 digraphs,
// AND specifically test:
// 1. Can B(u) ever be a subset of V \ S_ok(D) for some u not in S_ok(D)?
// 2. For u not in S_ok(D), how many blockers can u have, and can b in B(u) be in M(u)?
// 3. Can we construct a B-covered-irreducible digraph where |V \ S_ok| >= 2 and lp_val < 0.5
//    by directly minimizing lp_val on B-covered-irreducible digraphs with digons allowed AND oriented?
// 4. Test a direct dual-descent hypothesis:
//    For any w in Delta(V), let u* = argmax_{v in V} Phi_w(v).
//    If u* not in S_ok(D), check:
//      (H1) max_{b in B(u*)} Phi_w(b) >= 1/2?
//      (H2) max_{x in M(u*) U B(u*)} Phi_w(x) >= 1/2?
//      (H3) Is there ALWAYS a vertex v in S_ok(D) with Phi_w(v) >= 1/2?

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

    for (int iter = 0; iter < 600; ++iter) {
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
};

struct Eval {
    double lp_val;
    int not_sok;
    int b_cov;
    uint32_t sok_mask;
    int all_blockers_not_sok; // number of u not in S_ok whose B(u) is subset of V \ S_ok
    int b_in_M_not_sok;       // number of u not in S_ok with B(u) cap M(u) != empty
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
    int all_b_notsok = 0, b_in_M = 0;
    for (int u = 0; u < n; ++u) {
        if (!((sok_mask >> u) & 1u)) {
            if (bu[u] && (bu[u] & sok_mask) == 0) all_b_notsok++;
            if (bu[u] & mu[u]) b_in_M++;
        }
    }
    int sv[20], ns = 0;
    for (int u = 0; u < n; ++u) if ((sok_mask >> u) & 1u) sv[ns++] = u;
    if (ns == 0) return {0.0, not_sok, b_cov, sok_mask, all_b_notsok, b_in_M};
    double mat[20 * 20];
    for (int v = 0; v < n; ++v)
        for (int j = 0; j < ns; ++j) {
            int u = sv[j];
            if (u == v || D.has_arc(u, v)) mat[v * ns + j] = 1.0;
            else if (!D.has_arc(v, u)) mat[v * ns + j] = 0.5;
            else mat[v * ns + j] = 0.0;
        }
    return {solve_game_val(n, ns, mat, dw), not_sok, b_cov, sok_mask, all_b_notsok, b_in_M};
}

int main() {
    mt19937_64 rng(314159265ULL);
    int irred_total = 0;
    int cnt_all_b_notsok = 0;
    int cnt_b_in_M = 0;
    double min_lp = 1.0;
    Digraph bestD; bestD.n = 0;
    vector<double> bestDW;

    // Specifically optimize to find a B-covered-irreducible graph where SOME u not in S_ok
    // has ALL its blockers B(u) ALSO not in S_ok (like 7 -> 3 in G_8)!
    for (int n = 10; n <= 16; ++n) {
        int a = n / 2;
        for (int r = 0; r < 180; ++r) {
            Digraph D;
            D.init(n);
            for (int u = 0; u < n; ++u) {
                for (int v = u + 1; v < n; ++v) {
                    bool same = (u < a && v < a) || (u >= a && v >= a);
                    int st = same ? (rng() % 2) : (rng() % 3);
                    if (st == 0) D.set_arc(u, v, true);
                    else if (st == 1) D.set_arc(v, u, true);
                }
            }
            // Plant TWO 2/5-gadgets if n >= 12:
            // Gadget 1: u0=0 (in A), b1=a (in B), M(0) contains {a+1..a+5} (if n>=12)
            if (n >= 12 && n - a >= 6) {
                int b1 = a, x = a+1, z = a+2, y1 = a+3, y2 = a+4, y3 = a+5;
                D.set_arc(0, b1, false); D.set_arc(b1, 0, true);
                for (int v : {x, z, y1, y2, y3}) { D.set_arc(0, v, false); D.set_arc(v, 0, false); }
                D.set_arc(x, z, true); D.set_arc(z, x, false);
                for (int y : {y1, y2, y3}) {
                    D.set_arc(z, y, true); D.set_arc(y, z, false);
                    D.set_arc(y, x, true); D.set_arc(x, y, false);
                }
                D.set_arc(y1, y2, true); D.set_arc(y2, y1, false);
                D.set_arc(y2, y3, true); D.set_arc(y3, y2, false);
                D.set_arc(y3, y1, true); D.set_arc(y1, y3, false);
                D.set_arc(x, b1, true); D.set_arc(b1, x, false);
                for (int v : {z, y1, y2, y3}) { D.set_arc(b1, v, true); D.set_arc(v, b1, false); }
                // Gadget 2 for b1=a using A \ {0} = {1..5}:
                if (a >= 6) {
                    int b2 = 1, x2 = 2, z2 = 3, w1 = 4, w2 = 5;
                    // b2 -> b1
                    D.set_arc(b1, b2, false); D.set_arc(b2, b1, true);
                    for (int v : {x2, z2, w1, w2}) { D.set_arc(b1, v, false); D.set_arc(v, b1, false); }
                }
            }

            Eval cur = eval_D(D);
            auto energy = [](const Eval& e) {
                // Strongly drive b_cov -> 0, all_blockers_not_sok >= 1, and lp_val -> 0
                return e.lp_val + 0.15 * e.b_cov - 0.08 * min(e.all_blockers_not_sok, 2) - 0.02 * min(e.not_sok, 4);
            };
            double curE = energy(cur);

            for (int s = 0; s < 500; ++s) {
                double T = 0.05 * pow(0.01, (double)s / 500.0);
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
                    if (nxt.all_blockers_not_sok > 0) cnt_all_b_notsok++;
                    if (nxt.b_in_M_not_sok > 0) cnt_b_in_M++;
                    if (nxt.lp_val < min_lp) {
                        min_lp = nxt.lp_val;
                        bestD = D;
                        eval_D(D, &bestDW);
                        if (min_lp < 0.5 - 1e-9) {
                            printf("\n!!! B-COVERED-IRREDUCIBLE CE FOUND (n=%d, lp=%.9f, not_sok=%d, all_b_notsok=%d) !!!\n",
                                   n, min_lp, nxt.not_sok, nxt.all_blockers_not_sok);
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
        printf("n=%d: irred=%d, all_b_notsok=%d, b_in_M_notsok=%d, min_lp=%.6f\n",
               n, irred_total, cnt_all_b_notsok, cnt_b_in_M, min_lp);
        fflush(stdout);
    }
    return 0;
}
