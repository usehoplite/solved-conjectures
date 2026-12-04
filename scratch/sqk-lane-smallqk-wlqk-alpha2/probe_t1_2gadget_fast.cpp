#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <vector>

using namespace std;

static double solve_game_val(int m, int k, const double* M, vector<double>* dual_w = nullptr) {
    if (k == 0) return 0.0;
    for (int i = 0; i < m; ++i) {
        double mx = 0.0;
        for (int j = 0; j < k; ++j) mx = max(mx, M[i * k + j]);
        if (mx <= 1e-12) return 0.0;
    }
    int rows = k + 1, cols = m + k + 1;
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
        int enter = -1; double best = -1e-11;
        for (int c = 0; c < cols - 1; ++c) if (T[k * cols + c] < best) { best = T[k * cols + c]; enter = c; }
        if (enter == -1) break;
        int leave = -1; double min_r = 1e100;
        for (int r = 0; r < k; ++r) {
            double a = T[r * cols + enter];
            if (a > 1e-12) {
                double ratio = T[r * cols + (cols - 1)] / a;
                if (ratio < min_r - 1e-12 || (fabs(ratio - min_r) <= 1e-12 && basis[r] < basis[leave])) {
                    min_r = ratio; leave = r;
                }
            }
        }
        if (leave == -1) return 0.0;
        double inv = 1.0 / T[leave * cols + enter];
        for (int c = 0; c < cols; ++c) T[leave * cols + c] *= inv;
        for (int r = 0; r < rows; ++r) {
            if (r == leave) continue;
            double f = T[r * cols + enter];
            if (fabs(f) > 1e-15) for (int c = 0; c < cols; ++c) T[r * cols + c] -= f * T[leave * cols + c];
        }
        basis[leave] = enter;
    }
    double obj = T[k * cols + (cols - 1)];
    if (dual_w) {
        dual_w->assign(m, 0.0);
        for (int r = 0; r < k; ++r) if (basis[r] < m) (*dual_w)[basis[r]] = T[r * cols + (cols - 1)] / obj;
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
    int all_b_notsok;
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
    int abns = 0;
    for (int u = 0; u < n; ++u) if (!((sok_mask >> u) & 1u) && bu[u] && (bu[u] & sok_mask) == 0) abns++;
    int sv[20], ns = 0;
    for (int u = 0; u < n; ++u) if ((sok_mask >> u) & 1u) sv[ns++] = u;
    if (ns == 0) return {0.0, not_sok, b_cov, abns};
    double mat[20 * 20];
    for (int v = 0; v < n; ++v)
        for (int j = 0; j < ns; ++j) {
            int u = sv[j];
            if (u == v || D.has_arc(u, v)) mat[v * ns + j] = 1.0;
            else if (!D.has_arc(v, u)) mat[v * ns + j] = 0.5;
            else mat[v * ns + j] = 0.0;
        }
    return {solve_game_val(n, ns, mat, dw), not_sok, b_cov, abns};
}

int main() {
    mt19937_64 rng(7777777ULL);
    // Test n=13 (1-gadget+1-gadget) and n=16 (with 3-cycle A)
    for (int cfg = 0; cfg < 2; ++cfg) {
        int n = (cfg == 0) ? 13 : 16;
        // S1 = {0,1,2,3,4,5,6} (plus {13,14,15} if cfg==1), S2 = {7,8,9,10,11,12}
        auto inS1 = [&](int v) { return v <= 6 || v >= 13; };
        int irred_cnt = 0, abns_cnt = 0;
        double min_lp = 1.0;
        Digraph bestD; bestD.n = 0;
        vector<double> bestDW;

        for (int r = 0; r < 300; ++r) {
            Digraph D;
            D.init(n);
            auto add = [&](int u, int v) { D.set_arc(u, v, true); D.set_arc(v, u, false); };
            // Random co-bipartite
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v) {
                    bool same = (inS1(u) == inS1(v));
                    int st = same ? (rng() % 2) : (rng() % 3);
                    if (st == 0) D.set_arc(u, v, true);
                    else if (st == 1) D.set_arc(v, u, true);
                }
            // Plant Gadget 1 (u=0, b=7, M(0)={8..12})
            add(7, 0);
            for (int v = 8; v <= 12; ++v) { D.set_arc(0, v, false); D.set_arc(v, 0, false); }
            add(8, 9);
            for (int y : {10, 11, 12}) { add(9, y); add(y, 8); }
            add(10, 11); add(11, 12); add(12, 10);
            add(8, 7);
            for (int v : {9, 10, 11, 12}) add(7, v);

            // Plant Gadget 2 (b=7, b'=1, M(7)={2..6})
            add(1, 7);
            for (int v = 2; v <= 6; ++v) { D.set_arc(7, v, false); D.set_arc(v, 7, false); }
            add(2, 3);
            for (int y : {4, 5, 6}) { add(3, y); add(y, 2); }
            add(4, 5); add(5, 6); add(6, 4);
            add(2, 1);
            for (int v : {3, 4, 5, 6, 0}) add(1, v);
            for (int v : {2, 3, 4, 5, 6}) add(0, v);

            if (cfg == 1) {
                // Plant 3-cycle A = {13, 14, 15} in S1
                add(13, 14); add(14, 15); add(15, 13);
                for (int a : {13, 14, 15}) {
                    add(0, a);
                    add(7, a);
                    for (int v : {2, 3, 4, 5, 6}) add(a, v);
                    for (int v : {8, 9, 10, 11, 12}) add(a, v);
                }
            }

            Eval cur = eval_D(D);
            auto energy = [](const Eval& e) {
                return e.lp_val + 0.12 * e.b_cov - 0.06 * min(e.all_b_notsok, 2);
            };
            double curE = energy(cur);

            for (int s = 0; s < 600; ++s) {
                double T = 0.04 * pow(0.01, (double)s / 600.0);
                int u = rng() % n, v = rng() % (n - 1);
                if (v >= u) v++;
                if (u > v) swap(u, v);
                bool o1 = D.has_arc(u, v), o2 = D.has_arc(v, u);
                int ost = (o1 ? 1 : 0) | (o2 ? 2 : 0);
                bool same = (inS1(u) == inS1(v));
                int nst = same ? (ost == 1 ? 2 : 1) : (rng() % 3);
                if (nst == ost) continue;
                D.set_arc(u, v, (nst & 1) != 0);
                D.set_arc(v, u, (nst & 2) != 0);

                Eval nxt = eval_D(D);
                if (nxt.b_cov == 0) {
                    irred_cnt++;
                    if (nxt.all_b_notsok > 0) abns_cnt++;
                    if (nxt.lp_val < min_lp) {
                        min_lp = nxt.lp_val;
                        bestD = D;
                        eval_D(D, &bestDW);
                        if (min_lp < 0.5 - 1e-9) {
                            printf("\n!!! B-COVERED-IRREDUCIBLE CE FOUND (cfg=%d, n=%d, lp=%.9f, not_sok=%d, abns=%d) !!!\n",
                                   cfg, n, min_lp, nxt.not_sok, nxt.all_b_notsok);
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
        printf("cfg=%d (n=%d): irred=%d, abns=%d, min_lp=%.6f\n", cfg, n, irred_cnt, abns_cnt, min_lp);
        fflush(stdout);
    }
    return 0;
}
