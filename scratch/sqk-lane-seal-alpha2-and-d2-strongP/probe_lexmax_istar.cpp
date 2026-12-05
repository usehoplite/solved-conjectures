#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[20];
    uint32_t in[20];
    double w[20];
};

bool has_alpha_gt2(const Digraph& g) {
    int n = g.n;
    uint32_t adj[20];
    for (int i = 0; i < n; i++) adj[i] = g.out[i] | g.in[i] | (1u << i);
    uint32_t full = (1u << n) - 1;
    for (int i = 0; i < n; i++) {
        uint32_t m1 = (full & ~adj[i]) >> (i + 1);
        for (int j = i + 1; m1; j++, m1 >>= 1) if (m1 & 1u) {
            if ((full & ~adj[i] & ~adj[j]) >> (j + 1)) return true;
        }
    }
    return false;
}

uint32_t reach1(const Digraph& g, uint32_t S) {
    uint32_t r1 = S;
    for (int u = 0; u < g.n; u++) if ((S >> u) & 1u) r1 |= g.out[u];
    return r1;
}

uint32_t reach2(const Digraph& g, uint32_t S) {
    uint32_t r1 = reach1(g, S), r2 = r1;
    for (int u = 0; u < g.n; u++) if ((r1 >> u) & 1u) r2 |= g.out[u];
    return r2;
}

struct Res {
    bool istar_is_qk;
    double best_b_hit_qk;     // max w(N+[Q])/W over QKs Q of D with Q cap B(I*) != empty
    double best_b_a0_qk;      // max w(N+[Q])/W over QKs Q = {b} or {b,a} with b in B(I*), a in A0(b)
    double best_b_only_qk;    // max w(N+[b])/W over 1-QKs b in B(I*)
    double best_all_qk;       // max w(N+[Q])/W over all QKs Q of D
    int b_size;
    bool b_is_semicomp;
};

Res eval_lexmax(const Digraph& g) {
    int n = g.n;
    uint32_t full = (1u << n) - 1;
    double W = 0; for (int i = 0; i < n; i++) W += g.w[i];

    // Find lex-max IS I* maximizing (w(N+[I]), |N+[I]|)
    uint32_t Istar = 0;
    double best_w = -1;
    int best_sz = -1;
    for (int i = 0; i < n; i++) {
        uint32_t c = reach1(g, 1u << i);
        double cw = 0; int sz = __builtin_popcount(c);
        for (int k = 0; k < n; k++) if ((c >> k) & 1u) cw += g.w[k];
        if (cw > best_w + 1e-12 || (fabs(cw - best_w) <= 1e-12 && sz > best_sz)) {
            best_w = cw; best_sz = sz; Istar = 1u << i;
        }
        for (int j = i + 1; j < n; j++) {
            if (((g.out[i] | g.in[i]) >> j) & 1u) continue;
            uint32_t c2 = reach1(g, (1u << i) | (1u << j));
            double cw2 = 0; int sz2 = __builtin_popcount(c2);
            for (int k = 0; k < n; k++) if ((c2 >> k) & 1u) cw2 += g.w[k];
            if (cw2 > best_w + 1e-12 || (fabs(cw2 - best_w) <= 1e-12 && sz2 > best_sz)) {
                best_w = cw2; best_sz = sz2; Istar = (1u << i) | (1u << j);
            }
        }
    }

    uint32_t B = full & ~reach2(g, Istar);
    if (!B) return {true, best_w / W, best_w / W, best_w / W, best_w / W, 0, true};

    // Verify B is semicomplete
    bool b_sc = true;
    for (int i = 0; i < n; i++) if ((B >> i) & 1u)
        for (int j = i + 1; j < n; j++) if ((B >> j) & 1u)
            if (!(((g.out[i] | g.in[i]) >> j) & 1u)) b_sc = false;

    uint32_t NpI = reach1(g, Istar);
    double b_hit = 0, b_a0 = 0, b_only = 0, all_qk = 0;

    for (int i = 0; i < n; i++) {
        if (reach2(g, 1u << i) == full) {
            uint32_t c = reach1(g, 1u << i);
            double cw = 0; for (int k = 0; k < n; k++) if ((c >> k) & 1u) cw += g.w[k];
            all_qk = max(all_qk, cw);
            if ((B >> i) & 1u) {
                b_hit = max(b_hit, cw);
                b_a0 = max(b_a0, cw);
                b_only = max(b_only, cw);
            }
        }
    }
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            if (((g.out[i] | g.in[i]) >> j) & 1u) continue;
            if (reach2(g, (1u << i) | (1u << j)) == full) {
                uint32_t c = reach1(g, (1u << i) | (1u << j));
                double cw = 0; for (int k = 0; k < n; k++) if ((c >> k) & 1u) cw += g.w[k];
                all_qk = max(all_qk, cw);
                bool ib = ((B >> i) & 1u), jb = ((B >> j) & 1u);
                if (ib || jb) {
                    b_hit = max(b_hit, cw);
                    int b = ib ? i : j, a = ib ? j : i;
                    if ((NpI >> a) & 1u) b_a0 = max(b_a0, cw);
                }
            }
        }
    }
    return {false, b_hit / W, b_a0 / W, b_only / W, all_qk / W, __builtin_popcount(B), b_sc};
}

int main() {
    mt19937_64 rng(31415926ULL);
    for (int n : {7, 8, 9, 10}) {
        int evals = 0, nonqk_cnt = 0, non_sc_b = 0;
        double min_bhit = 1e9, min_ba0 = 1e9, min_bonly = 1e9;
        Digraph worst_g{}; Res worst_r{};
        for (int rep = 0; rep < 300; rep++) {
            Digraph g{}; g.n = n;
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++) {
                    if (rng() & 1) { g.out[i] |= (1u << j); g.in[j] |= (1u << i); }
                    else { g.out[j] |= (1u << i); g.in[i] |= (1u << j); }
                }
            for (int t = 0; t < n * 2; t++) {
                int u = rng() % n, v = rng() % n;
                if (u == v || !((g.out[u] >> v) & 1u)) continue;
                g.out[u] &= ~(1u << v); g.in[v] &= ~(1u << u);
                if (has_alpha_gt2(g)) { g.out[u] |= (1u << v); g.in[v] |= (1u << u); }
            }
            for (int i = 0; i < n; i++) g.w[i] = (double)(1 + rng() % 10);
            auto cr = eval_lexmax(g);
            double cv = cr.istar_is_qk ? 1.0 : cr.best_b_hit_qk;
            double T = 0.06;
            for (int step = 0; step < 2000; step++) {
                evals++;
                Digraph ng = g;
                if ((rng() & 1) == 0) {
                    int u = rng() % n;
                    int op = rng() % 4;
                    if (op == 0) ng.w[u] = 0.0;
                    else if (op == 1) ng.w[u] = max(0.0, ng.w[u] + ((rng() & 1) ? 1.0 : -1.0));
                    else if (op == 2) ng.w[u] = (double)(rng() % 15);
                    else ng.w[u] *= ((rng() & 1) ? 1.7 : 0.6);
                    double W = 0; for (int i = 0; i < n; i++) W += ng.w[i];
                    if (W < 1e-9) continue;
                } else {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    int st = rng() % 4;
                    ng.out[u] &= ~(1u << v); ng.in[v] &= ~(1u << u);
                    ng.out[v] &= ~(1u << u); ng.in[u] &= ~(1u << v);
                    if (st == 1 || st == 3) { ng.out[u] |= (1u << v); ng.in[v] |= (1u << u); }
                    if (st == 2 || st == 3) { ng.out[v] |= (1u << u); ng.in[u] |= (1u << v); }
                    if (has_alpha_gt2(ng)) continue;
                }
                auto nr = eval_lexmax(ng);
                if (!nr.b_is_semicomp) non_sc_b++;
                if (!nr.istar_is_qk) {
                    nonqk_cnt++;
                    if (nr.best_b_hit_qk < min_bhit) { min_bhit = nr.best_b_hit_qk; worst_g = ng; worst_r = nr; }
                    min_ba0 = min(min_ba0, nr.best_b_a0_qk);
                    min_bonly = min(min_bonly, nr.best_b_only_qk);
                }
                double nv = nr.istar_is_qk ? 1.0 : nr.best_b_hit_qk;
                if (nv <= cv || exp(-(nv - cv) / T) > (double)(rng() % 1000000) / 1e6) {
                    g = ng; cv = nv; cr = nr;
                }
                T *= 0.998;
            }
        }
        cout << "n=" << n << " evals=" << evals << " nonQK_I*=" << nonqk_cnt
             << " non_SC_B=" << non_sc_b
             << " min_B_hit=" << fixed << setprecision(6) << min_bhit
             << " min_B_A0=" << min_ba0 << " min_B_only=" << min_bonly
             << " (worst all_QK=" << worst_r.best_all_qk << " |B|=" << worst_r.b_size << ")\n";
    }
    return 0;
}
