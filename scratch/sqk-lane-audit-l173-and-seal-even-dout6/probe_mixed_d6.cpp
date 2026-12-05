#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n, max_d, min_d;
    vector<uint64_t> out, in;
    Digraph(int n_, int min_d_, int max_d_) : n(n_), max_d(max_d_), min_d(min_d_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) { out[u] |= (1ULL << v); in[v] |= (1ULL << u); }
    void rem_arc(int u, int v) { out[u] &= ~(1ULL << v); in[v] &= ~(1ULL << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
    int dout(int u) const { return __builtin_popcountll(out[u]); }
    int din(int u) const { return __builtin_popcountll(in[u]); }
};

int eval_deficit(const Digraph &D, int e_par, bool require_no_w1, int &w1_cnt, int &max_din) {
    int n = D.n;
    uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    int def = 0;
    w1_cnt = 0;
    max_din = 0;
    for (int v = 0; v < n; v++) {
        int di = D.din(v);
        if (di == 0) def += 50;
        if (di == 1) { w1_cnt++; if (require_no_w1) def += 10; }
        if (di > max_din) max_din = di;
        int dv = D.dout(v);
        if (dv < D.min_d) def += 20 * (D.min_d - dv);
        if (dv > D.max_d) def += 20 * (dv - D.max_d);
        uint64_t Nv = D.out[v] | (1ULL << v);
        uint64_t H0 = all & ~Nv;
        uint64_t S = 0;
        uint64_t tmp = H0;
        while (tmp) {
            int u = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            if (D.in[u] && (D.in[u] & ~Nv) == 0) S |= (1ULL << u);
        }
        uint64_t U = 0;
        tmp = S;
        while (tmp) {
            int s = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            U |= (D.out[s] & H0);
        }
        int s_sz = __builtin_popcountll(S);
        int u_sz = __builtin_popcountll(U);
        int need = dv + 2 + e_par;
        if (s_sz - u_sz < need) def += (need - (s_sz - u_sz));
    }
    return def;
}

void run_sa(int n, int min_d, int max_d, int e_par, bool no_w1, int iters, uint64_t seed) {
    mt19937_64 rng(seed);
    Digraph D(n, min_d, max_d);
    for (int u = 0; u < n; u++) {
        int target = min_d + (rng() % (max_d - min_d + 1));
        int tries = 0;
        while (D.dout(u) < target && tries < 200) {
            int v = rng() % n;
            if (u != v && !D.has_arc(u, v) && !D.has_arc(v, u)) D.add_arc(u, v);
            tries++;
        }
    }
    int w1_cnt = 0, max_din = 0;
    int cur = eval_deficit(D, e_par, no_w1, w1_cnt, max_din);
    int best = cur, best_w1 = w1_cnt, best_mdin = max_din;
    double T0 = 3.0, T1 = 0.05;
    for (int it = 0; it < iters && best > 0; it++) {
        double frac = (double)it / iters;
        double T = T0 * pow(T1 / T0, frac);
        int mv = rng() % 3;
        int u = rng() % n, v = rng() % n;
        if (u == v) continue;
        bool did_add = false, did_rem = false, did_swap = false;
        int v2 = -1;
        if (mv == 0 && !D.has_arc(u, v) && !D.has_arc(v, u) && D.dout(u) < max_d) {
            D.add_arc(u, v); did_add = true;
        } else if (mv == 1 && D.has_arc(u, v) && D.dout(u) > min_d) {
            D.rem_arc(u, v); did_rem = true;
        } else {
            if (!D.has_arc(u, v)) continue;
            v2 = rng() % n;
            if (v2 == u || v2 == v || D.has_arc(u, v2) || D.has_arc(v2, u)) continue;
            D.rem_arc(u, v); D.add_arc(u, v2); did_swap = true;
        }
        int nw1 = 0, nmd = 0;
        int nxt = eval_deficit(D, e_par, no_w1, nw1, nmd);
        int delta = nxt - cur;
        if (delta <= 0 || exp(-delta / T) > (double)(rng() % 1000000) / 1000000.0) {
            cur = nxt;
            if (cur < best) { best = cur; best_w1 = nw1; best_mdin = nmd; }
        } else {
            if (did_add) D.rem_arc(u, v);
            else if (did_rem) D.add_arc(u, v);
            else if (did_swap) { D.rem_arc(u, v2); D.add_arc(u, v); }
        }
    }
    cout << "n=" << n << " d=[" << min_d << "," << max_d << "] e=" << e_par
         << (no_w1 ? " W1=0" : " mix ") << " -> best_def=" << best
         << " (w1=" << best_w1 << ", max_d-=" << best_mdin << ")\n";
}

int main() {
    for (int n : {16, 20, 24, 30, 36}) {
        run_sa(n, 3, 6, 1, true, 60000, 100 + n);
        run_sa(n, 2, 6, 1, false, 60000, 200 + n);
    }
    for (int n : {24, 32}) {
        run_sa(n, 3, 7, 1, true, 60000, 300 + n);
        run_sa(n, 2, 7, 1, false, 60000, 400 + n);
    }
    return 0;
}
