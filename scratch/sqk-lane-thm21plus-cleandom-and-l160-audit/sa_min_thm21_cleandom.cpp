#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out_lo, out_hi, in_lo, in_hi;
    vector<int> dout, din;
    Digraph(int n_) : n(n_), out_lo(n_, 0), out_hi(n_, 0), in_lo(n_, 0), in_hi(n_, 0), dout(n_, 0), din(n_, 0) {}
    inline bool has_arc(int u, int v) const {
        return (v < 64) ? ((out_lo[u] >> v) & 1ULL) : ((out_hi[u] >> (v - 64)) & 1ULL);
    }
    inline void add_arc(int u, int v) {
        if (has_arc(u, v)) return;
        if (v < 64) out_lo[u] |= (1ULL << v); else out_hi[u] |= (1ULL << (v - 64));
        if (u < 64) in_lo[v] |= (1ULL << u); else in_hi[v] |= (1ULL << (u - 64));
        dout[u]++; din[v]++;
    }
    inline void del_arc(int u, int v) {
        if (!has_arc(u, v)) return;
        if (v < 64) out_lo[u] &= ~(1ULL << v); else out_hi[u] &= ~(1ULL << (v - 64));
        if (u < 64) in_lo[v] &= ~(1ULL << u); else in_hi[v] &= ~(1ULL << (u - 64));
        dout[u]--; din[v]--;
    }
};

struct EvalRes {
    int energy;
    int thm21_def;
    int cdom_fails;
    int deg_pen;
};

EvalRes evaluate(const Digraph& G, int Dmax) {
    int n = G.n;
    int e = (n % 2 == 0) ? 1 : 0;
    int req = 2 + e;
    int deg_pen = 0;
    for (int v = 0; v < n; v++) {
        if (G.dout[v] == 0) deg_pen += 50;
        if (G.din[v] == 0) deg_pen += 50;
        if (Dmax > 0 && G.dout[v] > Dmax) deg_pen += 20 * (G.dout[v] - Dmax);
    }
    uint64_t full_lo = (n >= 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    uint64_t full_hi = (n > 64) ? ((1ULL << (n - 64)) - 1ULL) : 0ULL;

    int thm21_def = 0;
    int cdom_fails = 0;

    for (int v = 0; v < n; v++) {
        if (G.dout[v] == 0) continue;
        uint64_t rem_lo = full_lo & ~G.out_lo[v];
        uint64_t rem_hi = full_hi & ~G.out_hi[v];
        if (v < 64) rem_lo &= ~(1ULL << v); else rem_hi &= ~(1ULL << (v - 64));

        uint64_t Sv_lo = 0, Sv_hi = 0;
        for (int u = 0; u < n; u++) {
            bool in_rem = (u < 64) ? ((rem_lo >> u) & 1ULL) : ((rem_hi >> (u - 64)) & 1ULL);
            if (!in_rem) continue;
            if (((G.in_lo[u] & rem_lo) | (G.in_hi[u] & rem_hi)) == 0) {
                if (u < 64) Sv_lo |= (1ULL << u); else Sv_hi |= (1ULL << (u - 64));
            }
        }
        int Q0 = 0, P0 = 0;
        while (true) {
            int best_q = -1, best_deg = 0;
            for (int u = 0; u < n; u++) {
                bool in_rem = (u < 64) ? ((rem_lo >> u) & 1ULL) : ((rem_hi >> (u - 64)) & 1ULL);
                if (!in_rem) continue;
                if (((G.in_lo[u] & rem_lo) | (G.in_hi[u] & rem_hi)) == 0) {
                    int od = __builtin_popcountll(G.out_lo[u] & rem_lo) + __builtin_popcountll(G.out_hi[u] & rem_hi);
                    if (od > best_deg) { best_deg = od; best_q = u; }
                }
            }
            if (best_q == -1) break;
            Q0++;
            P0 += best_deg;
            rem_lo &= ~G.out_lo[best_q];
            rem_hi &= ~G.out_hi[best_q];
            if (best_q < 64) rem_lo &= ~(1ULL << best_q); else rem_hi &= ~(1ULL << (best_q - 64));
        }
        int Siso_cnt = 0, Icov_cnt = 0;
        uint64_t cov_lo = 0, cov_hi = 0;
        for (int u = 0; u < n; u++) {
            bool in_rem = (u < 64) ? ((rem_lo >> u) & 1ULL) : ((rem_hi >> (u - 64)) & 1ULL);
            if (!in_rem) continue;
            if (((G.in_lo[u] & rem_lo) | (G.in_hi[u] & rem_hi)) == 0) {
                bool is_orig = (u < 64) ? ((Sv_lo >> u) & 1ULL) : ((Sv_hi >> (u - 64)) & 1ULL);
                if (is_orig) {
                    Siso_cnt++;
                    cov_lo |= G.out_lo[u];
                    cov_hi |= G.out_hi[u];
                } else {
                    Icov_cnt++;
                }
            }
        }
        int margin = Siso_cnt - G.dout[v] - (P0 - Q0) - Icov_cnt - req;
        if (margin < 0) thm21_def += (-margin);
        if (((G.out_lo[v] & ~cov_lo) | (G.out_hi[v] & ~cov_hi)) == 0) {
            cdom_fails++;
        }
    }
    return {thm21_def + 4 * cdom_fails + deg_pen, thm21_def, cdom_fails, deg_pen};
}

int main() {
    mt19937 rng(20261204);
    vector<pair<int,int>> configs = {
        {45, 8}, {51, 8}, {57, 8}, {63, 8}, {69, 8}, {75, 8},
        {54, 8}, {60, 8}, {66, 8}, {72, 8}
    };
    for (auto [n, Dmax] : configs) {
        int bestE = 1e9, best21 = 1e9, bestCD = 1e9;
        for (int restart = 0; restart < 4; restart++) {
            Digraph G(n);
            for (int i = 0; i < n; i++) {
                int target_d = 2 + (rng() % min(Dmax - 1, 5));
                for (int t = 0; t < target_d * 2 && G.dout[i] < target_d; t++) {
                    int j = rng() % n;
                    if (i != j && !G.has_arc(i, j) && !G.has_arc(j, i)) G.add_arc(i, j);
                }
            }
            auto cur = evaluate(G, Dmax);
            double T = 3.0;
            for (int step = 0; step < 3000; step++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                int mode = 0;
                if (G.has_arc(u, v)) mode = (rng() % 2 == 0) ? 1 : 2;
                else if (G.has_arc(v, u)) { swap(u, v); mode = (rng() % 2 == 0) ? 1 : 2; }
                else mode = 0;
                if (mode == 0) G.add_arc(u, v);
                else if (mode == 1) G.del_arc(u, v);
                else { G.del_arc(u, v); G.add_arc(v, u); }

                auto nxt = evaluate(G, Dmax);
                int diff = nxt.energy - cur.energy;
                if (diff <= 0 || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp(-diff / T)) {
                    cur = nxt;
                    if (cur.energy < bestE) {
                        bestE = cur.energy; best21 = cur.thm21_def; bestCD = cur.cdom_fails;
                    }
                    if (bestE == 0) break;
                } else {
                    if (mode == 0) G.del_arc(u, v);
                    else if (mode == 1) G.add_arc(u, v);
                    else { G.del_arc(v, u); G.add_arc(u, v); }
                }
                T *= 0.999;
            }
            if (bestE == 0) break;
        }
        cout << "SA n=" << n << " Dmax=" << Dmax << ": bestE=" << bestE << " (thm21_def=" << best21 << ", cdom_fails=" << bestCD << ")\n";
    }
    return 0;
}
