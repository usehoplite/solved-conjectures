#include <bits/stdc++.h>
using namespace std;

// Fast bitset-based evaluation for n <= 128
struct Bits {
    uint64_t lo = 0, hi = 0;
    inline void set(int i) { if (i < 64) lo |= (1ULL << i); else hi |= (1ULL << (i - 64)); }
    inline void reset(int i) { if (i < 64) lo &= ~(1ULL << i); else hi &= ~(1ULL << (i - 64)); }
    inline bool test(int i) const { return (i < 64) ? ((lo >> i) & 1ULL) : ((hi >> (i - 64)) & 1ULL); }
    inline bool any() const { return (lo | hi) != 0; }
    inline bool none() const { return (lo | hi) == 0; }
    inline int count() const { return __builtin_popcountll(lo) + __builtin_popcountll(hi); }
    inline int ctz() const { return lo ? __builtin_ctzll(lo) : (64 + __builtin_ctzll(hi)); }
    inline Bits operator&(const Bits& o) const { return {lo & o.lo, hi & o.hi}; }
    inline Bits operator|(const Bits& o) const { return {lo | o.lo, hi | o.hi}; }
    inline Bits operator~() const { return {~lo, ~hi}; }
    inline Bits& operator|=(const Bits& o) { lo |= o.lo; hi |= o.hi; return *this; }
    inline Bits& operator&=(const Bits& o) { lo &= o.lo; hi &= o.hi; return *this; }
    inline bool is_subset_of(const Bits& o) const { return ((lo & ~o.lo) | (hi & ~o.hi)) == 0; }
};

struct EvalResult {
    int score; // 0 = passes ALL (SF, Thm 2.1+, Hit-Cap, True S_iso_all-Clean-Dom)
    int sf_pen;
    int thm21_pen;
    int hit_pen;
    int cd_iso_pen;
    int dplus;
};

EvalResult evaluate(int n, const vector<Bits>& adj, const vector<Bits>& radj, int max_dplus_cap) {
    Bits ALL;
    for (int i = 0; i < n; ++i) ALL.set(i);
    int e = (n % 2 == 0) ? 1 : 0;
    int sf_pen = 0, thm21_pen = 0, hit_pen = 0, cd_iso_pen = 0, dplus = 0;
    for (int v = 0; v < n; ++v) {
        int dp = adj[v].count();
        int dm = radj[v].count();
        if (dp > dplus) dplus = dp;
        if (dp == 0) sf_pen += 50;
        if (dm == 0) sf_pen += 50;
        if (max_dplus_cap > 0 && dp > max_dplus_cap) sf_pen += 20 * (dp - max_dplus_cap);
    }
    if (sf_pen > 0) {
        return {10000 + sf_pen, sf_pen, 0, 0, 0, dplus};
    }

    for (int v = 0; v < n; ++v) {
        Bits Nv = adj[v];
        Bits R = ALL & (~Nv);
        R.reset(v);
        Bits Q0, P0;
        while (true) {
            int picked = -1;
            Bits tmp = R;
            while (tmp.any()) {
                int u = tmp.ctz();
                tmp.reset(u);
                if ((radj[u] & R).none() && (adj[u] & R).any()) {
                    picked = u;
                    break;
                }
            }
            if (picked < 0) break;
            Q0.set(picked);
            Bits cov = adj[picked] & R;
            P0 |= cov;
            R &= (~cov);
            R.reset(picked);
        }
        Bits S_iso_all;
        {
            Bits tmp = R;
            while (tmp.any()) {
                int w = tmp.ctz();
                tmp.reset(w);
                if ((radj[w] & R).none()) S_iso_all.set(w);
            }
        }
        Bits R_sf = R & (~S_iso_all);
        Bits I_cov, S_rem;
        {
            Bits tmp = S_iso_all;
            while (tmp.any()) {
                int w = tmp.ctz();
                tmp.reset(w);
                if ((radj[w] & P0).any()) I_cov.set(w);
                else S_rem.set(w);
            }
        }
        int req = adj[v].count() + 2 + (P0.count() - Q0.count()) + I_cov.count() + e;
        int mg = S_rem.count() - req;
        if (mg < 0) thm21_pen += (-mg);
        if ((radj[v] & (Q0 | R_sf)).none()) hit_pen += 1;
        Bits out_iso;
        {
            Bits tmp = S_iso_all;
            while (tmp.any()) {
                int w = tmp.ctz();
                tmp.reset(w);
                out_iso |= adj[w];
            }
        }
        if (Nv.is_subset_of(out_iso)) cd_iso_pen += 1;
    }
    int score = thm21_pen * 3 + hit_pen * 8 + cd_iso_pen * 8;
    return {score, sf_pen, thm21_pen, hit_pen, cd_iso_pen, dplus};
}

int main(int argc, char** argv) {
    int seed = (argc > 1) ? atoi(argv[1]) : 42;
    mt19937 rng(seed);
    vector<pair<int, int>> configs = {
        {15, 6}, {21, 6}, {27, 6}, {33, 6},
        {25, 0}, {35, 0}, {45, 0}, {55, 0}, {65, 0}
    };
    for (auto [n, dcap] : configs) {
        int best_global = 1e9;
        EvalResult best_res{};
        for (int restart = 0; restart < 4; ++restart) {
            vector<Bits> adj(n), radj(n);
            for (int u = 0; u < n; ++u) {
                for (int v = u + 1; v < n; ++v) {
                    int r = rng() % 100;
                    int p = (dcap > 0) ? (dcap * 100 / n) : 18;
                    if (r < p) {
                        if (rng() & 1) { adj[u].set(v); radj[v].set(u); }
                        else { adj[v].set(u); radj[u].set(v); }
                    }
                }
            }
            for (int u = 0; u < n; ++u) {
                if (adj[u].none()) {
                    int v = (u + 1 + rng() % (n - 1)) % n;
                    if (!adj[v].test(u)) { adj[u].set(v); radj[v].set(u); }
                }
                if (radj[u].none()) {
                    int v = (u + 1 + rng() % (n - 1)) % n;
                    if (!adj[u].test(v)) { adj[v].set(u); radj[u].set(v); }
                }
            }
            EvalResult cur = evaluate(n, adj, radj, dcap);
            double T = 15.0;
            int steps = (n <= 35) ? 12000 : 5000;
            for (int step = 0; step < steps; ++step) {
                int u = rng() % n, v = rng() % (n - 1);
                if (v >= u) v++;
                int old_state = adj[u].test(v) ? 1 : (adj[v].test(u) ? 2 : 0);
                int new_state = (old_state + 1 + (rng() & 1)) % 3;
                if (old_state == 1) { adj[u].reset(v); radj[v].reset(u); }
                else if (old_state == 2) { adj[v].reset(u); radj[u].reset(v); }
                if (new_state == 1) { adj[u].set(v); radj[v].set(u); }
                else if (new_state == 2) { adj[v].set(u); radj[u].set(v); }

                EvalResult nxt = evaluate(n, adj, radj, dcap);
                int delta = nxt.score - cur.score;
                if (delta <= 0 || exp(-delta / T) > uniform_real_distribution<double>(0, 1)(rng)) {
                    cur = nxt;
                    if (cur.score < best_global) {
                        best_global = cur.score;
                        best_res = cur;
                    }
                    if (cur.score == 0) break;
                } else {
                    if (new_state == 1) { adj[u].reset(v); radj[v].reset(u); }
                    else if (new_state == 2) { adj[v].reset(u); radj[u].reset(v); }
                    if (old_state == 1) { adj[u].set(v); radj[v].set(u); }
                    else if (old_state == 2) { adj[v].set(u); radj[u].set(v); }
                }
                T *= 0.9997;
            }
            if (best_global == 0) break;
        }
        cout << "n=" << n << " dcap=" << dcap
             << " | best_score=" << best_global
             << " (thm21=" << best_res.thm21_pen
             << " hit=" << best_res.hit_pen
             << " cd_iso=" << best_res.cd_iso_pen
             << " D+=" << best_res.dplus << ")\n" << flush;
    }
    return 0;
}
