#include <bits/stdc++.h>
using namespace std;

// Fast bitmask QK checker for n <= 20
// Returns:
//   0 if there exists a QK Q with |Q| <= limit and v in N^+[Q] (Type 0 or 1)
//   1 if NO such Q exists (i.e. T01-SQK FAILS for (H, v))
// Also computes min_t01_size (min size of a QK Q with v in N^+[Q]) and min_qk_size.

struct Digraph {
    int n;
    uint32_t out[24];
    uint32_t in[24];
    uint32_t all;
    void init(int n_) {
        n = n_;
        all = (1u << n) - 1u;
        for (int i = 0; i < n; i++) out[i] = in[i] = 0;
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void rem_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool has_arc(int u, int v) const {
        return (out[u] >> v) & 1u;
    }
    bool source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    uint32_t cov2(uint32_t Q) const {
        uint32_t c1 = Q;
        uint32_t tmp = Q;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            c1 |= out[u];
        }
        uint32_t c2 = c1;
        tmp = c1 & ~Q;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            c2 |= out[u];
        }
        return c2;
    }
    uint32_t cov1(uint32_t Q) const {
        uint32_t c1 = Q;
        uint32_t tmp = Q;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            c1 |= out[u];
        }
        return c1;
    }
};

// Exact check for existence of QK Q with |Q| <= limit and v in N^+[Q]
// We branch on the first vertex u in N^-[v] (including v itself) that enters Q!
// Since v must be in N^+[Q], Q MUST intersect N^-[v] = {v} U in[v].
// Wait: we can just pick which w in {v} U in[v] is in Q (or iterate over w in N^-[v],
// put w in Q, ban all neighbors of w, and then search for an independent set completing 2-domination
// of remaining vertices with remaining budget limit - 1).

bool dfs_complete(const Digraph& D, uint32_t Q, uint32_t banned, uint32_t cov, int rem) {
    if (cov == D.all) return true;
    if (rem == 0) return false;
    // Find an uncovered vertex with fewest available 2-dominators (MRV heuristic)
    uint32_t uncov = D.all & ~cov;
    uint32_t avail = D.all & ~banned;
    int best_u = -1;
    uint32_t best_cands = 0;
    int best_cnt = 100;
    uint32_t tmp = uncov;
    while (tmp) {
        int u = __builtin_ctz(tmp);
        tmp &= tmp - 1;
        // Who in avail can 2-dominate u?
        // w == u, or w in in[u], or w in in[in[u]]
        uint32_t d1 = (1u << u) | D.in[u];
        uint32_t d2 = d1;
        uint32_t t2 = D.in[u];
        while (t2) {
            int x = __builtin_ctz(t2);
            t2 &= t2 - 1;
            d2 |= D.in[x];
        }
        uint32_t cands = d2 & avail;
        int cnt = __builtin_popcount(cands);
        if (cnt == 0) return false;
        if (cnt < best_cnt) {
            best_cnt = cnt;
            best_u = u;
            best_cands = cands;
            if (cnt == 1) break;
        }
    }
    // Branch on best_cands
    uint32_t c = best_cands;
    while (c) {
        int w = __builtin_ctz(c);
        c &= c - 1;
        uint32_t nQ = Q | (1u << w);
        uint32_t nbanned = banned | (1u << w) | D.out[w] | D.in[w];
        // Update cov incrementally: w, out[w], out[out[w]]
        uint32_t add = (1u << w) | D.out[w];
        uint32_t t = D.out[w];
        while (t) {
            int x = __builtin_ctz(t);
            t &= t - 1;
            add |= D.out[x];
        }
        if (dfs_complete(D, nQ, nbanned, cov | add, rem - 1)) return true;
        // Also we can ban w for subsequent branches of this loop
        avail &= ~(1u << w);
        banned |= (1u << w);
    }
    return false;
}

bool has_t01_qk(const Digraph& D, int v, int limit) {
    if (limit <= 0) return false;
    uint32_t starters = (1u << v) | D.in[v];
    uint32_t banned_prefix = 0;
    while (starters) {
        int w = __builtin_ctz(starters);
        starters &= starters - 1;
        uint32_t Q = (1u << w);
        uint32_t banned = banned_prefix | (1u << w) | D.out[w] | D.in[w];
        uint32_t cov = (1u << w) | D.out[w];
        uint32_t t = D.out[w];
        while (t) {
            int x = __builtin_ctz(t);
            t &= t - 1;
            cov |= D.out[x];
        }
        if (dfs_complete(D, Q, banned, cov, limit - 1)) return true;
        banned_prefix |= (1u << w);
    }
    return false;
}

// Smooth energy for SA: max over all w in N^-[v] of min uncovered vertices by any IS of size <= limit containing w?
// Even simpler & faster: compute min size of a T01 QK (up to limit+2), or count how many starters w in N^-[v]
// succeed with budget limit, and if > 0, count how many distinct T01 QKs of size <= limit exist (capped at 50),
// or maximize min_t01_size!
int min_t01_size(const Digraph& D, int v, int max_lim) {
    for (int k = 1; k <= max_lim; k++) {
        if (has_t01_qk(D, v, k)) return k;
    }
    return max_lim + 1;
}

int count_t01_starters(const Digraph& D, int v, int limit) {
    int cnt = 0;
    uint32_t starters = (1u << v) | D.in[v];
    while (starters) {
        int w = __builtin_ctz(starters);
        starters &= starters - 1;
        uint32_t Q = (1u << w);
        uint32_t banned = (1u << w) | D.out[w] | D.in[w];
        uint32_t cov = (1u << w) | D.out[w];
        uint32_t t = D.out[w];
        while (t) {
            int x = __builtin_ctz(t);
            t &= t - 1;
            cov |= D.out[x];
        }
        if (dfs_complete(D, Q, banned, cov, limit - 1)) cnt++;
    }
    return cnt;
}

int main() {
    mt19937_64 rng(20261204ULL);
    cout << "=== SA + Random Attack on T01-SQK (m = 13..18) ===" << endl;
    for (int m : {13, 14, 15, 16, 17, 18}) {
        int lim = m / 2;
        int ce_found = 0;
        int max_minsz = 0;
        int min_starters = 100;
        int trials = (m <= 15 ? 400 : 150);
        int sa_steps = (m <= 15 ? 800 : 400);
        for (int tr = 0; tr < trials; tr++) {
            bool oriented = (tr % 2 == 0);
            Digraph D;
            D.init(m);
            double p = 0.12 + 0.30 * (rng() % 100) / 100.0;
            for (int i = 0; i < m; i++) {
                for (int j = i + 1; j < m; j++) {
                    if (oriented) {
                        double r = (rng() % 10000) / 10000.0;
                        if (r < p) D.add_arc(i, j);
                        else if (r < 2 * p) D.add_arc(j, i);
                    } else {
                        if ((rng() % 10000) / 10000.0 < p) D.add_arc(i, j);
                        if ((rng() % 10000) / 10000.0 < p) D.add_arc(j, i);
                    }
                }
            }
            for (int i = 0; i < m; i++) {
                if (D.in[i] == 0) {
                    int u = (i + 1 + rng() % (m - 1)) % m;
                    if (oriented && D.has_arc(i, u)) D.rem_arc(i, u);
                    D.add_arc(u, i);
                }
            }
            int v = 0;
            // Quick check
            if (!has_t01_qk(D, v, lim)) {
                ce_found++;
                cout << "!!! COUNTEREXAMPLE FOUND at m=" << m << " !!!" << endl;
                return 0;
            }
            // SA minimizing count_t01_starters (and maximizing min_t01_size)
            int cur_st = count_t01_starters(D, v, lim);
            int cur_ms = min_t01_size(D, v, lim);
            // Energy to MINIMIZE: (lim - cur_ms) * 100 + cur_st
            int cur_E = (lim - cur_ms) * 100 + cur_st;
            if (cur_ms > max_minsz) max_minsz = cur_ms;
            if (cur_st < min_starters) min_starters = cur_st;
            if (tr < 20) { // Run SA on first 20 trials per m
                for (int step = 0; step < sa_steps; step++) {
                    int a = rng() % m, b = rng() % m;
                    if (a == b) continue;
                    bool had_ab = D.has_arc(a, b);
                    bool had_ba = D.has_arc(b, a);
                    if (had_ab) {
                        D.rem_arc(a, b);
                        if (D.in[b] == 0) { D.add_arc(a, b); continue; }
                    } else {
                        if (oriented && had_ba) {
                            D.rem_arc(b, a);
                            if (D.in[a] == 0) { D.add_arc(b, a); continue; }
                        }
                        D.add_arc(a, b);
                    }
                    int nst = count_t01_starters(D, v, lim);
                    if (nst == 0) {
                        ce_found++;
                        cout << "!!! SA COUNTEREXAMPLE FOUND at m=" << m << " oriented=" << oriented << " !!!" << endl;
                        for (int i = 0; i < m; i++) {
                            cout << i << ":";
                            for (int j = 0; j < m; j++) if (D.has_arc(i, j)) cout << " " << j;
                            cout << endl;
                        }
                        return 0;
                    }
                    int nms = min_t01_size(D, v, lim);
                    int nE = (lim - nms) * 100 + nst;
                    if (nE <= cur_E || (rng() % 100 < 5)) {
                        cur_E = nE;
                        if (nms > max_minsz) max_minsz = nms;
                        if (nst < min_starters) min_starters = nst;
                    } else {
                        // revert
                        if (had_ab) D.add_arc(a, b);
                        else {
                            D.rem_arc(a, b);
                            if (oriented && had_ba) D.add_arc(b, a);
                        }
                    }
                }
            }
        }
        cout << "m=" << m << " (lim=" << lim << "): ce=" << ce_found
             << " max_min_t01=" << max_minsz << " min_starters=" << min_starters << endl;
    }
    return 0;
}
