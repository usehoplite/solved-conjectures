#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[24], in[24], all;
    void init(int n_) { n = n_; all = (1u << n) - 1u; for (int i = 0; i < n; i++) out[i] = in[i] = 0; }
    void add_arc(int u, int v) { if (u == v) return; out[u] |= (1u << v); in[v] |= (1u << u); }
    void rem_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool source_free() const { for (int i = 0; i < n; i++) if (in[i] == 0) return false; return true; }
    uint32_t cov1(uint32_t Q) const {
        uint32_t c1 = Q, t = Q;
        while (t) { int u = __builtin_ctz(t); t &= t - 1; c1 |= out[u]; }
        return c1;
    }
};

bool dfs_complete(const Digraph& D, uint32_t Q, uint32_t banned, uint32_t cov, int rem) {
    if (cov == D.all) return true;
    if (rem == 0) return false;
    uint32_t uncov = D.all & ~cov;
    uint32_t avail = D.all & ~banned;
    int best_cnt = 100;
    uint32_t best_cands = 0;
    uint32_t tmp = uncov;
    while (tmp) {
        int u = __builtin_ctz(tmp); tmp &= tmp - 1;
        uint32_t d2 = (1u << u) | D.in[u];
        uint32_t t2 = D.in[u];
        while (t2) { int x = __builtin_ctz(t2); t2 &= t2 - 1; d2 |= D.in[x]; }
        uint32_t cands = d2 & avail;
        int cnt = __builtin_popcount(cands);
        if (cnt == 0) return false;
        if (cnt < best_cnt) { best_cnt = cnt; best_cands = cands; if (cnt == 1) break; }
    }
    uint32_t c = best_cands;
    while (c) {
        int w = __builtin_ctz(c); c &= c - 1;
        uint32_t add = (1u << w) | D.out[w];
        uint32_t t = D.out[w];
        while (t) { int x = __builtin_ctz(t); t &= t - 1; add |= D.out[x]; }
        if (dfs_complete(D, Q | (1u << w), banned | (1u << w) | D.out[w] | D.in[w], cov | add, rem - 1)) return true;
        banned |= (1u << w);
    }
    return false;
}

bool has_t01_qk(const Digraph& D, int v, int lim) {
    uint32_t starters = (1u << v) | D.in[v];
    uint32_t banned_prefix = 0;
    while (starters) {
        int w = __builtin_ctz(starters); starters &= starters - 1;
        uint32_t add = (1u << w) | D.out[w];
        uint32_t t = D.out[w];
        while (t) { int x = __builtin_ctz(t); t &= t - 1; add |= D.out[x]; }
        if (dfs_complete(D, 1u << w, banned_prefix | (1u << w) | D.out[w] | D.in[w], add, lim - 1)) return true;
        banned_prefix |= (1u << w);
    }
    return false;
}

int min_t01_size(const Digraph& D, int v, int max_lim) {
    for (int k = 1; k <= max_lim; k++) if (has_t01_qk(D, v, k)) return k;
    return max_lim + 1;
}

// Sparse / blowup structured SA for T01-SQK: start from disjoint digons/C3s + sparse arcs so min_t01 is high!
int main() {
    mt19937_64 rng(7772026ULL);
    cout << "=== Structured Sparse/Blowup SA Attack on T01-SQK (m = 6..18) ===" << endl;
    for (int m : {6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18}) {
        int lim = m / 2;
        int ce = 0, max_ms = 0;
        int restarts = (m <= 14 ? 40 : 20);
        int steps = (m <= 14 ? 1000 : 500);
        for (int tr = 0; tr < restarts; tr++) {
            bool ori = (tr % 2 == 0);
            Digraph D; D.init(m);
            // Seed with disjoint C3s (oriented) or disjoint digons (non-ori) + single arc into v=0
            if (ori) {
                for (int i = 0; i + 2 < m; i += 3) {
                    D.add_arc(i, i+1); D.add_arc(i+1, i+2); D.add_arc(i+2, i);
                }
                for (int i = 0; i < m; i++) if (D.in[i] == 0) D.add_arc(i - 1, i);
            } else {
                for (int i = 0; i + 1 < m; i += 2) {
                    D.add_arc(i, i+1); D.add_arc(i+1, i);
                }
                if (m % 2 == 1) D.add_arc(0, m - 1);
            }
            // Add a few random arcs
            for (int e = 0; e < m / 2; e++) {
                int a = rng() % m, b = rng() % m;
                if (a != b && !(ori && D.has_arc(b, a))) D.add_arc(a, b);
            }
            int v = 0;
            int cur_ms = min_t01_size(D, v, lim);
            if (cur_ms > max_ms) max_ms = cur_ms;
            if (cur_ms > lim) { ce++; cout << "CE at seed m=" << m << endl; return 0; }
            for (int s = 0; s < steps; s++) {
                int a = rng() % m, b = rng() % m;
                if (a == b) continue;
                bool had_ab = D.has_arc(a, b), had_ba = D.has_arc(b, a);
                if (had_ab) {
                    D.rem_arc(a, b);
                    if (D.in[b] == 0) { D.add_arc(a, b); continue; }
                } else {
                    if (ori && had_ba) {
                        D.rem_arc(b, a);
                        if (D.in[a] == 0) { D.add_arc(b, a); continue; }
                    }
                    D.add_arc(a, b);
                }
                int nms = min_t01_size(D, v, lim);
                if (nms > lim) {
                    ce++;
                    cout << "!!! T01-SQK CE FOUND at m=" << m << " ori=" << ori << " !!!" << endl;
                    for (int i = 0; i < m; i++) {
                        cout << "  " << i << " ->";
                        for (int j = 0; j < m; j++) if (D.has_arc(i, j)) cout << " " << j;
                        cout << endl;
                    }
                    return 0;
                }
                if (nms >= cur_ms || (rng() % 100 < 5)) {
                    cur_ms = nms;
                    if (nms > max_ms) max_ms = nms;
                } else {
                    if (had_ab) D.add_arc(a, b);
                    else { D.rem_arc(a, b); if (ori && had_ba) D.add_arc(b, a); }
                }
            }
        }
        cout << "m=" << m << " (lim=" << lim << "): ce=" << ce << " max_min_t01=" << max_ms << endl;
    }
    return 0;
}
