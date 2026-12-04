#include <bits/stdc++.h>
using namespace std;

// Fast exact V1D-QK min size for n <= 32 (branch-and-bound)
int min_v1d_qk_size(int n, const vector<uint32_t>& out, int t, int cutoff) {
    vector<uint32_t> in_m(n, 0);
    for (int u = 0; u < n; u++) {
        uint32_t m = out[u];
        while (m) {
            int v = __builtin_ctz(m);
            in_m[v] |= (1u << u);
            m &= m - 1;
        }
    }
    vector<uint32_t> adj(n), r2(n);
    for (int u = 0; u < n; u++) {
        adj[u] = out[u] | in_m[u] | (1u << u);
        uint32_t d1 = out[u], d2 = 0, mm = d1;
        while (mm) {
            int v = __builtin_ctz(mm);
            d2 |= out[v];
            mm &= mm - 1;
        }
        r2[u] = (1u << u) | d1 | d2;
    }
    uint32_t full = (n == 32) ? ~0u : ((1u << n) - 1);
    uint32_t in_t = in_m[t] | (1u << t);
    int best = cutoff + 1;

    // Order vertices: first pick one from in_t, then cover uncovered vertices!
    auto dfs = [&](auto& self, uint32_t forb, uint32_t cov, int sz) -> void {
        if (sz >= best) return;
        if (cov == full) {
            best = sz;
            return;
        }
        // Pick an uncovered vertex u with minimum number of available coverers!
        uint32_t uncov = full & ~cov;
        int best_u = -1, best_cnt = 100;
        uint32_t best_cands = 0;
        uint32_t mm = uncov;
        while (mm) {
            int u = __builtin_ctz(mm);
            // who can 2-dominate u and is not forbidden?
            uint32_t cands = 0;
            uint32_t avail = full & ~forb;
            // precompute or scan: n <= 28 so quick scan is fast
            uint32_t av = avail;
            int cnt = 0;
            while (av) {
                int w = __builtin_ctz(av);
                if ((r2[w] >> u) & 1) {
                    cands |= (1u << w);
                    cnt++;
                    if (cnt >= best_cnt) break;
                }
                av &= av - 1;
            }
            if (cnt == 0) return; // dead branch
            if (cnt < best_cnt) {
                best_cnt = cnt;
                best_u = u;
                best_cands = cands;
                if (cnt == 1) break;
            }
            mm &= mm - 1;
        }
        // Branch on w in best_cands
        uint32_t c = best_cands;
        while (c) {
            int w = __builtin_ctz(c);
            self(self, forb | adj[w], cov | r2[w], sz + 1);
            c &= c - 1;
        }
    };

    // First branch: pick a vertex v in in_t to guarantee t in N^+[Q]!
    uint32_t m = in_t;
    while (m) {
        int v = __builtin_ctz(m);
        dfs(dfs, adj[v], r2[v], 1);
        m &= m - 1;
    }
    return best;
}

bool is_sf(int n, const vector<uint32_t>& out) {
    uint32_t has_in = 0;
    for (int u = 0; u < n; u++) has_in |= out[u];
    uint32_t full = (n == 32) ? ~0u : ((1u << n) - 1);
    return has_in == full;
}

bool is_unblocked(int n, const vector<uint32_t>& out) {
    vector<uint32_t> in_m(n, 0);
    for (int u = 0; u < n; u++) {
        uint32_t m = out[u];
        while (m) {
            int v = __builtin_ctz(m);
            in_m[v] |= (1u << u);
            m &= m - 1;
        }
    }
    for (int u = 0; u < n; u++) {
        uint32_t d1 = out[u], d2 = 0, mm = d1;
        while (mm) {
            int v = __builtin_ctz(mm);
            d2 |= out[v];
            mm &= mm - 1;
        }
        uint32_t r2 = (1u << u) | d1 | d2;
        if (in_m[u] & ~r2) return false;
    }
    return true;
}

int main() {
    mt19937 rng(42);
    // 1. Sanity check on D_sink(8, 4) (n=25): should return 13 > 12!
    {
        int n = 25;
        vector<uint32_t> out(n, 0);
        out[0] |= (1u << 1);
        for (int b : {2, 3, 4}) { out[1] |= (1u << b); out[b] |= (1u << 0); }
        out[2] |= (1u << 3); out[3] |= (1u << 4); out[4] |= (1u << 2);
        for (int j = 0; j < 8; j++) out[1] |= (1u << (5 + j));
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 4; j++)
                out[2 + i] |= (1u << (13 + i * 4 + j));
        int mn = min_v1d_qk_size(n, out, 0, 13);
        cout << "Sanity D_sink(8,4) n=25: min_v1d = " << mn << " (expected 13)\n";
    }

    // 2. SA on 4-colorable source-free digraphs (n = 11, 13, 15, 17, 19, 21)
    cout << "--- 4-colorable V1D-SQK SA ---\n";
    for (int n : {11, 13, 15, 17, 19}) {
        int max_mn = 0;
        for (int restart = 0; restart < 20; restart++) {
            vector<int> col(n);
            // Put core of size 5..7 + leaves!
            int core = min(n, 5 + (restart % 3));
            for (int i = 0; i < core; i++) col[i] = i % 4;
            for (int i = core; i < n; i++) col[i] = 0;
            vector<uint32_t> out(n, 0);
            // build random sf 4-col digraph
            for (int u = 0; u < core; u++)
                for (int v = 0; v < core; v++)
                    if (col[u] != col[v] && (rng() % 100) < 55) out[u] |= (1u << v);
            for (int i = core; i < n; i++) {
                int p = 1 + (rng() % (core - 1));
                col[i] = (col[p] + 1) % 4;
                out[p] |= (1u << i);
            }
            for (int v = 0; v < core; v++) {
                uint32_t has = 0;
                for (int u = 0; u < n; u++) if ((out[u] >> v) & 1) has = 1;
                if (!has) {
                    for (int u = 0; u < core; u++) if (col[u] != col[v]) { out[u] |= (1u << v); break; }
                }
            }
            if (!is_sf(n, out)) continue;
            int cur = min_v1d_qk_size(n, out, 0, n / 2 + 1);
            max_mn = max(max_mn, cur);
            for (int step = 0; step < 600; step++) {
                int u = rng() % n, v = rng() % n;
                if (u == v || col[u] == col[v]) continue;
                out[u] ^= (1u << v);
                if (!is_sf(n, out)) { out[u] ^= (1u << v); continue; }
                int nxt = min_v1d_qk_size(n, out, 0, n / 2 + 1);
                if (nxt >= cur || (rng() % 100) < 5) {
                    cur = nxt;
                    if (cur > max_mn) max_mn = cur;
                    if (cur > n / 2) {
                        cout << "FOUND 4-COL CE at n=" << n << " min_v1d=" << cur << "!\n";
                        return 0;
                    }
                } else {
                    out[u] ^= (1u << v);
                }
            }
        }
        cout << "4-col n=" << n << " (floor(n/2)=" << n/2 << "): max min_v1d = " << max_mn << "\n";
    }

    // 3. SA on UNBLOCKED source-free digraphs (n = 9, 11, 13, 15)
    cout << "--- Unblocked Integral V1D-SQK SA ---\n";
    for (int n : {9, 11, 13, 15}) {
        int max_mn = 0;
        for (int restart = 0; restart < 15; restart++) {
            // Start from D_9 + digon-leaf pairs or random unblocked
            vector<uint32_t> out(n, 0);
            // Make a cycle 0->1->...->n-1->0? No, C_n is NOT unblocked for n>=4!
            // Start from disjoint K_2* + random digons/arcs!
            for (int i = 0; i + 1 < n; i += 2) {
                out[i] |= (1u << (i + 1));
                out[i + 1] |= (1u << i);
            }
            if (n % 2 == 1) {
                out[n - 1] |= (1u << (n - 2));
                out[n - 2] |= (1u << (n - 1));
            }
            int cur = min_v1d_qk_size(n, out, 0, n / 2 + 1);
            max_mn = max(max_mn, cur);
            for (int step = 0; step < 800; step++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                out[u] ^= (1u << v);
                if (!is_sf(n, out) || !is_unblocked(n, out)) { out[u] ^= (1u << v); continue; }
                int nxt = min_v1d_qk_size(n, out, 0, n / 2 + 1);
                if (nxt >= cur || (rng() % 100) < 10) {
                    cur = nxt;
                    if (cur > max_mn) max_mn = cur;
                    if (cur > n / 2) {
                        cout << "FOUND UNBLOCKED CE at n=" << n << " min_v1d=" << cur << "!\n";
                        return 0;
                    }
                } else {
                    out[u] ^= (1u << v);
                }
            }
        }
        cout << "Unblocked n=" << n << " (floor(n/2)=" << n/2 << "): max min_v1d = " << max_mn << "\n";
    }
    return 0;
}
