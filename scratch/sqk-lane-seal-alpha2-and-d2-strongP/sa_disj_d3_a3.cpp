#include <bits/stdc++.h>
using namespace std;

struct Graph {
    int n;
    uint32_t out[20];
    uint32_t in[20];
};

bool is_sf(const Graph& g) {
    for (int i = 0; i < g.n; i++) if (!g.in[i]) return false;
    return true;
}

bool has_alpha_gt3(const Graph& g) {
    int n = g.n;
    uint32_t adj[20];
    for (int i = 0; i < n; i++) adj[i] = g.out[i] | g.in[i] | (1u << i);
    uint32_t full = (1u << n) - 1;
    for (int a = 0; a < n; a++) {
        uint32_t m1 = (full & ~adj[a]) >> (a + 1);
        for (int b = a + 1; m1; b++, m1 >>= 1) if (m1 & 1u) {
            uint32_t m2 = (full & ~adj[a] & ~adj[b]) >> (b + 1);
            for (int c = b + 1; m2; c++, m2 >>= 1) if (m2 & 1u) {
                if ((full & ~adj[a] & ~adj[b] & ~adj[c]) >> (c + 1)) return true;
            }
        }
    }
    return false;
}

int count_disj_min_qks(const Graph& g, int cap = 5000) {
    int n = g.n;
    uint32_t full = (1u << n) - 1;
    uint32_t adj[20];
    for (int i = 0; i < n; i++) adj[i] = g.out[i] | g.in[i] | (1u << i);
    vector<uint32_t> qks;
    qks.reserve(256);

    function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forbid, uint32_t r1) {
        if ((int)qks.size() >= cap) return;
        uint32_t r2 = r1, tmp = r1;
        while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; r2 |= g.out[u]; }
        if (r2 == full) {
            qks.push_back(cur);
            return;
        }
        for (int v = idx; v < n; v++) {
            if ((forbid >> v) & 1u) continue;
            dfs(v + 1, cur | (1u << v), forbid | adj[v], r1 | (1u << v) | g.out[v]);
            if ((int)qks.size() >= cap) return;
        }
    };
    dfs(0, 0, 0, 0);
    int disj = 0, m = (int)qks.size();
    for (int i = 0; i < m; i++)
        for (int j = i + 1; j < m; j++)
            if ((qks[i] & qks[j]) == 0) disj++;
    return disj;
}

int main() {
    mt19937_64 rng(999171ULL);
    cout << "=== Targeted Disjoint-QK SA: Delta^+(D) <= 3 ===\n";
    for (int n : {9, 10, 11, 12, 13, 14, 15, 16}) {
        int evals = 0, min_d = 1e9, fails = 0;
        for (int rep = 0; rep < 200; rep++) {
            Graph g{}; g.n = n;
            int core = (rep % 2 == 0) ? n : max(5, n - (int)(rng() % (n / 2)));
            for (int i = 0; i < core; i++) {
                int j = (i + 1) % core;
                g.out[i] |= (1u << j); g.in[j] |= (1u << i);
            }
            for (int i = core; i < n; i++) {
                int u = rng() % core;
                if (__builtin_popcount(g.out[u]) < 3) {
                    g.out[u] |= (1u << i); g.in[i] |= (1u << u);
                } else {
                    for (int k = 0; k < core; k++) if (__builtin_popcount(g.out[k]) < 3) {
                        g.out[k] |= (1u << i); g.in[i] |= (1u << k); break;
                    }
                }
            }
            for (int i = 0; i < core; i++) {
                int targ = 1 + rng() % 3;
                int tries = 0;
                while (__builtin_popcount(g.out[i]) < targ && tries++ < 20) {
                    int j = rng() % n;
                    if (j == i || ((g.out[i] >> j) & 1u)) continue;
                    g.out[i] |= (1u << j); g.in[j] |= (1u << i);
                }
            }
            if (!is_sf(g)) continue;
            int cur = count_disj_min_qks(g);
            for (int step = 0; step < 300; step++) {
                evals++;
                if (cur < min_d) min_d = cur;
                if (cur == 0) {
                    fails++;
                    cout << "FOUND D+<=3 0-DISJ n=" << n << " arcs: ";
                    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++)
                        if ((g.out[i] >> j) & 1u) cout << "(" << i << "," << j << ") ";
                    cout << "\n";
                    break;
                }
                Graph ng = g;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if ((ng.out[u] >> v) & 1u) {
                    ng.out[u] &= ~(1u << v); ng.in[v] &= ~(1u << u);
                    if (!is_sf(ng)) continue;
                } else {
                    if (__builtin_popcount(ng.out[u]) >= 3) {
                        uint32_t m = ng.out[u];
                        int pick = rng() % __builtin_popcount(m);
                        int w = -1;
                        for (int k = 0; k < n; k++) if ((m >> k) & 1u) { if (pick-- == 0) { w = k; break; } }
                        ng.out[u] &= ~(1u << w); ng.in[w] &= ~(1u << u);
                    }
                    ng.out[u] |= (1u << v); ng.in[v] |= (1u << u);
                    if (!is_sf(ng)) continue;
                }
                int nr = count_disj_min_qks(ng);
                if (nr <= cur || (rng() % 25 == 0)) { g = ng; cur = nr; }
            }
            if (fails) break;
        }
        cout << "  n=" << n << " evals=" << evals << " min_disj=" << min_d << " fails=" << fails << "\n";
    }
    cout << "=== Targeted Disjoint-QK SA: alpha(D) <= 3 ===\n";
    for (int n : {7, 8, 9, 10, 11, 12, 13, 14}) {
        int evals = 0, min_d = 1e9, fails = 0;
        for (int rep = 0; rep < 150; rep++) {
            Graph g{}; g.n = n;
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++) {
                    if (rng() & 1) { g.out[i] |= (1u << j); g.in[j] |= (1u << i); }
                    else { g.out[j] |= (1u << i); g.in[i] |= (1u << j); }
                }
            for (int t = 0; t < n * 3; t++) {
                int u = rng() % n, v = rng() % n;
                if (u == v || !((g.out[u] >> v) & 1u)) continue;
                g.out[u] &= ~(1u << v); g.in[v] &= ~(1u << u);
                if (!is_sf(g) || has_alpha_gt3(g)) { g.out[u] |= (1u << v); g.in[v] |= (1u << u); }
            }
            if (!is_sf(g)) continue;
            int cur = count_disj_min_qks(g);
            for (int step = 0; step < 250; step++) {
                evals++;
                if (cur < min_d) min_d = cur;
                if (cur == 0) {
                    fails++;
                    cout << "FOUND alpha<=3 0-DISJ n=" << n << " arcs: ";
                    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++)
                        if ((g.out[i] >> j) & 1u) cout << "(" << i << "," << j << ") ";
                    cout << "\n";
                    break;
                }
                Graph ng = g;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                int st = rng() % 4;
                ng.out[u] &= ~(1u << v); ng.in[v] &= ~(1u << u);
                ng.out[v] &= ~(1u << u); ng.in[u] &= ~(1u << v);
                if (st == 1 || st == 3) { ng.out[u] |= (1u << v); ng.in[v] |= (1u << u); }
                if (st == 2 || st == 3) { ng.out[v] |= (1u << u); ng.in[u] |= (1u << v); }
                if (!is_sf(ng) || has_alpha_gt3(ng)) continue;
                int nr = count_disj_min_qks(ng);
                if (nr <= cur || (rng() % 25 == 0)) { g = ng; cur = nr; }
            }
            if (fails) break;
        }
        cout << "  n=" << n << " evals=" << evals << " min_disj=" << min_d << " fails=" << fails << "\n";
    }
    return 0;
}
