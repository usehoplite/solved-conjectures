#include <bits/stdc++.h>
using namespace std;

// Test Strong P(D) and 2-Disjoint-QKs on:
// (A) Source-free Delta^+(D) <= 3 digraphs (oriented & digons, sink-free & with sinks)
// (B) Source-free alpha(D) <= 3 digraphs (oriented & digons, sink-free & with sinks)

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
                uint32_t m3 = (full & ~adj[a] & ~adj[b] & ~adj[c]) >> (c + 1);
                if (m3) return true;
            }
        }
    }
    return false;
}

struct QKInfo {
    uint32_t mask;
    uint32_t r1;
};

pair<int, int> count_disj_and_strongP(const Graph& g, int max_qks = 4000) {
    int n = g.n;
    uint32_t full = (1u << n) - 1;
    uint32_t adj[20];
    for (int i = 0; i < n; i++) adj[i] = g.out[i] | g.in[i] | (1u << i);

    vector<QKInfo> qks;
    qks.reserve(256);

    function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forbid, uint32_t r1) {
        if ((int)qks.size() >= max_qks) return;
        uint32_t r2 = r1;
        uint32_t tmp = r1;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            r2 |= g.out[u];
        }
        if (r2 == full) {
            qks.push_back({cur, r1});
        }
        for (int v = idx; v < n; v++) {
            if ((forbid >> v) & 1u) continue;
            dfs(v + 1, cur | (1u << v), forbid | adj[v], r1 | (1u << v) | g.out[v]);
            if ((int)qks.size() >= max_qks) return;
        }
    };
    dfs(0, 0, 0, 0);

    int disj = 0, sp = 0;
    int m = (int)qks.size();
    for (int i = 0; i < m; i++) {
        for (int j = i + 1; j < m; j++) {
            if ((qks[i].mask & qks[j].mask) == 0) {
                disj++;
                if ((qks[i].r1 | qks[j].r1) == full) sp++;
            }
        }
    }
    return {disj, sp};
}

void print_graph(const string& tag, const Graph& g, pair<int,int> res) {
    cout << "FOUND " << tag << " n=" << g.n << " disj=" << res.first << " strongP=" << res.second << "\n  arcs: ";
    for (int i = 0; i < g.n; i++)
        for (int j = 0; j < g.n; j++)
            if ((g.out[i] >> j) & 1u) cout << "(" << i << "," << j << ") ";
    cout << "\n";
}

int main() {
    mt19937_64 rng(1712026ULL);

    cout << "=== Part A: Source-free Delta^+(D) <= 3 ===\n";
    for (int n : {7, 8, 9, 10, 11, 12, 13, 14}) {
        int evals = 0, fail_disj = 0, fail_sp = 0;
        int min_disj = 1e9, min_sp = 1e9;

        for (int rep = 0; rep < 300; rep++) {
            Graph g{}; g.n = n;
            for (int i = 0; i < n; i++) {
                int j = (i + 1) % n;
                g.out[i] |= (1u << j); g.in[j] |= (1u << i);
            }
            for (int i = 0; i < n; i++) {
                int target = rng() % 4;
                while (__builtin_popcount(g.out[i]) < target) {
                    int j = rng() % n;
                    if (j == i || ((g.out[i] >> j) & 1u)) continue;
                    g.out[i] |= (1u << j); g.in[j] |= (1u << i);
                }
            }
            auto cur = count_disj_and_strongP(g);
            for (int step = 0; step < 250; step++) {
                evals++;
                if (cur.first < min_disj) min_disj = cur.first;
                if (cur.second < min_sp) min_sp = cur.second;
                if (cur.first == 0) { fail_disj++; print_graph("D+<=3 NO-DISJ", g, cur); break; }
                if (cur.second == 0) { fail_sp++; if (fail_sp <= 2) print_graph("D+<=3 NO-STRONGP", g, cur); break; }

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
                auto nr = count_disj_and_strongP(ng);
                if (nr.second <= cur.second || (rng() % 20 == 0)) {
                    g = ng; cur = nr;
                }
            }
            if (fail_disj > 0) break;
        }
        cout << "  n=" << n << " evals=" << evals << " min_disj=" << min_disj << " min_sp=" << min_sp
             << " fail_disj=" << fail_disj << " fail_sp=" << fail_sp << "\n";
    }

    cout << "=== Part B: Source-free alpha(D) <= 3 ===\n";
    for (int n : {6, 7, 8, 9, 10, 11, 12}) {
        int evals = 0, fail_disj = 0, fail_sp = 0;
        int min_disj = 1e9, min_sp = 1e9;
        for (int rep = 0; rep < 250; rep++) {
            Graph g{}; g.n = n;
            for (int i = 0; i < n; i++) {
                for (int j = i + 1; j < n; j++) {
                    if (rng() & 1) { g.out[i] |= (1u << j); g.in[j] |= (1u << i); }
                    else { g.out[j] |= (1u << i); g.in[i] |= (1u << j); }
                }
            }
            for (int t = 0; t < n * 3; t++) {
                int u = rng() % n, v = rng() % n;
                if (u == v || !((g.out[u] >> v) & 1u)) continue;
                g.out[u] &= ~(1u << v); g.in[v] &= ~(1u << u);
                if (!is_sf(g) || has_alpha_gt3(g)) { g.out[u] |= (1u << v); g.in[v] |= (1u << u); }
            }
            if (!is_sf(g)) continue;
            auto cur = count_disj_and_strongP(g);
            for (int step = 0; step < 200; step++) {
                evals++;
                if (cur.first < min_disj) min_disj = cur.first;
                if (cur.second < min_sp) min_sp = cur.second;
                if (cur.first == 0) { fail_disj++; print_graph("alpha<=3 NO-DISJ", g, cur); break; }
                if (cur.second == 0) { fail_sp++; if (fail_sp <= 2) print_graph("alpha<=3 NO-STRONGP", g, cur); break; }

                Graph ng = g;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                int st = rng() % 4;
                ng.out[u] &= ~(1u << v); ng.in[v] &= ~(1u << u);
                ng.out[v] &= ~(1u << u); ng.in[u] &= ~(1u << v);
                if (st == 1 || st == 3) { ng.out[u] |= (1u << v); ng.in[v] |= (1u << u); }
                if (st == 2 || st == 3) { ng.out[v] |= (1u << u); ng.in[u] |= (1u << v); }
                if (!is_sf(ng) || has_alpha_gt3(ng)) continue;
                auto nr = count_disj_and_strongP(ng);
                if (nr.second <= cur.second || (rng() % 20 == 0)) {
                    g = ng; cur = nr;
                }
            }
            if (fail_disj > 0) break;
        }
        cout << "  n=" << n << " evals=" << evals << " min_disj=" << min_disj << " min_sp=" << min_sp
             << " fail_disj=" << fail_disj << " fail_sp=" << fail_sp << "\n";
    }
    return 0;
}
