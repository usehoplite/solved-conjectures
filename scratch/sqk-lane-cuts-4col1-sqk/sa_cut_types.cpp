#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in, adj;
    Digraph(int n=0) : n(n), out(n,0), in(n,0), adj(n,0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
        adj[u] |= (1u << v);
        adj[v] |= (1u << u);
    }
    void toggle_arc(int u, int v) {
        if (u == v) return;
        out[u] ^= (1u << v);
        in[v] ^= (1u << u);
        if ((out[u] & (1u << v)) || (out[v] & (1u << u))) {
            adj[u] |= (1u << v);
            adj[v] |= (1u << u);
        } else {
            adj[u] &= ~(1u << v);
            adj[v] &= ~(1u << u);
        }
    }
    bool is_source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    // Min QK size of each type for vertex v=0:
    // min0: v in Q
    // min1: v in N^+(Q), v not in Q
    // min2_clean: v at dist 2, Q cap N^+(v) == 0
    // min2_hit: v at dist 2, Q cap N^+(v) != 0
    void min_qk_types(int v, int& min0, int& min1, int& min2c, int& min2h) const {
        min0 = min1 = min2c = min2h = 99;
        uint32_t full = (1u << n) - 1u;
        function<void(int, uint32_t, uint32_t, int)> dfs = [&](int idx, uint32_t mask, uint32_t avail, int sz) {
            // Prune if sz >= max of all 4 mins? Only if all found
            int worst = max({min0, min1, min2c, min2h});
            if (sz >= worst) return;
            uint32_t dom1 = mask;
            for (int i = 0; i < n; i++) if (mask & (1u << i)) dom1 |= out[i];
            uint32_t dom2 = dom1;
            for (int i = 0; i < n; i++) if (dom1 & (1u << i)) dom2 |= out[i];
            if (dom2 == full) {
                if (mask & (1u << v)) min0 = min(min0, sz);
                else if (mask & in[v]) min1 = min(min1, sz);
                else if (mask & out[v]) min2h = min(min2h, sz);
                else min2c = min(min2c, sz);
                return;
            }
            for (int i = idx; i < n; i++) {
                if (avail & (1u << i))
                    dfs(i + 1, mask | (1u << i), avail & ~adj[i] & ~(1u << i), sz + 1);
            }
        };
        dfs(0, 0, full, 0);
    }
};

int main() {
    mt19937 rng(777);
    // Goal A: Find sf digraph H of order m with v=0 (d+(0)>=1) where min1 > m/2 AND min2c > m/2 AND min2h > m/2 (only Type 0!)
    // Goal B: Find sf digraph H of order m with v=0 (d+(0)>=1) where min0 > m/2 AND min1 > m/2 (only Type 2!)
    // Goal C: Find sf digraph H of order m with v=0 (d+(0)>=1) where min0 > m/2 AND min1 > m/2 AND min2c > m/2 (only Type 2 hit!)
    for (int goal = 0; goal < 2; goal++) {
        cout << (goal == 0 ? "=== SA Goal A: Force ONLY Type 0 (every small QK contains v) ===\n"
                           : "=== SA Goal B: Force ONLY Type 2 (no small QK has v in N^+[Q]) ===\n");
        bool found = false;
        for (int m = 5; m <= 13 && !found; m++) {
            int lim = m / 2;
            for (int restart = 0; restart < 120 && !found; restart++) {
                Digraph H(m);
                // Start with cycle 0->1->...->m-1->0
                for (int i = 0; i < m; i++) H.add_arc(i, (i+1)%m);
                for (int i = 0; i < m; i++)
                    for (int j = 0; j < m; j++)
                        if (i != j && (rng() % 100) < 25) H.add_arc(i, j);
                auto eval = [&](const Digraph& G) -> int {
                    if (!G.is_source_free() || G.out[0] == 0) return -1000;
                    int m0, m1, m2c, m2h;
                    G.min_qk_types(0, m0, m1, m2c, m2h);
                    if (goal == 0) {
                        int best_avoid = min({m1, m2c, m2h});
                        return (best_avoid - lim) * 10 - (m0 - 1);
                    } else {
                        int best_1cov = min(m0, m1);
                        return (best_1cov - lim) * 10 - (min(m2c, m2h) - 1);
                    }
                };
                int cur = eval(H);
                for (int step = 0; step < 300; step++) {
                    int u = rng() % m, v = rng() % m;
                    if (u == v) continue;
                    H.toggle_arc(u, v);
                    int nxt = eval(H);
                    if (nxt >= cur || (rng() % 1000) < 50) {
                        cur = nxt;
                        if (!H.is_source_free() || H.out[0] == 0) continue;
                        int m0, m1, m2c, m2h;
                        H.min_qk_types(0, m0, m1, m2c, m2h);
                        bool hit = (goal == 0) ? (min({m1, m2c, m2h}) > lim) : (min(m0, m1) > lim);
                        if (hit) {
                            cout << "HIT! m=" << m << " lim=" << lim
                                 << " m0=" << m0 << " m1=" << m1 << " m2c=" << m2c << " m2h=" << m2h << "\n";
                            cout << "  Arcs:";
                            for (int i = 0; i < m; i++)
                                for (int j = 0; j < m; j++)
                                    if (H.out[i] & (1u << j)) cout << " " << i << "->" << j;
                            cout << "\n";
                            found = true;
                            break;
                        }
                    } else {
                        H.toggle_arc(u, v);
                    }
                }
            }
        }
        if (!found) cout << "  No hit found for m=5..13!\n";
    }
    return 0;
}
