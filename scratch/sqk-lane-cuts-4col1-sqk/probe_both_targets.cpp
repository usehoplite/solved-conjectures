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
    void min_qk_types(int v, int& min0, int& min1, int& min2c, int& min2h) const {
        min0 = min1 = min2c = min2h = 99;
        uint32_t full = (1u << n) - 1u;
        function<void(int, uint32_t, uint32_t, int)> dfs = [&](int idx, uint32_t mask, uint32_t avail, int sz) {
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
    mt19937 rng(2026);

    // PART 1: Exhaustive check of Goal A (avoid v) and Goal B (v in N^+[Q]) on ALL sf digraphs of order m=3,4
    // (both sink and non-sink v!)
    cout << "=== PART 1: Exhaustive m=3,4 (all sf digraphs, digons allowed) ===\n";
    for (int m = 3; m <= 4; m++) {
        int arcs = m * (m - 1);
        int sf_cnt = 0, failA_ns = 0, failB_ns = 0, failA_sink = 0, failB_sink = 0;
        for (uint32_t mask = 0; mask < (1u << arcs); mask++) {
            Digraph H(m);
            int bit = 0;
            for (int i = 0; i < m; i++)
                for (int j = 0; j < m; j++)
                    if (i != j) {
                        if (mask & (1u << bit)) H.add_arc(i, j);
                        bit++;
                    }
            if (!H.is_source_free()) continue;
            sf_cnt++;
            int lim = m / 2;
            int m0, m1, m2c, m2h;
            H.min_qk_types(0, m0, m1, m2c, m2h);
            bool is_sink = (H.out[0] == 0);
            bool okA = (min({m1, m2c, m2h}) <= lim);
            bool okB = (min(m0, m1) <= lim);
            if (is_sink) {
                if (!okA) failA_sink++;
                if (!okB) failB_sink++;
            } else {
                if (!okA) failA_ns++;
                if (!okB) failB_ns++;
            }
        }
        cout << "m=" << m << " sf=" << sf_cnt
             << " non-sink(failA=" << failA_ns << ", failB=" << failB_ns << ")"
             << " sink(failA=" << failA_sink << ", failB=" << failB_sink << ")\n";
    }

    // PART 2: Targeted SA for Goal B on SINKS (d+(0)==0) AND NON-SINKS (d+(0)>=1) for m=5..15
    // Especially sparse graphs (p=0.1..0.25) and bipartite/3-colorable graphs!
    cout << "\n=== PART 2: Targeted SA for Goal A & Goal B (non-sinks & sinks, m=5..15) ===\n";
    for (int mode = 0; mode < 3; mode++) {
        // mode 0: Goal A non-sink, mode 1: Goal B non-sink, mode 2: Goal B sink
        const char* names[3] = {"Goal A (non-sink)", "Goal B (non-sink)", "Goal B (sink)"};
        bool found = false;
        for (int m = 5; m <= 15 && !found; m++) {
            int lim = m / 2;
            for (int restart = 0; restart < 150 && !found; restart++) {
                Digraph H(m);
                if (mode == 2) {
                    // 0 is a sink; make 1..m-1 source-free and add arc 1->0
                    for (int i = 1; i < m; i++) H.add_arc(i, 1 + (i % (m - 1)));
                    H.add_arc(1, 0);
                    for (int i = 1; i < m; i++)
                        for (int j = 0; j < m; j++)
                            if (i != j && (rng() % 100) < 15) H.add_arc(i, j);
                } else {
                    for (int i = 0; i < m; i++) H.add_arc(i, (i+1)%m);
                    int p = (restart % 3 == 0) ? 10 : ((restart % 3 == 1) ? 20 : 35);
                    for (int i = 0; i < m; i++)
                        for (int j = 0; j < m; j++)
                            if (i != j && (rng() % 100) < p) H.add_arc(i, j);
                }
                auto eval = [&](const Digraph& G) -> int {
                    if (!G.is_source_free()) return -1000;
                    if (mode == 2 && G.out[0] != 0) return -1000;
                    if (mode != 2 && G.out[0] == 0) return -1000;
                    int m0, m1, m2c, m2h;
                    G.min_qk_types(0, m0, m1, m2c, m2h);
                    if (mode == 0) return (min({m1, m2c, m2h}) - lim) * 10;
                    return (min(m0, m1) - lim) * 10;
                };
                int cur = eval(H);
                for (int step = 0; step < 400; step++) {
                    int u = rng() % m, v = rng() % m;
                    if (u == v) continue;
                    if (mode == 2 && u == 0) continue;
                    H.toggle_arc(u, v);
                    int nxt = eval(H);
                    if (nxt >= cur || (rng() % 1000) < 40) {
                        cur = nxt;
                        if (nxt > 0) {
                            int m0, m1, m2c, m2h;
                            H.min_qk_types(0, m0, m1, m2c, m2h);
                            cout << "HIT " << names[mode] << "! m=" << m << " lim=" << lim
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
        if (!found) cout << names[mode] << ": 0 hits for m=5..15\n";
    }
    return 0;
}
