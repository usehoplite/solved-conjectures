#include <bits/stdc++.h>
using namespace std;

// Check Delta^- <= 3 non-2-acyclic oriented digraphs at n=7, n=8,
// and probe n=9 oriented SC Delta^- <= 3 digraphs (both extensions of n=7/8 cores and 9-vertex-critical).

static inline bool is_acyclic_mask(int n, const uint16_t out_adj[9], int mask) {
    int rem = mask;
    while (rem) {
        int found = 0, m = rem;
        while (m) {
            int v = __builtin_ctz(m);
            m &= m - 1;
            if ((out_adj[v] & rem) == 0) found |= (1 << v);
        }
        if (!found) return false;
        rem ^= found;
    }
    return true;
}

static inline bool is_2_acyclic(int n, const uint16_t out_adj[9]) {
    int full = (1 << n) - 1;
    int half = 1 << (n - 1);
    for (int sub = 0; sub < half; ++sub) {
        int A = (sub << 1) | 1;
        int B = full ^ A;
        if (is_acyclic_mask(n, out_adj, A) && is_acyclic_mask(n, out_adj, B)) return true;
    }
    return false;
}

static inline bool is_strongly_connected(int n, const uint16_t out_adj[9]) {
    int full = (1 << n) - 1;
    // BFS from 0 forward
    int vis = 1, q = 1;
    while (q) {
        int u = __builtin_ctz(q); q &= q - 1;
        int nxt = out_adj[u] & ~vis;
        vis |= nxt; q |= nxt;
    }
    if (vis != full) return false;
    // BFS from 0 backward
    uint16_t in_adj[9] = {0};
    for (int u = 0; u < n; ++u) {
        int m = out_adj[u];
        while (m) { int v = __builtin_ctz(m); m &= m - 1; in_adj[v] |= (1u << u); }
    }
    vis = 1; q = 1;
    while (q) {
        int u = __builtin_ctz(q); q &= q - 1;
        int nxt = in_adj[u] & ~vis;
        vis |= nxt; q |= nxt;
    }
    return vis == full;
}

static inline bool has_2_cover(int n, const uint16_t out_adj[9]) {
    int full = (1 << n) - 1;
    vector<pair<uint16_t, uint16_t>> qks;
    for (int mask = 1; mask <= full; ++mask) {
        uint16_t nplus = 0;
        bool ok = true;
        int m = mask;
        while (m) {
            int u = __builtin_ctz(m); m &= m - 1;
            if (out_adj[u] & mask) { ok = false; break; }
            nplus |= out_adj[u];
        }
        if (!ok) continue;
        uint16_t nc = mask | nplus;
        uint16_t npp = nc;
        m = nplus;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; npp |= out_adj[u]; }
        if (npp == full) qks.push_back({(uint16_t)mask, nc});
    }
    for (size_t i = 0; i < qks.size(); ++i) {
        for (size_t j = i + 1; j < qks.size(); ++j) {
            if ((qks[i].first & qks[j].first) == 0 && ((qks[i].second | qks[j].second) == full))
                return true;
        }
    }
    return false;
}

int main() {
    // 1. Sample random oriented SC Delta^- <= 3 digraphs on n=9 (specifically 3-in-regular and general Delta^-<=3)
    //    and also search via SA for non-2-acyclic & non-2-Cover n=9 oriented SC Delta^-<=3 digraphs!
    mt19937 rng(42);
    int n = 9;
    int total_sc = 0, total_non2 = 0, total_non2cov = 0;
    vector<array<uint16_t, 9>> non2cov_examples;

    for (int trial = 0; trial < 200000; ++trial) {
        uint16_t out_adj[9] = {0};
        // Build random oriented digraph with d^-(v) = 3 for all v (3-in-regular oriented)
        // Wait: to orient without digons, pick 3 distinct in-neighbors per vertex greedily with retry
        int in_deg[9] = {0};
        bool ok = true;
        // Start from random tournament? No: a 9-vertex tournament has 36 arcs, 3-in-reg has 27 arcs!
        // Pick 27 arcs from K_9 by choosing 3 in-neighbors per vertex without digons:
        vector<pair<int,int>> pairs;
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                pairs.push_back({i, j});
        shuffle(pairs.begin(), pairs.end(), rng);
        for (auto [u, v] : pairs) {
            if (rng() & 1) swap(u, v);
            if (in_deg[v] < 3) {
                out_adj[u] |= (1u << v);
                in_deg[v]++;
            } else if (in_deg[u] < 3) {
                out_adj[v] |= (1u << u);
                in_deg[u]++;
            }
        }
        if (!is_strongly_connected(n, out_adj)) continue;
        total_sc++;
        if (!is_2_acyclic(n, out_adj)) {
            total_non2++;
            if (!has_2_cover(n, out_adj)) {
                total_non2cov++;
                if (non2cov_examples.size() < 10) {
                    array<uint16_t, 9> arr;
                    for (int i = 0; i < 9; ++i) arr[i] = out_adj[i];
                    non2cov_examples.push_back(arr);
                }
            }
        }
    }
    cout << "[Random n=9 oriented SC Delta^-<=3] sc=" << total_sc
         << " non2acyc=" << total_non2
         << " non2cov=" << total_non2cov << "\n";
    for (size_t i = 0; i < non2cov_examples.size(); ++i) {
        cout << "  NON2COV[" << i << "]: [";
        for (int u = 0; u < 9; ++u) cout << (u ? "," : "") << non2cov_examples[i][u];
        cout << "]\n";
    }
    return 0;
}
