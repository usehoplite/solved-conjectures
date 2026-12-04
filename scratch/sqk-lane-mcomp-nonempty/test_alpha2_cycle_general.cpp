#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[32], in[32], all_mask;
    void init(int N) {
        n = N; all_mask = (1u << N) - 1u;
        for (int i = 0; i < N; ++i) out[i] = in[i] = 0;
    }
    inline void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    inline void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    inline bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
};

inline uint32_t npp_set(const Digraph &D, uint32_t S) {
    uint32_t r = S, o1 = 0, x = S;
    while (x) { int v = __builtin_ctz(x); x &= x - 1; o1 |= D.out[v]; }
    r |= o1;
    while (o1) { int v = __builtin_ctz(o1); o1 &= o1 - 1; r |= D.out[v]; }
    return r;
}

bool has_alpha_le_2(const Digraph &D) {
    uint32_t nonadj[32];
    for (int i = 0; i < D.n; ++i) nonadj[i] = D.all_mask & ~((1u << i) | D.out[i] | D.in[i]);
    for (int i = 0; i < D.n; ++i) {
        uint32_t m = nonadj[i] & ~((1u << (i + 1)) - 1u);
        while (m) {
            int j = __builtin_ctz(m); m &= m - 1;
            if (nonadj[i] & nonadj[j] & ~((1u << (j + 1)) - 1u)) return false;
        }
    }
    return true;
}

int max_outdeg_king(const Digraph &D, uint32_t sub) {
    int best_v = -1, best_d = -1;
    uint32_t t = sub;
    while (t) {
        int v = __builtin_ctz(t); t &= t - 1;
        int d = __builtin_popcount(D.out[v] & sub);
        if (d > best_d) { best_d = d; best_v = v; }
    }
    return best_v;
}

int main() {
    mt19937_64 rng(202612046ULL);
    auto rand_real = [&]() { return uniform_real_distribution<double>(0.0, 1.0)(rng); };

    // Test 1: Free-form SA trying to create ANY cycle in the Canonical blocker graph on alpha(D)<=2
    // Start from co-bipartite (two cliques of size n/2) and allow non-edges anywhere while preserving alpha<=2!
    // Energy rewards: longest path / strongly connected pairs / 4-cycle progress
    for (int dig = 0; dig <= 1; ++dig) {
        for (int n : {8, 10, 12, 14, 16}) {
            bool found = false;
            Digraph bestD;
            int max_edges = 0, max_path = 0;
            for (int r = 0; r < 30 && !found; ++r) {
                Digraph D; D.init(n);
                int split = n / 2;
                for (int i = 0; i < n; ++i)
                    for (int j = i + 1; j < n; ++j) {
                        bool same = (i < split) == (j < split);
                        if (same || rand_real() < 0.45) {
                            if (dig && rand_real() < 0.2) { D.add_arc(i, j); D.add_arc(j, i); }
                            else if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                        }
                    }
                auto eval = [&](const Digraph &G, bool &cyc, int &ecnt, int &lpath) -> double {
                    uint32_t adj_b[32];
                    ecnt = 0;
                    for (int u = 0; u < G.n; ++u) {
                        uint32_t M = G.all_mask & ~((1u << u) | G.out[u] | G.in[u]);
                        uint32_t S = 1u << u;
                        if (M) S |= (1u << max_outdeg_king(G, M));
                        adj_b[u] = G.all_mask & ~npp_set(G, S);
                        ecnt += __builtin_popcount(adj_b[u]);
                    }
                    // Compute reachability & longest path
                    uint32_t reach[32]; memcpy(reach, adj_b, sizeof(adj_b));
                    for (int k = 0; k < G.n; ++k)
                        for (int u = 0; u < G.n; ++u)
                            if ((reach[u] >> k) & 1u) reach[u] |= reach[k];
                    cyc = false;
                    int rpairs = 0;
                    for (int u = 0; u < G.n; ++u) {
                        if ((reach[u] >> u) & 1u) cyc = true;
                        rpairs += __builtin_popcount(reach[u]);
                    }
                    // Longest path if acyclic (DP)
                    lpath = 0;
                    if (!cyc) {
                        int dp[32] = {0};
                        for (int iter = 0; iter < G.n; ++iter)
                            for (int u = 0; u < G.n; ++u) {
                                uint32_t m = adj_b[u];
                                while (m) {
                                    int v = __builtin_ctz(m); m &= m - 1;
                                    if (dp[u] < dp[v] + 1) dp[u] = dp[v] + 1;
                                }
                            }
                        for (int u = 0; u < G.n; ++u) lpath = max(lpath, dp[u]);
                    }
                    return cyc ? -10000.0 : (-20.0 * lpath - 3.0 * rpairs - 1.0 * ecnt);
                };
                bool cyc = false; int ec = 0, lp = 0;
                double curE = eval(D, cyc, ec, lp);
                max_edges = max(max_edges, ec); max_path = max(max_path, lp);
                if (cyc) { found = true; bestD = D; break; }
                for (int s = 0; s < 3000; ++s) {
                    double T = 15.0 * pow(0.01, (double)s / 3000);
                    int u = rng() % n, v = rng() % (n - 1); if (v >= u) v++;
                    bool uv = D.has_arc(u, v), vu = D.has_arc(v, u);
                    int mode = dig ? (rng() % 4) : (rng() % 3);
                    D.del_arc(u, v); D.del_arc(v, u);
                    if (mode == 1) D.add_arc(u, v);
                    else if (mode == 2) D.add_arc(v, u);
                    else if (mode == 3) { D.add_arc(u, v); D.add_arc(v, u); }
                    if (mode == 0 && !has_alpha_le_2(D)) {
                        if (uv) D.add_arc(u, v); if (vu) D.add_arc(v, u);
                        continue;
                    }
                    bool c2 = false; int e2 = 0, l2 = 0;
                    double nxtE = eval(D, c2, e2, l2);
                    max_edges = max(max_edges, e2); max_path = max(max_path, l2);
                    if (c2) { found = true; bestD = D; break; }
                    if (nxtE <= curE || rand_real() < exp(-(nxtE - curE) / T)) curE = nxtE;
                    else { D.del_arc(u, v); D.del_arc(v, u); if (uv) D.add_arc(u, v); if (vu) D.add_arc(v, u); }
                }
            }
            cout << (dig ? "[dig] " : "[ori] ") << "alpha<=2 n=" << setw(2) << n
                 << " max_edges=" << setw(2) << max_edges << " max_path=" << max_path
                 << (found ? " FOUND CYCLE!" : " NO CYCLE") << "\n";
            if (found) {
                cout << "  adj=[";
                for (int i = 0; i < n; ++i) { if (i) cout << ","; cout << bestD.out[i]; }
                cout << "]\n";
            }
        }
    }
    return 0;
}
