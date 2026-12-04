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
    mt19937_64 rng(202612044ULL);
    auto rand_real = [&]() { return uniform_real_distribution<double>(0.0, 1.0)(rng); };

    // Try to force a k-cycle (k=4, 5) in the blocker graph:
    // For i in 0..k-1: (i+1)%k -> i in D, and (i+1)%k NOT in N++[{i, v_i}]!
    for (int k : {4, 5}) {
        for (int n : {8, 10, 12, 14}) {
            bool found = false;
            Digraph bestD;
            int best_ok = 0;
            for (int r = 0; r < 40 && !found; ++r) {
                Digraph D; D.init(n);
                // Force (i+1)%k -> i
                for (int i = 0; i < k; ++i) D.add_arc((i + 1) % k, i);
                // Make rest a tournament + random arcs to 0..k-1
                for (int i = k; i < n; ++i)
                    for (int j = i + 1; j < n; ++j)
                        if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                for (int i = 0; i < k; ++i)
                    for (int j = k; j < n; ++j)
                        if (rand_real() < 0.7) { if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i); }
                if (!has_alpha_le_2(D)) {
                    // make all pairs (i<k, j>=k) adjacent
                    for (int i = 0; i < k; ++i)
                        for (int j = k; j < n; ++j)
                            if (!D.has_arc(i, j) && !D.has_arc(j, i)) {
                                if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                            }
                }
                auto eval = [&](const Digraph &G, int &ok_edges) -> double {
                    ok_edges = 0;
                    int b_edges = 0;
                    for (int i = 0; i < k; ++i) {
                        int nxt = (i + 1) % k;
                        if (!G.has_arc(nxt, i) || G.has_arc(i, nxt)) continue;
                        uint32_t npp_i = npp_set(G, 1u << i);
                        if (!((npp_i >> nxt) & 1u)) b_edges++;
                        uint32_t M = G.all_mask & ~((1u << i) | G.out[i] | G.in[i]);
                        uint32_t S = 1u << i;
                        if (M) S |= (1u << max_outdeg_king(G, M));
                        uint32_t npp_S = npp_set(G, S);
                        if (!((npp_S >> nxt) & 1u)) ok_edges++;
                    }
                    return -10.0 * ok_edges - 3.0 * b_edges;
                };
                int cur_ok = 0;
                double curE = eval(D, cur_ok);
                if (cur_ok > best_ok) best_ok = cur_ok;
                if (cur_ok == k) { found = true; bestD = D; break; }
                for (int s = 0; s < 3000; ++s) {
                    double T = 5.0 * pow(0.01, (double)s / 3000);
                    int u = rng() % n, v = rng() % (n - 1); if (v >= u) v++;
                    // Don't break the k-cycle arcs
                    if (u < k && v < k && ((u + 1) % k == v || (v + 1) % k == u)) continue;
                    bool uv = D.has_arc(u, v), vu = D.has_arc(v, u);
                    int mode = rng() % 3;
                    D.del_arc(u, v); D.del_arc(v, u);
                    if (mode == 1) D.add_arc(u, v);
                    else if (mode == 2) D.add_arc(v, u);
                    if (mode == 0 && !has_alpha_le_2(D)) {
                        if (uv) D.add_arc(u, v); if (vu) D.add_arc(v, u);
                        continue;
                    }
                    int nxt_ok = 0;
                    double nxtE = eval(D, nxt_ok);
                    if (nxt_ok > best_ok) best_ok = nxt_ok;
                    if (nxt_ok == k) { found = true; bestD = D; break; }
                    if (nxtE <= curE || rand_real() < exp(-(nxtE - curE) / T)) curE = nxtE;
                    else { D.del_arc(u, v); D.del_arc(v, u); if (uv) D.add_arc(u, v); if (vu) D.add_arc(v, u); }
                }
            }
            cout << "k=" << k << " n=" << n << " best_ok=" << best_ok << "/" << k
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
