#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, inn, undir;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), inn(n_, 0), undir(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        inn[v] |= (1ULL << u);
        undir[u] |= (1ULL << v);
        undir[v] |= (1ULL << u);
    }
};

int count_qks_covering(const Digraph &D, u64 A, int cap = 8000) {
    int n = D.n;
    u64 all_m = (1ULL << n) - 1;
    vector<u64> r2(n, 0), adj(n, 0);
    for (int i = 0; i < n; ++i) {
        u64 r = (1ULL << i) | D.out[i], o = D.out[i];
        while (o) { int j = __builtin_ctzll(o); o &= o - 1; r |= D.out[j]; }
        r2[i] = r; adj[i] = (1ULL << i) | D.undir[i];
    }
    int good = 0, total = 0;
    auto dfs = [&](auto &&self, int v, u64 cur, u64 cov, u64 avail) -> void {
        if (total >= cap || good >= 50) return;
        if (cov == all_m) {
            total++;
            u64 cov1 = cur, t = cur;
            while (t) { int u = __builtin_ctzll(t); t &= t - 1; cov1 |= D.out[u]; }
            if ((cov1 & A) == A) good++;
        }
        if (v >= n) return;
        u64 rem = avail & (~((1ULL << v) - 1));
        if (cov != all_m) {
            u64 mc = cov, t = rem;
            while (t) { int u = __builtin_ctzll(t); t &= t - 1; mc |= r2[u]; }
            if (mc != all_m) return;
        }
        if (!rem) return;
        int u = __builtin_ctzll(rem);
        self(self, u + 1, cur | (1ULL << u), cov | r2[u], avail & ~adj[u]);
        self(self, u + 1, cur, cov, avail & ~(1ULL << u));
    };
    dfs(dfs, 0, 0, 0, all_m);
    if (total >= cap && good == 0) return 50;
    return good;
}

// Force A = {0,1,2,3} to be a fixed directed C4 (0->1->2->3->0), and mutate all arcs touching B = {4..n-1}
void sa_c4_cover(int n, bool allow_digons, int restarts, int steps, int seed) {
    mt19937_64 rng(seed);
    u64 A = 0b1111ULL;
    int best = 1e9;
    Digraph bestD;
    for (int r = 0; r < restarts; ++r) {
        Digraph D(n);
        D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 3); D.add_arc(3, 0);
        double p = 0.3 + 0.2 * (r % 2);
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) {
                if (i == j || (i < 4 && j < 4)) continue;
                if (!allow_digons && ((D.out[j] >> i) & 1)) continue;
                if (uniform_real_distribution<double>(0,1)(rng) < p) D.add_arc(i, j);
            }
        int cur = count_qks_covering(D, A);
        double temp = 2.0;
        for (int st = 0; st < steps; ++st) {
            int u = rng() % n, v = rng() % n;
            if (u == v || (u < 4 && v < 4)) continue;
            Digraph G = D;
            if ((G.out[u] >> v) & 1) {
                G.out[u] &= ~(1ULL << v); G.inn[v] &= ~(1ULL << u);
                if (!((G.out[v] >> u) & 1)) { G.undir[u] &= ~(1ULL << v); G.undir[v] &= ~(1ULL << u); }
            } else {
                if (!allow_digons && ((G.out[v] >> u) & 1)) { G.out[v] &= ~(1ULL << u); G.inn[u] &= ~(1ULL << v); }
                G.add_arc(u, v);
            }
            int nxt = count_qks_covering(G, A);
            if (nxt <= cur || uniform_real_distribution<double>(0,1)(rng) < exp(-(nxt - cur) / temp)) {
                D = G; cur = nxt;
                if (cur < best) {
                    best = cur; bestD = D;
                    if (best == 0) {
                        cout << "!!! REFUTED C4-COVER QK at n=" << n << " digons=" << allow_digons << " !!!\n";
                        cout << "out: "; for (int i = 0; i < n; ++i) cout << bestD.out[i] << (i+1==n?"\n":",");
                        return;
                    }
                }
            }
            temp *= 0.996;
        }
    }
    cout << "SURVIVED C4-COVER QK n=" << n << " digons=" << allow_digons << ": best=" << best << "\n";
}

int main() {
    for (int n : {5, 6, 7, 8, 9, 10}) {
        sa_c4_cover(n, false, 20, 2000, 1000 + n);
        sa_c4_cover(n, true, 15, 1500, 2000 + n);
    }
    return 0;
}
