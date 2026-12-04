#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, inn, undir;
    vector<int> col;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), inn(n_, 0), undir(n_, 0), col(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        inn[v] |= (1ULL << u);
        undir[u] |= (1ULL << v);
        undir[v] |= (1ULL << u);
    }
};

int count_qks_covering_mask(const Digraph &D, u64 target, int cap = 5000) {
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
            if ((cov1 & target) == target) good++;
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

void sa_fixed_pair(int k_col, int n, int restarts, int steps, int seed) {
    mt19937_64 rng(seed);
    int best = 1e9;
    Digraph bestD;
    for (int r = 0; r < restarts; ++r) {
        Digraph D(n);
        for (int i = 0; i < n; ++i) D.col[i] = i % k_col;
        u64 target = 0;
        for (int i = 0; i < n; ++i) if (D.col[i] <= 1) target |= (1ULL << i);
        double p = 0.35;
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                if (D.col[i] != D.col[j] && !((D.out[j] >> i) & 1) && uniform_real_distribution<double>(0,1)(rng) < p)
                    D.add_arc(i, j);
        int cur = count_qks_covering_mask(D, target);
        double temp = 2.0;
        for (int st = 0; st < steps; ++st) {
            int u = rng() % n, v = rng() % n;
            if (D.col[u] == D.col[v]) continue;
            Digraph G = D;
            if ((G.out[u] >> v) & 1) {
                G.out[u] &= ~(1ULL << v); G.inn[v] &= ~(1ULL << u);
                G.undir[u] &= ~(1ULL << v); G.undir[v] &= ~(1ULL << u);
            } else {
                if ((G.out[v] >> u) & 1) { G.out[v] &= ~(1ULL << u); G.inn[u] &= ~(1ULL << v); }
                G.add_arc(u, v);
            }
            int nxt = count_qks_covering_mask(G, target);
            if (nxt <= cur || uniform_real_distribution<double>(0,1)(rng) < exp(-(nxt - cur) / temp)) {
                D = G; cur = nxt;
                if (cur < best) {
                    best = cur; bestD = D;
                    if (best == 0) {
                        cout << "REFUTED fixed-pair (C0 U C1 <= N^+[Q]) in " << k_col << "-col at n=" << n << "!\n";
                        cout << "col: "; for (int i = 0; i < n; ++i) cout << bestD.col[i] << (i+1==n?"\n":",");
                        cout << "out: "; for (int i = 0; i < n; ++i) cout << bestD.out[i] << (i+1==n?"\n":",");
                        return;
                    }
                }
            }
            temp *= 0.996;
        }
    }
    cout << "SURVIVED fixed-pair " << k_col << "-col n=" << n << ": best=" << best << "\n";
}

int main() {
    for (int k : {3, 4, 5}) {
        for (int n : {6, 8, 10}) {
            sa_fixed_pair(k, n, 12, 1500, 5000*k + n);
        }
    }
    return 0;
}
