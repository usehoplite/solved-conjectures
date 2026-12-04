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

// A = {0..a-1} where X = {0..a/2-1}, Y = {a/2..a-1} are independent sets (so D[A] is bipartite!),
// B = {a..n-1} is arbitrary (can be a clique / tournament / anything!)
void sa_bip_cover(int n, int a_sz, bool allow_digons, int restarts, int steps, int seed) {
    mt19937_64 rng(seed);
    u64 A = (1ULL << a_sz) - 1;
    int half = a_sz / 2;
    auto valid_arc = [&](int u, int v) -> bool {
        if (u == v) return false;
        if (u < half && v < half) return false;
        if (u >= half && u < a_sz && v >= half && v < a_sz) return false;
        return true;
    };
    int best = 1e9;
    Digraph bestD;
    for (int r = 0; r < restarts; ++r) {
        Digraph D(n);
        double p = 0.35 + 0.15 * (r % 2);
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                if (valid_arc(i, j) && (allow_digons || !((D.out[j] >> i) & 1)) && uniform_real_distribution<double>(0,1)(rng) < p)
                    D.add_arc(i, j);
        int cur = count_qks_covering(D, A);
        double temp = 2.0;
        for (int st = 0; st < steps; ++st) {
            int u = rng() % n, v = rng() % n;
            if (!valid_arc(u, v)) continue;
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
                        cout << "!!! REFUTED BIPARTITE-COVER QK at n=" << n << " a=" << a_sz
                             << " digons=" << allow_digons << " !!!\n";
                        cout << "out: "; for (int i = 0; i < n; ++i) cout << bestD.out[i] << (i+1==n?"\n":",");
                        return;
                    }
                }
            }
            temp *= 0.996;
        }
    }
    cout << "SURVIVED BIPARTITE-COVER QK n=" << n << " a=" << a_sz << " digons=" << allow_digons << ": best=" << best << "\n";
}

int main() {
    for (auto [n, a] : vector<pair<int,int>>{{5,2},{6,2},{7,2},{8,4},{10,4},{10,6},{12,6}}) {
        sa_bip_cover(n, a, false, 15, 2000, 100*n + a);
        sa_bip_cover(n, a, true, 10, 1500, 200*n + a);
    }
    return 0;
}
