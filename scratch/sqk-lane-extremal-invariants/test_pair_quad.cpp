#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <unordered_set>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    uint64_t out[64], in[64], adj[64], reach2[64], in2[64], all_mask;
    void init(int n_) {
        n = n_;
        all_mask = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
        for (int i = 0; i < n; ++i) out[i] = in[i] = adj[i] = 0;
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v); in[v] |= (1ULL << u);
        adj[u] |= (1ULL << v); adj[v] |= (1ULL << u);
    }
    void precompute() {
        for (int i = 0; i < n; ++i) {
            uint64_t r = (1ULL << i) | out[i];
            uint64_t m = out[i];
            while (m) { int u = __builtin_ctzll(m); m &= m - 1; r |= out[u]; }
            reach2[i] = r;
        }
        for (int i = 0; i < n; ++i) in2[i] = 0;
        for (int i = 0; i < n; ++i) {
            uint64_t m = reach2[i];
            while (m) { int v = __builtin_ctzll(m); m &= m - 1; in2[v] |= (1ULL << i); }
        }
    }
};

struct QKCovs {
    const Digraph& D;
    vector<uint64_t> covs;
    unordered_set<uint64_t> seen;
    QKCovs(const Digraph& d) : D(d) {}
    void extend(uint64_t cov1, uint64_t P, uint64_t X) {
        if (P == 0 && X == 0) {
            if (seen.insert(cov1).second) covs.push_back(cov1);
            return;
        }
        if (P == 0) return;
        uint64_t PX = P | X;
        int pivot = -1, best = -1;
        uint64_t tmp = PX;
        while (tmp) {
            int u = __builtin_ctzll(tmp); tmp &= tmp - 1;
            int cnt = __builtin_popcountll(P & ~D.adj[u] & ~(1ULL << u));
            if (cnt > best) { best = cnt; pivot = u; }
        }
        uint64_t cands = P & (D.adj[pivot] | (1ULL << pivot));
        while (cands) {
            int v = __builtin_ctzll(cands); cands &= cands - 1;
            uint64_t vb = 1ULL << v;
            uint64_t na = ~D.adj[v] & ~vb;
            extend(cov1 | vb | D.out[v], P & na, X & na);
            P &= ~vb; X |= vb;
        }
    }
    void dfs(uint64_t cov1, uint64_t cov2, uint64_t P, uint64_t X) {
        if (cov2 == D.all_mask) { extend(cov1, P, X); return; }
        uint64_t rem = D.all_mask & ~cov2;
        int best_deg = 1000; uint64_t best_c = 0;
        while (rem) {
            int v = __builtin_ctzll(rem); rem &= rem - 1;
            uint64_t c = P & D.in2[v];
            if (c == 0) return;
            int d = __builtin_popcountll(c);
            if (d < best_deg) { best_deg = d; best_c = c; if (d == 1) break; }
        }
        while (best_c) {
            int u = __builtin_ctzll(best_c); best_c &= best_c - 1;
            uint64_t ub = 1ULL << u;
            uint64_t na = ~D.adj[u] & ~ub;
            dfs(cov1 | ub | D.out[u], cov2 | D.reach2[u], P & na, X & na);
            P &= ~ub; X |= ub;
        }
    }
    void run() {
        uint64_t c1 = 0, c2 = 0, P0 = D.all_mask;
        for (int v = 0; v < D.n; ++v) {
            if (D.in[v] == 0) {
                uint64_t b = 1ULL << v;
                c1 |= b | D.out[v]; c2 |= D.reach2[v];
                P0 &= (~D.adj[v] & ~b);
            }
        }
        dfs(c1, c2, P0, 0);
    }
};

int count_missing_pairs(const Digraph& D, const vector<uint64_t>& covs, pair<int,int>* first_miss = nullptr) {
    int miss = 0;
    for (int u = 0; u < D.n; ++u) {
        for (int v = u + 1; v < D.n; ++v) {
            uint64_t pm = (1ULL << u) | (1ULL << v);
            bool ok = false;
            for (uint64_t c : covs) if ((c & pm) == pm) { ok = true; break; }
            if (!ok) {
                if (miss == 0 && first_miss) *first_miss = {u, v};
                miss++;
            }
        }
    }
    return miss;
}

int main() {
    // 1. Exhaustive n=5 oriented graphs for Pair-Coverage
    {
        int n = 5;
        vector<pair<int,int>> pairs;
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                pairs.push_back({u, v});
        int E = (int)pairs.size();
        uint64_t total = 1; for (int i = 0; i < E; ++i) total *= 3;
        int fails = 0;
        for (uint64_t code = 0; code < total; ++code) {
            Digraph D; D.init(n);
            uint64_t c = code;
            for (int i = 0; i < E; ++i) {
                int s = c % 3; c /= 3;
                if (s == 1) D.add_arc(pairs[i].first, pairs[i].second);
                else if (s == 2) D.add_arc(pairs[i].second, pairs[i].first);
            }
            D.precompute();
            QKCovs qc(D); qc.run();
            pair<int,int> mp;
            if (count_missing_pairs(D, qc.covs, &mp) > 0) {
                fails++;
                if (fails == 1) {
                    printf("N=5 PAIR-COVERAGE COUNTEREXAMPLE! pair=(%d,%d) arcs=", mp.first, mp.second);
                    for (int u = 0; u < n; ++u)
                        for (int v = 0; v < n; ++v)
                            if ((D.out[u] >> v) & 1ULL) printf("%d->%d,", u, v);
                    printf("\n");
                }
            }
        }
        printf("EXHAUSTIVE n=5 oriented Pair-Coverage fails: %d / %llu\n", fails, (unsigned long long)total);
    }

    // 2. Random search on n=6, 7, 8, 9, 10 (50,000 graphs total) for Pair-Coverage
    uint64_t seed = 987654321ULL;
    auto rng = [&]() -> uint64_t { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; return seed; };
    for (int n : {6, 7, 8, 9, 10}) {
        int fails = 0;
        int trials = (n <= 8) ? 10000 : 3000;
        for (int t = 0; t < trials; ++t) {
            Digraph D; D.init(n);
            int density = 20 + (rng() % 70); // 20% to 89%
            bool allow_digon = (t % 3 == 0);
            if (allow_digon) {
                for (int u = 0; u < n; ++u)
                    for (int v = 0; v < n; ++v)
                        if (u != v && (int)(rng() % 100) < density / 2) D.add_arc(u, v);
            } else {
                for (int u = 0; u < n; ++u)
                    for (int v = u + 1; v < n; ++v)
                        if ((int)(rng() % 100) < density) {
                            if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                        }
            }
            D.precompute();
            QKCovs qc(D); qc.run();
            pair<int,int> mp;
            if (count_missing_pairs(D, qc.covs, &mp) > 0) {
                fails++;
                if (fails == 1) {
                    printf("N=%d PAIR-COVERAGE COUNTEREXAMPLE! pair=(%d,%d) arcs=", n, mp.first, mp.second);
                    for (int u = 0; u < n; ++u)
                        for (int v = 0; v < n; ++v)
                            if ((D.out[u] >> v) & 1ULL) printf("%d->%d,", u, v);
                    printf("\n");
                }
            }
        }
        printf("RANDOM n=%2d Pair-Coverage fails: %d / %d\n", n, fails, trials);
    }
    return 0;
}
