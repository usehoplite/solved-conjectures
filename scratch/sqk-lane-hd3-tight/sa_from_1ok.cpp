#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, inn;
};

bool is_sf(const Digraph &D) {
    for (int i = 0; i < D.n; i++) if (D.inn[i] == 0) return false;
    return true;
}

vector<uint64_t> get_qks(const Digraph &D, int limit = 15000) {
    int n = D.n;
    uint64_t all = (n == 64 ? ~0ULL : ((1ULL << n) - 1));
    vector<uint64_t> r2(n), adj(n);
    for (int i = 0; i < n; i++) {
        uint64_t r = (1ULL << i) | D.out[i], o = D.out[i];
        while (o) { int j = __builtin_ctzll(o); o &= o - 1; r |= D.out[j]; }
        r2[i] = r;
        adj[i] = (1ULL << i) | D.out[i] | D.inn[i];
    }
    vector<uint64_t> qks;
    auto dfs = [&](auto &self, int v, uint64_t cur, uint64_t cov, uint64_t avail) -> void {
        if ((int)qks.size() >= limit) return;
        if (cov == all) qks.push_back(cur);
        if (v >= n) return;
        uint64_t rem = avail & (~((1ULL << v) - 1));
        if (cov != all) {
            uint64_t mc = cov, t = rem;
            while (t) { int u = __builtin_ctzll(t); t &= t - 1; mc |= r2[u]; }
            if (mc != all) return;
        }
        if (!rem) return;
        int u = __builtin_ctzll(rem);
        self(self, u + 1, cur | (1ULL << u), cov | r2[u], avail & ~adj[u]);
        self(self, u + 1, cur, cov, avail & ~(1ULL << u));
    };
    dfs(dfs, 0, 0, 0, all);
    return qks;
}

int max_matching(int n, uint64_t left_mask, uint64_t right_mask, const vector<uint64_t> &adj) {
    int mr[64];
    memset(mr, -1, sizeof(mr));
    auto aug = [&](auto &self, int u, uint64_t &vis) -> bool {
        uint64_t cand = adj[u] & right_mask & ~vis;
        while (cand) {
            int v = __builtin_ctzll(cand); cand &= cand - 1;
            vis |= (1ULL << v);
            if (mr[v] == -1 || self(self, mr[v], vis)) { mr[v] = u; return true; }
        }
        return false;
    };
    int m = 0;
    uint64_t lm = left_mask;
    while (lm) {
        int u = __builtin_ctzll(lm); lm &= lm - 1;
        uint64_t vis = 0;
        if (aug(aug, u, vis)) m++;
    }
    return m;
}

Digraph make_C3_depth2_back(int k2) {
    int n = 6 + 3 * k2;
    Digraph D{n, vector<uint64_t>(n, 0), vector<uint64_t>(n, 0)};
    auto add = [&](int u, int v) { D.out[u] |= 1ULL << v; D.inn[v] |= 1ULL << u; };
    add(0, 1); add(1, 2); add(2, 0);
    for (int i = 0; i < 3; i++) {
        int b = 3 + i;
        add(i, b);
        add(b, (i + 2) % 3);
        for (int l = 0; l < k2; l++) add(b, 6 + i * k2 + l);
    }
    return D;
}

pair<int,int> eval_hd3(const Digraph &D) {
    auto qks = get_qks(D, 12000);
    if (qks.empty() || (int)qks.size() >= 12000) return {-1, 99999};
    int n = D.n;
    uint64_t all = (n == 64 ? ~0ULL : ((1ULL << n) - 1));
    vector<uint64_t> undir(n), d3(n);
    for (int i = 0; i < n; i++) undir[i] = D.out[i] | D.inn[i];
    for (int i = 0; i < n; i++) {
        uint64_t s1 = undir[i], s2 = s1, t = s1;
        while (t) { int j = __builtin_ctzll(t); t &= t - 1; s2 |= undir[j]; }
        uint64_t s3 = s2; t = s2;
        while (t) { int j = __builtin_ctzll(t); t &= t - 1; s3 |= undir[j]; }
        d3[i] = s3 & ~(1ULL << i);
    }
    int md = 999, ok = 0;
    for (uint64_t q : qks) {
        int sz = __builtin_popcountll(q);
        int def = sz - max_matching(n, q, all & ~q, d3);
        if (def < md) md = def;
        if (def == 0) ok++;
    }
    return {md, ok};
}

int main() {
    mt19937 rng(777);
    for (int k2 : {4, 5, 6}) {
        Digraph base = make_C3_depth2_back(k2);
        auto bres = eval_hd3(base);
        cout << "Base k2=" << k2 << " (n=" << base.n << "): min_def=" << bres.first << " ok=" << bres.second << endl;
        int best_def = bres.first, best_ok = bres.second;
        bool found = false;
        for (int restart = 0; restart < 30 && !found; restart++) {
            Digraph D = base;
            auto cur = bres;
            for (int step = 0; step < 400 && !found; step++) {
                Digraph D2 = D;
                int moves = (rng() % 4 == 0) ? 2 : 1;
                for (int m = 0; m < moves; m++) {
                    // Focus mutations on core+middle (0..5) or core+middle+leaves
                    int u = (rng() % 2 == 0) ? (rng() % 6) : (rng() % D.n);
                    int v = (rng() % 2 == 0) ? (rng() % 6) : (rng() % D.n);
                    if (u == v) continue;
                    if ((D2.out[u] >> v) & 1) {
                        D2.out[u] &= ~(1ULL << v); D2.inn[v] &= ~(1ULL << u);
                    } else {
                        D2.out[u] |= (1ULL << v); D2.inn[v] |= (1ULL << u);
                    }
                }
                if (!is_sf(D2)) continue;
                auto r2 = eval_hd3(D2);
                if (r2.first < 0) continue;
                if (r2.first > cur.first || (r2.first == cur.first && r2.second <= cur.second) || (rng() % 100 < 5)) {
                    D = D2; cur = r2;
                }
                if (cur.first > best_def || (cur.first == best_def && cur.second < best_ok)) {
                    best_def = cur.first; best_ok = cur.second;
                }
                if (cur.first > 0) {
                    cout << "  [!!!] FOUND Hd3 COUNTEREXAMPLE at n=" << D.n << " min_def=" << cur.first << "!\n  out=[";
                    for (int i = 0; i < D.n; i++) cout << D.out[i] << (i + 1 < D.n ? "," : "");
                    cout << "]\n";
                    found = true;
                }
            }
        }
        cout << "  After SA: best_min_def=" << best_def << " best_ok=" << best_ok << endl;
    }
    return 0;
}
