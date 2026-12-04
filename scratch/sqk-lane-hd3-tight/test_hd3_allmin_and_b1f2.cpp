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

Digraph random_sf(int n, double p, bool oriented, mt19937 &rng) {
    Digraph D{n, vector<uint64_t>(n, 0), vector<uint64_t>(n, 0)};
    uniform_real_distribution<double> U(0, 1);
    for (int u = 0; u < n; u++) {
        for (int v = u + 1; v < n; v++) {
            if (oriented) {
                double r = U(rng);
                if (r < p / 2) { D.out[u] |= 1ULL << v; D.inn[v] |= 1ULL << u; }
                else if (r < p) { D.out[v] |= 1ULL << u; D.inn[u] |= 1ULL << v; }
            } else {
                if (U(rng) < p) { D.out[u] |= 1ULL << v; D.inn[v] |= 1ULL << u; }
                if (U(rng) < p) { D.out[v] |= 1ULL << u; D.inn[u] |= 1ULL << v; }
            }
        }
    }
    for (int v = 0; v < n; v++) {
        if (D.inn[v] == 0) {
            int u = rng() % n;
            while (u == v) u = rng() % n;
            if (oriented && ((D.out[v] >> u) & 1)) {
                D.out[v] &= ~(1ULL << u); D.inn[u] &= ~(1ULL << v);
            }
            D.out[u] |= 1ULL << v; D.inn[v] |= 1ULL << u;
        }
    }
    return D;
}

void print_digraph(const Digraph &D) {
    cout << "n=" << D.n << " out=[";
    for (int i = 0; i < D.n; i++) cout << D.out[i] << (i + 1 < D.n ? "," : "");
    cout << "]\n";
}

// Compute max deficiency among MIN QKs for Hd3, and best deficiency among ALL QKs for b1f2
struct EvalRes {
    int hd3_allmin_max_def;
    int hd3_any_min_def;
    int b1f2_allmin_max_def;
    int b1f2_any_min_def;
    int min_qk;
};

EvalRes eval_both(const Digraph &D) {
    auto qks = get_qks(D, 12000);
    if (qks.empty() || (int)qks.size() >= 12000) return {-1, -1, -1, -1, -1};
    int n = D.n;
    uint64_t all = (n == 64 ? ~0ULL : ((1ULL << n) - 1));
    vector<uint64_t> undir(n), d3(n), b1f2(n);
    for (int i = 0; i < n; i++) undir[i] = D.out[i] | D.inn[i];
    for (int i = 0; i < n; i++) {
        uint64_t s1 = undir[i], s2 = s1, t = s1;
        while (t) { int j = __builtin_ctzll(t); t &= t - 1; s2 |= undir[j]; }
        uint64_t s3 = s2; t = s2;
        while (t) { int j = __builtin_ctzll(t); t &= t - 1; s3 |= undir[j]; }
        d3[i] = s3 & ~(1ULL << i);

        // b1f2: N-(i) U N+(i) U N+(N-(i)) U N+2(N-(i))
        uint64_t f1 = D.inn[i];
        uint64_t f2 = 0; t = f1;
        while (t) { int j = __builtin_ctzll(t); t &= t - 1; f2 |= D.out[j]; }
        uint64_t f3 = 0; t = f2;
        while (t) { int j = __builtin_ctzll(t); t &= t - 1; f3 |= D.out[j]; }
        b1f2[i] = (D.inn[i] | D.out[i] | f2 | f3) & ~(1ULL << i);
    }
    int mn = 999;
    for (uint64_t q : qks) mn = min(mn, __builtin_popcountll(q));
    int h3_am = 0, h3_any = 999, bf_am = 0, bf_any = 999;
    for (uint64_t q : qks) {
        int sz = __builtin_popcountll(q);
        int def3 = sz - max_matching(n, q, all & ~q, d3);
        int defb = sz - max_matching(n, q, all & ~q, b1f2);
        h3_any = min(h3_any, def3);
        bf_any = min(bf_any, defb);
        if (sz == mn) {
            h3_am = max(h3_am, def3);
            bf_am = max(bf_am, defb);
        }
    }
    return {h3_am, h3_any, bf_am, bf_any, mn};
}

int main() {
    mt19937 rng(314159);

    cout << "=== SA ATTACK ON Hd3_allmin AND b1f2_any (n=8..16) ===" << endl;
    bool found_h3_am = false, found_bf_any = false;
    for (int n : {8, 10, 12, 14, 16}) {
        int best_h3_am = 0, best_bf_any = 0, best_bf_am = 0;
        for (int restart = 0; restart < 25; restart++) {
            Digraph D = random_sf(n, 0.14 + 0.08 * (restart % 4), restart % 2 == 0, rng);
            auto cur = eval_both(D);
            if (cur.min_qk < 0) continue;
            auto sc = [&](const EvalRes &r) {
                return r.hd3_allmin_max_def * 1000 + r.b1f2_any_min_def * 500 + r.b1f2_allmin_max_def * 100;
            };
            int cur_sc = sc(cur);
            for (int step = 0; step < 350; step++) {
                Digraph D2 = D;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if ((D2.out[u] >> v) & 1) {
                    D2.out[u] &= ~(1ULL << v); D2.inn[v] &= ~(1ULL << u);
                } else {
                    D2.out[u] |= (1ULL << v); D2.inn[v] |= (1ULL << u);
                }
                if (!is_sf(D2)) continue;
                auto r2 = eval_both(D2);
                if (r2.min_qk < 0) continue;
                if (r2.hd3_allmin_max_def > best_h3_am) {
                    best_h3_am = r2.hd3_allmin_max_def;
                    if (!found_h3_am && best_h3_am > 0) {
                        found_h3_am = true;
                        cout << "  [!!!] Hd3_allmin FAIL at n=" << n << " min_qk=" << r2.min_qk
                             << " hd3_allmin_def=" << r2.hd3_allmin_max_def
                             << " hd3_any_def=" << r2.hd3_any_min_def << "\n  ";
                        print_digraph(D2);
                    }
                }
                if (r2.b1f2_any_min_def > best_bf_any) {
                    best_bf_any = r2.b1f2_any_min_def;
                    if (!found_bf_any && best_bf_any > 0) {
                        found_bf_any = true;
                        cout << "  [!!!] b1f2_any FAIL at n=" << n << " min_qk=" << r2.min_qk
                             << " b1f2_any_def=" << r2.b1f2_any_min_def
                             << " hd3_any_def=" << r2.hd3_any_min_def << "\n  ";
                        print_digraph(D2);
                    }
                }
                best_bf_am = max(best_bf_am, r2.b1f2_allmin_max_def);
                int sc2 = sc(r2);
                if (sc2 >= cur_sc || (rng() % 100 < 10)) { D = D2; cur = r2; cur_sc = sc2; }
            }
        }
        cout << "  n=" << n << ": max_hd3_allmin_def=" << best_h3_am
             << " max_b1f2_any_def=" << best_bf_any
             << " max_b1f2_allmin_def=" << best_bf_am << endl;
    }
    return 0;
}
