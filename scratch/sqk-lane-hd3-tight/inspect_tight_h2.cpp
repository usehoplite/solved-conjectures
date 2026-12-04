#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, inn;
};

bool is_sf(const Digraph &D) {
    for (int i = 0; i < D.n; i++) if (D.inn[i] == 0) return false;
    return true;
}

bool is_conn(const Digraph &D) {
    uint32_t all = (1u << D.n) - 1, vis = 1, q = 1;
    while (q) {
        int u = __builtin_ctz(q); q &= q - 1;
        uint32_t nxt = (D.out[u] | D.inn[u]) & ~vis;
        vis |= nxt; q |= nxt;
    }
    return vis == all;
}

vector<uint32_t> get_qks(const Digraph &D, int limit = 20000) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    vector<uint32_t> r2(n), adj(n);
    for (int i = 0; i < n; i++) {
        uint32_t r = (1u << i) | D.out[i], o = D.out[i];
        while (o) { int j = __builtin_ctz(o); o &= o - 1; r |= D.out[j]; }
        r2[i] = r;
        adj[i] = (1u << i) | D.out[i] | D.inn[i];
    }
    vector<uint32_t> qks;
    auto dfs = [&](auto &self, int v, uint32_t cur, uint32_t cov, uint32_t avail) -> void {
        if ((int)qks.size() >= limit) return;
        uint32_t rem = avail & (~((1u << v) - 1));
        if (!rem) {
            if (cov == all) qks.push_back(cur);
            return;
        }
        if (cov != all) {
            uint32_t mc = cov, t = rem;
            while (t) { int u = __builtin_ctz(t); t &= t - 1; mc |= r2[u]; }
            if (mc != all) return;
        }
        int u = __builtin_ctz(rem);
        self(self, u + 1, cur | (1u << u), cov | r2[u], avail & ~adj[u]);
        self(self, u + 1, cur, cov, avail & ~(1u << u));
    };
    dfs(dfs, 0, 0, 0, all);
    return qks;
}

int max_matching(int n, uint32_t left_mask, uint32_t right_mask, const vector<uint32_t> &adj) {
    int mr[32];
    memset(mr, -1, sizeof(mr));
    auto aug = [&](auto &self, int u, uint32_t &vis) -> bool {
        uint32_t cand = adj[u] & right_mask & ~vis;
        while (cand) {
            int v = __builtin_ctz(cand); cand &= cand - 1;
            vis |= (1u << v);
            if (mr[v] == -1 || self(self, mr[v], vis)) { mr[v] = u; return true; }
        }
        return false;
    };
    int m = 0;
    uint32_t lm = left_mask;
    while (lm) {
        int u = __builtin_ctz(lm); lm &= lm - 1;
        uint32_t vis = 0;
        if (aug(aug, u, vis)) m++;
    }
    return m;
}

// Forced |A|=3, |N_D(A)|<=2: vertices n-3, n-2, n-1 only have edges to/from {n-5, n-4}.
void search_forced_A3(int n, mt19937 &rng) {
    int s1 = n - 5, s2 = n - 4, a1 = n - 3, a2 = n - 2, a3 = n - 1;
    uint32_t Amask = (1u << a1) | (1u << a2) | (1u << a3);
    int m = n - 3; // vertices 0..s2
    int best_with_A = -1, best_any = -1;
    Digraph bestD;
    for (int restart = 0; restart < 100; restart++) {
        Digraph D{n, vector<uint32_t>(n, 0), vector<uint32_t>(n, 0)};
        auto add = [&](int x, int y) { D.out[x] |= 1u << y; D.inn[y] |= 1u << x; };
        // Each a_i gets at least 1 in-neighbor from {s1, s2}
        for (int a : {a1, a2, a3}) {
            int mode = rng() % 3;
            if (mode == 0) add(s1, a);
            else if (mode == 1) add(s2, a);
            else { add(s1, a); add(s2, a); }
            if (rng() % 3 == 0) add(a, s1);
            if (rng() % 3 == 0) add(a, s2);
        }
        for (int i = 0; i < m; i++) {
            int j = rng() % m; while (j == i) j = rng() % m;
            add(j, i);
        }
        auto eval = [&](const Digraph &G) -> pair<int,int> {
            auto qks = get_qks(G, 12000);
            if (qks.empty() || (int)qks.size() >= 12000) return {-1, 0};
            int mn = 999;
            for (uint32_t q : qks) mn = min(mn, __builtin_popcount(q));
            int hasA = 0;
            for (uint32_t q : qks) if (__builtin_popcount(q) == mn && (q & Amask) == Amask) { hasA = 1; break; }
            return {mn, hasA};
        };
        auto cur = eval(D);
        int cur_sc = cur.first * 10 + cur.second * 4;
        for (int step = 0; step < 600; step++) {
            Digraph D2 = D;
            if (rng() % 4 == 0) {
                // Mutate edge between {s1, s2} and {a1, a2, a3}
                int s = (rng() % 2 == 0) ? s1 : s2;
                int a = a1 + (rng() % 3);
                int u = (rng() % 2 == 0) ? s : a;
                int v = (u == s) ? a : s;
                if ((D2.out[u] >> v) & 1) { D2.out[u] &= ~(1u << v); D2.inn[v] &= ~(1u << u); }
                else { D2.out[u] |= (1u << v); D2.inn[v] |= (1u << u); }
            } else {
                int u = rng() % m, v = rng() % m;
                if (u == v) continue;
                if ((D2.out[u] >> v) & 1) { D2.out[u] &= ~(1u << v); D2.inn[v] &= ~(1u << u); }
                else { D2.out[u] |= (1u << v); D2.inn[v] |= (1u << u); }
            }
            if (!is_sf(D2)) continue;
            auto r2 = eval(D2);
            if (r2.first < 0) continue;
            best_any = max(best_any, r2.first);
            if (r2.second && r2.first > best_with_A) {
                best_with_A = r2.first;
                bestD = D2;
            }
            int sc2 = r2.first * 10 + r2.second * 4;
            if (sc2 >= cur_sc || (rng() % 100 < 12)) { D = D2; cur = r2; cur_sc = sc2; }
        }
    }
    cout << "n=" << n << " (floor(n/2)=" << (n/2) << "): best_min_qk_with_A3=" << best_with_A
         << " (any=" << best_any << ")";
    if (best_with_A >= n / 2) {
        cout << "  <=== TIGHT H2_allmin FAIL (|A|=3, |N(A)|<=2)!!\n  out=[";
        for (int i = 0; i < n; i++) cout << bestD.out[i] << (i + 1 < n ? "," : "");
        cout << "]";
    }
    cout << endl;
}

int main() {
    mt19937 rng(20261204);
    cout << "=== Forced |A|=3, |N(A)|<=2 Max min_qk Search (n=7..13) ===" << endl;
    for (int n = 7; n <= 13; n++) search_forced_A3(n, rng);

    cout << "\n=== Inspect Connected Tight n=7 Digraphs Where H1_allmin Fails ===" << endl;
    int n = 7, found = 0, tight_cnt = 0, h1_allmin_fails = 0, h2_allmin_fails = 0, h1_any_fails = 0;
    for (int t = 0; t < 100000; t++) {
        Digraph D{n, vector<uint32_t>(n, 0), vector<uint32_t>(n, 0)};
        int extra = rng() % 8;
        for (int v = 0; v < n; v++) {
            int u = rng() % n; while (u == v) u = rng() % n;
            D.out[u] |= 1u << v; D.inn[v] |= 1u << u;
        }
        for (int e = 0; e < extra; e++) {
            int u = rng() % n, v = rng() % n;
            if (u != v) { D.out[u] |= 1u << v; D.inn[v] |= 1u << u; }
        }
        if (!is_conn(D)) continue;
        auto qks = get_qks(D, 10000);
        int mn = 999;
        for (uint32_t q : qks) mn = min(mn, __builtin_popcount(q));
        if (mn < 3) continue;
        tight_cnt++;
        uint32_t all = (1u << n) - 1;
        vector<uint32_t> undir(n);
        for (int i = 0; i < n; i++) undir[i] = D.out[i] | D.inn[i];
        int h1_am = 0, h2_am = 0, h1_any = 999;
        for (uint32_t q : qks) {
            int sz = __builtin_popcount(q);
            int d1 = sz - max_matching(n, q, all & ~q, D.inn);
            h1_any = min(h1_any, d1);
            if (sz == mn) {
                h1_am = max(h1_am, d1);
                int d2 = sz - max_matching(n, q, all & ~q, undir);
                h2_am = max(h2_am, d2);
            }
        }
        if (h1_am > 0) {
            h1_allmin_fails++;
            if (found < 3) {
                found++;
                cout << "  Tight n=7 H1_allmin fail #" << found << ": out=[";
                for (int i = 0; i < n; i++) cout << D.out[i] << (i + 1 < n ? "," : "");
                cout << "] #qks=" << qks.size() << " h1_am=" << h1_am << " h2_am=" << h2_am << " h1_any=" << h1_any << "\n";
            }
        }
        if (h2_am > 0) h2_allmin_fails++;
        if (h1_any > 0) h1_any_fails++;
    }
    cout << "Summary n=7 connected tight: total=" << tight_cnt
         << " h1_allmin_fails=" << h1_allmin_fails
         << " h2_allmin_fails=" << h2_allmin_fails
         << " h1_any_fails=" << h1_any_fails << endl;
    return 0;
}
