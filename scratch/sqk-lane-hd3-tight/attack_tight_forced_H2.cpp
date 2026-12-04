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

vector<uint32_t> get_qks(const Digraph &D, int limit = 25000) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    vector<uint32_t> r2(n), adj(n);
    for (int i = 0; i < n; i++) {
        uint32_t r = (1u << i) | D.out[i], o = D.out[i];
        while (o) {
            int j = __builtin_ctz(o);
            o &= o - 1;
            r |= D.out[j];
        }
        r2[i] = r;
        adj[i] = (1u << i) | D.out[i] | D.inn[i];
    }
    vector<uint32_t> qks;
    auto dfs = [&](auto &self, int v, uint32_t cur, uint32_t cov, uint32_t avail) -> void {
        if ((int)qks.size() >= limit) return;
        if (cov == all) {
            qks.push_back(cur);
        }
        if (v >= n) return;
        uint32_t rem = avail & (~((1u << v) - 1));
        if (cov != all) {
            uint32_t mc = cov, t = rem;
            while (t) {
                int u = __builtin_ctz(t);
                t &= t - 1;
                mc |= r2[u];
            }
            if (mc != all) return;
        }
        if (!rem) return;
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
            int v = __builtin_ctz(cand);
            cand &= cand - 1;
            vis |= (1u << v);
            if (mr[v] == -1 || self(self, mr[v], vis)) {
                mr[v] = u;
                return true;
            }
        }
        return false;
    };
    int m = 0;
    uint32_t lm = left_mask;
    while (lm) {
        int u = __builtin_ctz(lm);
        lm &= lm - 1;
        uint32_t vis = 0;
        if (aug(aug, u, vis)) m++;
    }
    return m;
}

// Fix vertices n-2, n-1 as A = {a1, a2} with N_D(A) = {n-3} (v -> a1, v -> a2, optional a_i -> v).
// Search over arcs on {0..n-3} (plus optional a1->v, a2->v) to maximize min_qk AND require
// some min_qk to contain {a1, a2}!
void search_forced_A2(int n, mt19937 &rng) {
    int v = n - 3, a1 = n - 2, a2 = n - 1;
    uint32_t Amask = (1u << a1) | (1u << a2);
    int best_min_qk_with_A = -1;
    int best_min_qk_any = -1;
    Digraph bestD;
    for (int restart = 0; restart < 80; restart++) {
        Digraph D{n, vector<uint32_t>(n, 0), vector<uint32_t>(n, 0)};
        auto add = [&](int x, int y) { D.out[x] |= 1u << y; D.inn[y] |= 1u << x; };
        add(v, a1); add(v, a2);
        if (restart % 3 == 1) add(a1, v);
        if (restart % 3 == 2) { add(a1, v); add(a2, v); }
        // Initialize {0..v} sparsely (e.g. cycle or random sparse)
        int m = n - 2; // vertices 0..v
        if (restart % 2 == 0) {
            for (int i = 0; i < m; i++) add(i, (i + 1) % m);
        } else {
            for (int i = 0; i < m; i++) {
                int j = rng() % m;
                if (j == i) j = (i + 1) % m;
                add(j, i);
            }
        }
        auto eval = [&](const Digraph &G) -> pair<int,int> {
            auto qks = get_qks(G, 15000);
            if (qks.empty() || (int)qks.size() >= 15000) return {-1, 0};
            int mn = 999;
            for (uint32_t q : qks) mn = min(mn, __builtin_popcount(q));
            int hasA = 0;
            for (uint32_t q : qks) if (__builtin_popcount(q) == mn && (q & Amask) == Amask) { hasA = 1; break; }
            return {mn, hasA};
        };
        auto cur = eval(D);
        int cur_sc = cur.first * 10 + cur.second * 3;
        for (int step = 0; step < 800; step++) {
            Digraph D2 = D;
            int u = rng() % m, w = rng() % m;
            if (u == w) continue;
            if ((D2.out[u] >> w) & 1) {
                D2.out[u] &= ~(1u << w); D2.inn[w] &= ~(1u << u);
            } else {
                D2.out[u] |= (1u << w); D2.inn[w] |= (1u << u);
            }
            if (!is_sf(D2)) continue;
            auto r2 = eval(D2);
            if (r2.first < 0) continue;
            if (r2.first > best_min_qk_any) best_min_qk_any = r2.first;
            if (r2.second && r2.first > best_min_qk_with_A) {
                best_min_qk_with_A = r2.first;
                bestD = D2;
            }
            int sc2 = r2.first * 10 + r2.second * 3;
            if (sc2 >= cur_sc || (rng() % 100 < 12)) {
                D = D2; cur = r2; cur_sc = sc2;
            }
        }
    }
    cout << "n=" << n << " (floor(n/2)=" << (n/2) << "): best_min_qk_with_A=" << best_min_qk_with_A
         << " (any=" << best_min_qk_any << ")";
    if (best_min_qk_with_A >= n / 2) {
        cout << "  <=== TIGHT H2_allmin COUNTEREXAMPLE FOUND!!\n  out=[";
        for (int i = 0; i < n; i++) cout << bestD.out[i] << (i + 1 < n ? "," : "");
        cout << "]";
    }
    cout << endl;
}

int main() {
    mt19937 rng(424242);
    cout << "=== Forced A={a1,a2}, N(A)={v} Max min_qk Search (n=6..14) ===" << endl;
    for (int n = 6; n <= 14; n++) {
        search_forced_A2(n, rng);
    }
    return 0;
}
