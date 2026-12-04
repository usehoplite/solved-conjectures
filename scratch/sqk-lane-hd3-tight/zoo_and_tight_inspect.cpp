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

vector<uint64_t> get_qks(const Digraph &D, int limit = 100000) {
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

void check_hd3_gadget(const string &name, const Digraph &D) {
    if (!is_sf(D)) { cout << "[SKIP not sf] " << name << "\n"; return; }
    auto qks = get_qks(D, 100000);
    int n = D.n;
    uint64_t all = (n == 64 ? ~0ULL : ((1ULL << n) - 1));
    vector<uint64_t> undir(n), d2(n), d3(n);
    for (int i = 0; i < n; i++) undir[i] = D.out[i] | D.inn[i];
    for (int i = 0; i < n; i++) {
        uint64_t s1 = undir[i], s2 = s1, t = s1;
        while (t) { int j = __builtin_ctzll(t); t &= t - 1; s2 |= undir[j]; }
        uint64_t s3 = s2; t = s2;
        while (t) { int j = __builtin_ctzll(t); t &= t - 1; s3 |= undir[j]; }
        d2[i] = s2 & ~(1ULL << i);
        d3[i] = s3 & ~(1ULL << i);
    }
    int best_d2 = 999, best_d3 = 999, ok_d3 = 0, min_qk = 999;
    for (uint64_t q : qks) {
        int sz = __builtin_popcountll(q);
        min_qk = min(min_qk, sz);
        int def2 = sz - max_matching(n, q, all & ~q, d2);
        int def3 = sz - max_matching(n, q, all & ~q, d3);
        best_d2 = min(best_d2, def2);
        best_d3 = min(best_d3, def3);
        if (def3 == 0) ok_d3++;
    }
    cout << name << " (n=" << n << ", min_qk=" << min_qk << ", #qks=" << qks.size()
         << (qks.size() == 100000 ? "+" : "")
         << "): Hd2_best_def=" << best_d2 << " Hd3_best_def=" << best_d3
         << " Hd3_ok=" << ok_d3 << (best_d3 > 0 ? "  <=== Hd3 REFUTED!!" : "") << "\n";
}

Digraph make_Cm_leaves(int m, int k) {
    int n = m + m * k;
    Digraph D{n, vector<uint64_t>(n, 0), vector<uint64_t>(n, 0)};
    auto add = [&](int u, int v) { D.out[u] |= 1ULL << v; D.inn[v] |= 1ULL << u; };
    for (int i = 0; i < m; i++) {
        add(i, (i + 1) % m);
        for (int j = 0; j < k; j++) add(i, m + i * k + j);
    }
    return D;
}

// Depth-2 tree on C_m: each i -> b_{i,j} (j<k1), b_{i,j} -> leaf (l<k2), optional back-arc b_{i,j} -> (i+m-1)%m
Digraph make_Cm_depth2(int m, int k1, int k2, bool back_arc) {
    int n = m + m * k1 + m * k1 * k2;
    Digraph D{n, vector<uint64_t>(n, 0), vector<uint64_t>(n, 0)};
    auto add = [&](int u, int v) { D.out[u] |= 1ULL << v; D.inn[v] |= 1ULL << u; };
    for (int i = 0; i < m; i++) add(i, (i + 1) % m);
    int cur = m;
    for (int i = 0; i < m; i++) {
        for (int j = 0; j < k1; j++) {
            int b = cur++;
            add(i, b);
            if (back_arc) add(b, (i + m - 1) % m);
            for (int l = 0; l < k2; l++) {
                int lf = cur++;
                add(b, lf);
            }
        }
    }
    return D;
}

// Asymmetric C_5 with leaves ONLY on subset of vertices, or unequal counts
Digraph make_Cm_asym(int m, vector<int> counts) {
    int n = m;
    for (int c : counts) n += c;
    Digraph D{n, vector<uint64_t>(n, 0), vector<uint64_t>(n, 0)};
    auto add = [&](int u, int v) { D.out[u] |= 1ULL << v; D.inn[v] |= 1ULL << u; };
    for (int i = 0; i < m; i++) add(i, (i + 1) % m);
    int cur = m;
    for (int i = 0; i < m; i++)
        for (int j = 0; j < counts[i]; j++)
            add(i, cur++);
    return D;
}

// C_3 with C_3-gadgets B_i: (i+1)->B_i->i, B_i is a C_3, plus leaves on B_i!
Digraph make_G_C3_leaves(int k_leaf) {
    // 3 core + 3*3 B_i + 9*k_leaf leaves
    int n = 3 + 9 + 9 * k_leaf;
    Digraph D{n, vector<uint64_t>(n, 0), vector<uint64_t>(n, 0)};
    auto add = [&](int u, int v) { D.out[u] |= 1ULL << v; D.inn[v] |= 1ULL << u; };
    add(0, 1); add(1, 2); add(2, 0);
    int cur = 12;
    for (int i = 0; i < 3; i++) {
        int base = 3 + 3 * i;
        add(base, base + 1); add(base + 1, base + 2); add(base + 2, base);
        for (int j = 0; j < 3; j++) {
            add((i + 1) % 3, base + j);
            add(base + j, i);
            for (int l = 0; l < k_leaf; l++) add(base + j, cur++);
        }
    }
    return D;
}

int main() {
    cout << "=== ZOO OF STRUCTURED GADGETS VS Hd3 ===" << endl;
    check_hd3_gadget("C3 + 3 leaves", make_Cm_leaves(3, 3));
    check_hd3_gadget("C5 + 3 leaves", make_Cm_leaves(5, 3));
    check_hd3_gadget("C5 + 4 leaves", make_Cm_leaves(5, 4));
    check_hd3_gadget("C7 + 2 leaves", make_Cm_leaves(7, 2));
    check_hd3_gadget("C7 + 3 leaves", make_Cm_leaves(7, 3));
    check_hd3_gadget("C3 depth-2 (k1=2,k2=2,no back)", make_Cm_depth2(3, 2, 2, false));
    check_hd3_gadget("C3 depth-2 (k1=2,k2=2,back)", make_Cm_depth2(3, 2, 2, true));
    check_hd3_gadget("C3 depth-2 (k1=1,k2=5,back)", make_Cm_depth2(3, 1, 5, true));
    check_hd3_gadget("C5 depth-2 (k1=1,k2=3,no back)", make_Cm_depth2(5, 1, 3, false));
    check_hd3_gadget("C5 depth-2 (k1=1,k2=3,back)", make_Cm_depth2(5, 1, 3, true));
    check_hd3_gadget("C5 asym [0,5,0,5,5]", make_Cm_asym(5, {0, 5, 0, 5, 5}));
    check_hd3_gadget("C5 asym [1,5,1,5,5]", make_Cm_asym(5, {1, 5, 1, 5, 5}));
    check_hd3_gadget("C7 asym [0,4,0,4,0,4,4]", make_Cm_asym(7, {0, 4, 0, 4, 0, 4, 4}));
    check_hd3_gadget("G_C3 + 1 leaf", make_G_C3_leaves(1));
    check_hd3_gadget("G_C3 + 2 leaves", make_G_C3_leaves(2));
    return 0;
}
