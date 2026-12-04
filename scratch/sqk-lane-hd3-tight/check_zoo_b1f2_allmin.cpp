#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, inn;
};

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

void test_gadget(const string &name, const Digraph &D) {
    auto qks = get_qks(D, 100000);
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

        uint64_t f1 = D.inn[i], f2 = 0, f3 = 0;
        t = f1; while (t) { int j = __builtin_ctzll(t); t &= t - 1; f2 |= D.out[j]; }
        t = f2; while (t) { int j = __builtin_ctzll(t); t &= t - 1; f3 |= D.out[j]; }
        b1f2[i] = (D.inn[i] | D.out[i] | f2 | f3) & ~(1ULL << i);
    }
    int mn = 999;
    for (uint64_t q : qks) mn = min(mn, __builtin_popcountll(q));
    int hd3_any = 999, hd3_am = 0, bf_any = 999, bf_am = 0;
    for (uint64_t q : qks) {
        int sz = __builtin_popcountll(q);
        int def3 = sz - max_matching(n, q, all & ~q, d3);
        int defb = sz - max_matching(n, q, all & ~q, b1f2);
        hd3_any = min(hd3_any, def3);
        bf_any = min(bf_any, defb);
        if (sz == mn) {
            hd3_am = max(hd3_am, def3);
            bf_am = max(bf_am, defb);
        }
    }
    cout << name << " (n=" << n << ", min_qk=" << mn << "): "
         << "Hd3_any=" << hd3_any << " Hd3_allmin=" << hd3_am
         << " | b1f2_any=" << bf_any << " b1f2_allmin=" << bf_am << "\n";
}

Digraph make_SC_Bridge_Tk(int k) {
    int n = 3 + 3 * k + 4;
    Digraph D{n, vector<uint64_t>(n, 0), vector<uint64_t>(n, 0)};
    auto add = [&](int u, int v) { D.out[u] |= 1ULL << v; D.inn[v] |= 1ULL << u; };
    add(0, 1); add(1, 2); add(2, 0);
    int x = 3 + 3 * k, y = x + 1, z = x + 2, b = x + 3;
    add(x, y); add(y, z); add(z, x); add(z, b); add(b, 0); add(1, b); add(2, b);
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < k; j++) {
            int v = 3 + i * k + j;
            add(i, v); add(v, x);
        }
    return D;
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

int main() {
    test_gadget("T_3 (C3+3)", make_Cm_leaves(3, 3));
    test_gadget("T_4 (C3+4)", make_Cm_leaves(3, 4));
    test_gadget("C5+3", make_Cm_leaves(5, 3));
    test_gadget("C5+4", make_Cm_leaves(5, 4));
    test_gadget("C7+3", make_Cm_leaves(7, 3));
    test_gadget("C5 asym [0,5,0,5,5]", make_Cm_asym(5, {0, 5, 0, 5, 5}));
    test_gadget("C5 asym [1,5,1,5,5]", make_Cm_asym(5, {1, 5, 1, 5, 5}));
    test_gadget("C5 asym [0,0,5,5,5]", make_Cm_asym(5, {0, 0, 5, 5, 5}));
    test_gadget("C5 asym [1,2,3,4,5]", make_Cm_asym(5, {1, 2, 3, 4, 5}));
    test_gadget("SC_Bridge_T3", make_SC_Bridge_Tk(3));
    test_gadget("SC_Bridge_T4", make_SC_Bridge_Tk(4));
    test_gadget("SC_Bridge_T5", make_SC_Bridge_Tk(5));
    return 0;
}
