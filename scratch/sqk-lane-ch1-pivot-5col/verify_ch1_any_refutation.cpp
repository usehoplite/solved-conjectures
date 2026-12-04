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
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (inn[i] == 0) return false;
        return true;
    }
    bool is_oriented() const {
        for (int i = 0; i < n; ++i) if (out[i] & inn[i]) return false;
        return true;
    }
    bool is_sc() const {
        u64 all_m = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
        for (int dir = 0; dir < 2; ++dir) {
            const auto &adj = (dir == 0 ? out : inn);
            u64 vis = 1, q = 1;
            while (q) {
                int u = __builtin_ctzll(q); q &= q - 1;
                u64 nxt = adj[u] & ~vis;
                vis |= nxt; q |= nxt;
            }
            if (vis != all_m) return false;
        }
        return true;
    }
};

int eval_ch1_max_def(const Digraph &D, u64 Q) {
    int max_def = -1000;
    u64 rem = Q;
    while (rem) {
        int s = __builtin_ctzll(rem);
        u64 comp = (1ULL << s), front = comp;
        rem &= ~comp;
        while (front) {
            u64 b1 = 0, t = front;
            while (t) { int u = __builtin_ctzll(t); t &= t - 1; b1 |= D.undir[u]; }
            u64 nxt = 0, r = rem;
            while (r) {
                int v = __builtin_ctzll(r); r &= r - 1;
                if (D.undir[v] & b1) nxt |= (1ULL << v);
            }
            comp |= nxt; rem &= ~nxt; front = nxt;
        }
        u64 b1 = 0, t = comp;
        while (t) { int u = __builtin_ctzll(t); t &= t - 1; b1 |= D.undir[u]; }
        b1 &= ~comp;
        int def = __builtin_popcountll(comp) - __builtin_popcountll(b1);
        if (def > max_def) max_def = def;
    }
    return max_def;
}

int eval_hd3_def(const Digraph &D, u64 Q) {
    int n = D.n;
    u64 all_m = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    u64 vmq = all_m & ~Q;
    vector<u64> nb(n, 0);
    u64 tq = Q;
    while (tq) {
        int i = __builtin_ctzll(tq); tq &= tq - 1;
        u64 d1 = D.undir[i], d2 = d1, t = d1;
        while (t) { int j = __builtin_ctzll(t); t &= t - 1; d2 |= D.undir[j]; }
        u64 d3 = d2; t = d2;
        while (t) { int j = __builtin_ctzll(t); t &= t - 1; d3 |= D.undir[j]; }
        nb[i] = d3 & vmq;
    }
    vector<int> mr(n, -1);
    auto aug = [&](auto &&self, int u, u64 &vis) -> bool {
        u64 cand = nb[u] & ~vis;
        while (cand) {
            int v = __builtin_ctzll(cand); cand &= cand - 1;
            vis |= (1ULL << v);
            if (mr[v] == -1 || self(self, mr[v], vis)) { mr[v] = u; return true; }
        }
        return false;
    };
    int m = 0; tq = Q;
    while (tq) { int u = __builtin_ctzll(tq); tq &= tq - 1; u64 vis = 0; if (aug(aug, u, vis)) m++; }
    return __builtin_popcountll(Q) - m;
}

// Check ALL QKs without storing them (so it works even if #QKs is huge!)
struct Stats {
    long long total_qks = 0;
    long long ch1_ok = 0;
    long long hd3_ok = 0;
    int min_sz = 1e9;
    int min_ch1_def = 1e9;
    int min_hd3_def = 1e9;
};

Stats check_all_qks(const Digraph &D) {
    int n = D.n;
    u64 all_m = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    vector<u64> r2(n, 0), adj(n, 0);
    for (int i = 0; i < n; ++i) {
        u64 r = (1ULL << i) | D.out[i];
        u64 o = D.out[i];
        while (o) { int j = __builtin_ctzll(o); o &= o - 1; r |= D.out[j]; }
        r2[i] = r;
        adj[i] = (1ULL << i) | D.undir[i];
    }
    Stats st;
    auto dfs = [&](auto &&self, int v, u64 cur, u64 cov, u64 avail) -> void {
        if (cov == all_m) {
            st.total_qks++;
            int sz = __builtin_popcountll(cur);
            if (sz < st.min_sz) st.min_sz = sz;
            int d1 = eval_ch1_max_def(D, cur);
            if (d1 < st.min_ch1_def) st.min_ch1_def = d1;
            if (d1 <= 0) st.ch1_ok++;
            if (st.hd3_ok == 0) {
                int d3 = eval_hd3_def(D, cur);
                if (d3 < st.min_hd3_def) st.min_hd3_def = d3;
                if (d3 == 0) st.hd3_ok++;
            }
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
    return st;
}

Digraph make_ch1_any_ce(int a_sz, int m1, int m2, bool sparse_A_to_b2) {
    // 0=b0, 1=b1, 2=b2: 0->1->2->0
    // A = 3..3+a_sz-1: 0->a, a->1, and (if !sparse: a->2 for all a; if sparse: only a_0->2)
    // T1 = m1 leaves on b1 (1->t)
    // T2 = m2 leaves on b2 (2->t)
    int n = 3 + a_sz + m1 + m2;
    Digraph D(n);
    D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
    for (int i = 0; i < a_sz; ++i) {
        int a = 3 + i;
        D.add_arc(0, a);
        D.add_arc(a, 1);
        if (!sparse_A_to_b2 || i == 0) D.add_arc(a, 2);
    }
    int off1 = 3 + a_sz;
    for (int i = 0; i < m1; ++i) D.add_arc(1, off1 + i);
    int off2 = off1 + m1;
    for (int i = 0; i < m2; ++i) D.add_arc(2, off2 + i);
    return D;
}

// Strongly connected version!
// Add a sink-free return C3 = {x,y,z} (x->y->z->x) + bridge b (z->b, b->0, 1->b, 2->b),
// with all T1, T2 -> x! Wait: T1->x and T2->x makes N_undir(T1) = {b1, x} and N_undir(T2) = {b2, x}!
// Since x is 1 extra vertex, just bump m2 by 1 and m1 by 2!
Digraph make_sc_ch1_any_ce(int a_sz, int m1, int m2) {
    // 0=b0, 1=b1, 2=b2 (0->1->2->0)
    // A = 3..3+a_sz-1: 0->a, a->1, a0->2
    // T1 (m1), T2 (m2): 1->T1, 2->T2
    // Return gadget: x, y, z (x->y->z->x), T1->x, T2->x, z->0, 1->z? Wait: if z->0, z covers 0,1,A!
    // Better: z->b_ret->0, and x,y,z have arcs so x in Q doesn't break it. Let's test!
    int n = 3 + a_sz + m1 + m2 + 4;
    Digraph D(n);
    D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
    for (int i = 0; i < a_sz; ++i) {
        int a = 3 + i;
        D.add_arc(0, a);
        D.add_arc(a, 1);
        if (i == 0) D.add_arc(a, 2);
    }
    int off1 = 3 + a_sz;
    int off2 = off1 + m1;
    int x = off2 + m2, y = x + 1, z = x + 2, br = x + 3;
    D.add_arc(x, y); D.add_arc(y, z); D.add_arc(z, x);
    D.add_arc(z, br); D.add_arc(br, 0); D.add_arc(1, br); D.add_arc(2, br);
    for (int i = 0; i < m1; ++i) { D.add_arc(1, off1 + i); D.add_arc(off1 + i, x); }
    for (int i = 0; i < m2; ++i) { D.add_arc(2, off2 + i); D.add_arc(off2 + i, x); }
    return D;
}

int main() {
    // Test our C_H1_any counterexample!
    for (auto [a, m1, m2, sp] : vector<tuple<int,int,int,bool>>{
        {4, 12, 6, false},
        {4, 9, 6, true},
        {4, 8, 6, true},
        {4, 9, 5, true},
        {3, 6, 4, true},
    }) {
        auto D = make_ch1_any_ce(a, m1, m2, sp);
        auto st = check_all_qks(D);
        cout << "CH1_ANY_CE(a=" << a << ", m1=" << m1 << ", m2=" << m2 << ", sp=" << sp
             << ") n=" << D.n << " sf=" << D.is_source_free() << " ori=" << D.is_oriented()
             << " #QKs=" << st.total_qks << " min_sz=" << st.min_sz
             << " ch1_ok=" << st.ch1_ok << " min_ch1_def=" << st.min_ch1_def
             << " hd3_ok=" << st.hd3_ok << "\n";
    }
    // Note: for SC version, n=26 is fast if we prune or test small m1, m2 first
    for (auto [a, m1, m2] : vector<tuple<int,int,int>>{
        {4, 8, 5}, {4, 10, 6}, {4, 11, 7}
    }) {
        auto D = make_sc_ch1_any_ce(a, m1, m2);
        auto st = check_all_qks(D);
        cout << "SC_CH1_ANY_CE(a=" << a << ", m1=" << m1 << ", m2=" << m2
             << ") n=" << D.n << " sf=" << D.is_source_free() << " ori=" << D.is_oriented()
             << " sc=" << D.is_sc() << " #QKs=" << st.total_qks << " min_sz=" << st.min_sz
             << " ch1_ok=" << st.ch1_ok << " min_ch1_def=" << st.min_ch1_def
             << " hd3_ok=" << st.hd3_ok << "\n";
    }
    return 0;
}
