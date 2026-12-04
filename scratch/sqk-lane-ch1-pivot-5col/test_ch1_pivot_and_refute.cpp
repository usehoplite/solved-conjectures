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

vector<u64> enumerate_qks(const Digraph &D, int cap = 500000) {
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
    vector<u64> qks;
    auto dfs = [&](auto &&self, int v, u64 cur, u64 cov, u64 avail) -> void {
        if ((int)qks.size() >= cap) return;
        if (cov == all_m) qks.push_back(cur);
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
    return qks;
}

struct CH1Info {
    int max_def = -1000;
    u64 worst_A = 0, worst_B1 = 0;
    vector<pair<u64, u64>> clusters;
};

CH1Info eval_ch1(const Digraph &D, u64 Q) {
    CH1Info info;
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
        info.clusters.push_back({comp, b1});
        int def = __builtin_popcountll(comp) - __builtin_popcountll(b1);
        if (def > info.max_def) {
            info.max_def = def;
            info.worst_A = comp;
            info.worst_B1 = b1;
        }
    }
    return info;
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

// True CH1_CE with C3 hub B = {0,1,2} (0->1->2->0), A = {a_0..a_{k-1}} (k>=4),
// b_0->a_i (or distributed) and a_i->b_j so A 1-doms all of B!
// Wait: to be oriented, each a_i can have b_0->a_i and a_i->b_1, b_2!
// Wait: if a_0 has b_0->a_0, a_0->b_1, b_2; a_1 has b_1->a_1, a_1->b_2, b_0; a_2 has b_2->a_2, a_2->b_0, b_1; a_3 has b_0->a_3, a_3->b_1, b_2:
// Then A = {a_0,a_1,a_2,a_3} 1-dominates ALL of B={0,1,2}, so A 2-dominates ALL of T0 U T1 U T2!
// Each b_i has m sink leaves T_i (b_i -> T_i).
// Check! If Q = A (size 4): A is independent, A 1-doms B, A 2-doms T0 U T1 U T2!
// Wait: A is a QK of size 4, and |B1(A)| = 3 < 4 = |A|!!
// What if we pick b_0 in Q? b_0 covers b_0, b_1, b_2, T_0, T_1, a_0, a_3, a_1 (via b_0->b_1->a_1).
// UNCOVERED by b_0: T_2 (size m) and a_2 (via b_0->b_1->b_2->a_2 is dist 3)!
// Wait: a_2->b_0, so a_2 CANNOT be added to Q! Wait: if b_0 in Q, how do we cover a_2?!
// WE CAN'T!! a_2 has ONLY in-neighbor b_2, and b_2 is NOT in Q and NOT in N^+(Q) (since b_0->b_1->b_2 is dist 2),
// AND a_2->b_0 blocks a_2 from entering Q!!
// WAIT A SECOND!! STOP EVERYTHING!!
// If b_0 is in Q, NOTHING can cover a_2!! Because a_2's ONLY in-neighbor is b_2, and a_2->b_0 blocks a_2 from Q,
// and b_2->b_0 blocks b_2 from Q, and b_1 is blocked by b_0->b_1!!
// SO NO VERTEX OF B CAN BE IN ANY QK?!
// Wait: what about Q = T0 U T1 U T2 U ...? T_i are sinks, they can't cover B!
// SO A = {a_0, a_1, a_2, a_3} IS THE **UNIQUE** QUASI-KERNEL OF THIS 3+4+3m VERTEX DIGRAPH?!
Digraph make_C3_trap(int a_sz, int m) {
    // B = {0,1,2}: 0->1->2->0
    // A = {3..3+a_sz-1}: for i=0..a_sz-1, r = i % 3: b_r -> a_i, and a_i -> b_{(r+1)%3}, a_i -> b_{(r+2)%3}
    // T = {3+a_sz ..}: for r=0..2, m leaves attached to b_r (b_r -> t)
    int n = 3 + a_sz + 3 * m;
    Digraph D(n);
    D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
    for (int i = 0; i < a_sz; ++i) {
        int r = i % 3;
        int a = 3 + i;
        D.add_arc(r, a);
        D.add_arc(a, (r + 1) % 3);
        D.add_arc(a, (r + 2) % 3);
    }
    int off = 3 + a_sz;
    for (int r = 0; r < 3; ++r) {
        for (int j = 0; j < m; ++j) {
            D.add_arc(r, off + r * m + j);
        }
    }
    return D;
}

// Make it STRONGLY CONNECTED by adding a return hub or cycle from T back to B/A?
// Careful: if T has arcs to A, A's B1(A) grows! If T has arcs to B, B1(A) stays B = {0,1,2}!
// Let's test: T_r -> b_{(r+2)%3} (oriented, since b_r -> T_r)! Wait: if T_2 -> b_1, then T_2 is NOT a sink and T_2 1-doms b_1 -> 2-doms b_2 -> doesn't cover b_0!
Digraph make_SC_C3_trap(int a_sz, int m) {
    // B = {0,1,2}: 0->1->2->0
    // A = {3..3+a_sz-1}: b_r -> a_i, a_i -> b_{(r+1)%3}, b_{(r+2)%3}
    // T_r (m vertices): b_r -> t, t -> b_{(r+1)%3}? Wait: if t -> b_1 and b_0 -> t, then t can cover b_1, b_2, a_1!
    // Instead: put a C3 = {x0,x1,x2} receiving arcs from T and sending arcs to B?
    // Even simpler: just test t -> b_{(r+2)%3} first, and also test with a bridge!
    int n = 3 + a_sz + 3 * m;
    Digraph D(n);
    D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
    for (int i = 0; i < a_sz; ++i) {
        int r = i % 3;
        int a = 3 + i;
        D.add_arc(r, a);
        D.add_arc(a, (r + 1) % 3);
        D.add_arc(a, (r + 2) % 3);
    }
    int off = 3 + a_sz;
    for (int r = 0; r < 3; ++r) {
        for (int j = 0; j < m; ++j) {
            int t = off + r * m + j;
            D.add_arc(r, t);
            D.add_arc(t, (r + 2) % 3);
        }
    }
    return D;
}

int main() {
    for (int a_sz : {4, 5}) {
        for (int m : {0, 1, 2}) {
            auto D = make_C3_trap(a_sz, m);
            auto qks = enumerate_qks(D);
            int any_ch1 = 0, any_hd3 = 0, min_sz = 1e9;
            for (u64 q : qks) min_sz = min(min_sz, (int)__builtin_popcountll(q));
            for (u64 q : qks) {
                if (eval_ch1(D, q).max_def <= 0) any_ch1++;
                if (eval_hd3_def(D, q) == 0) any_hd3++;
            }
            cout << "C3_trap(a=" << a_sz << ", m=" << m << ") n=" << D.n
                 << " sf=" << D.is_source_free() << " ori=" << D.is_oriented() << " sc=" << D.is_sc()
                 << " #QKs=" << qks.size() << " min_sz=" << min_sz
                 << " any_ch1=" << any_ch1 << " any_hd3=" << any_hd3 << "\n";
            if (qks.size() <= 10) {
                for (u64 q : qks) {
                    cout << "  QK (sz=" << __builtin_popcountll(q) << ", ch1_def=" << eval_ch1(D, q).max_def
                         << ", hd3_def=" << eval_hd3_def(D, q) << "):";
                    for (int i = 0; i < D.n; ++i) if ((q >> i) & 1) cout << " " << i;
                    cout << "\n";
                }
            }
        }
    }
    cout << "--- SC version ---\n";
    for (int a_sz : {4, 5, 6}) {
        for (int m : {1, 2}) {
            auto D = make_SC_C3_trap(a_sz, m);
            auto qks = enumerate_qks(D);
            int any_ch1 = 0, any_hd3 = 0, min_sz = 1e9;
            for (u64 q : qks) min_sz = min(min_sz, (int)__builtin_popcountll(q));
            for (u64 q : qks) {
                if (eval_ch1(D, q).max_def <= 0) any_ch1++;
                if (eval_hd3_def(D, q) == 0) any_hd3++;
            }
            cout << "SC_C3_trap(a=" << a_sz << ", m=" << m << ") n=" << D.n
                 << " sf=" << D.is_source_free() << " ori=" << D.is_oriented() << " sc=" << D.is_sc()
                 << " #QKs=" << qks.size() << " min_sz=" << min_sz
                 << " any_ch1=" << any_ch1 << " any_hd3=" << any_hd3 << "\n";
        }
    }
    return 0;
}
