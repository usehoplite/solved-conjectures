#include <algorithm>
#include <cstdint>
#include <iostream>
#include <random>
#include <string>
#include <vector>

using u64 = uint64_t;
static inline int popc(u64 x) { return __builtin_popcountll(x); }
static inline int ctz(u64 x) { return __builtin_ctzll(x); }

struct Digraph {
    int n = 0;
    std::vector<u64> out, inn;
    Digraph() = default;
    Digraph(int n_) : n(n_), out(n_, 0), inn(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        inn[v] |= (1ULL << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        inn[v] &= ~(1ULL << u);
    }
    bool source_free() const {
        for (int i = 0; i < n; ++i) if (inn[i] == 0) return false;
        return true;
    }
    u64 all_mask() const { return (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL); }
};

int min_qk_size(const Digraph& D) {
    int n = D.n;
    u64 all = D.all_mask();
    std::vector<u64> r2(n, 0), adj(n, 0);
    for (int i = 0; i < n; ++i) {
        u64 r = (1ULL << i) | D.out[i], o = D.out[i];
        while (o) { int j = ctz(o); o &= o - 1; r |= D.out[j]; }
        r2[i] = r; adj[i] = (1ULL << i) | D.out[i] | D.inn[i];
    }
    std::vector<int> ord(n);
    for (int i = 0; i < n; ++i) ord[i] = i;
    std::sort(ord.begin(), ord.end(), [&](int a, int b) { return popc(r2[a]) > popc(r2[b]); });
    std::vector<u64> r2o(n), adjo(n);
    for (int i = 0; i < n; ++i) { r2o[i] = r2[ord[i]]; adjo[i] = adj[ord[i]]; }
    int best = n + 1;
    auto dfs = [&](auto&& self, int idx, int sz, u64 cur, u64 cov, u64 avail) -> void {
        if (sz >= best) return;
        if (cov == all) { best = sz; return; }
        if (idx >= n) return;
        u64 mc = cov;
        for (int j = idx; j < n; ++j) if (avail & (1ULL << ord[j])) mc |= r2o[j];
        if (mc != all) return;
        int u = ord[idx];
        if (avail & (1ULL << u)) self(self, idx + 1, sz + 1, cur | (1ULL << u), cov | r2o[idx], avail & ~adjo[idx]);
        self(self, idx + 1, sz, cur, cov, avail & ~(1ULL << u));
    };
    dfs(dfs, 0, 0, 0, 0, all);
    return best;
}

int min_qk_1dom(const Digraph& D, int t) {
    int n = D.n;
    u64 all = D.all_mask();
    u64 hit_t = (1ULL << t) | D.inn[t];
    std::vector<u64> r2(n, 0), adj(n, 0);
    for (int i = 0; i < n; ++i) {
        u64 r = (1ULL << i) | D.out[i], o = D.out[i];
        while (o) { int j = ctz(o); o &= o - 1; r |= D.out[j]; }
        r2[i] = r; adj[i] = (1ULL << i) | D.out[i] | D.inn[i];
    }
    std::vector<int> ord(n);
    for (int i = 0; i < n; ++i) ord[i] = i;
    std::sort(ord.begin(), ord.end(), [&](int a, int b) {
        bool ha = (hit_t >> a) & 1ULL, hb = (hit_t >> b) & 1ULL;
        if (ha != hb) return ha > hb;
        return popc(r2[a]) > popc(r2[b]);
    });
    std::vector<u64> r2o(n), adjo(n);
    for (int i = 0; i < n; ++i) { r2o[i] = r2[ord[i]]; adjo[i] = adj[ord[i]]; }
    int best = n + 1;
    auto dfs = [&](auto&& self, int idx, int sz, u64 cur, u64 cov, u64 avail) -> void {
        if (sz >= best) return;
        if (cov == all) { if (cur & hit_t) best = sz; return; }
        if (idx >= n) return;
        if ((cur & hit_t) == 0 && (avail & hit_t) == 0) return;
        u64 mc = cov;
        for (int j = idx; j < n; ++j) if (avail & (1ULL << ord[j])) mc |= r2o[j];
        if (mc != all) return;
        int u = ord[idx];
        if (avail & (1ULL << u)) self(self, idx + 1, sz + 1, cur | (1ULL << u), cov | r2o[idx], avail & ~adjo[idx]);
        self(self, idx + 1, sz, cur, cov, avail & ~(1ULL << u));
    };
    dfs(dfs, 0, 0, 0, 0, all);
    return best;
}

// Construct D_sink(r, s) style V1D-SQK CE:
// Core C3 = {0,1,2} (0->1->2->0), hub t=0? No:
// Wait: in D_sink(a, b): 0 -> t, t -> s_1..s_a (sinks), and...
// Let's construct a parametric family where 1-dominating t forces a huge independent set,
// AND we also add disjoint tight gadgets (like K2* or C4) or coupled hubs to boost gamma!
Digraph make_v1d_seed(int a, int b, int extra_k2) {
    // Classic V1D-SQK CE structure:
    // C3 = {0,1,2} (0->1->2->0).
    // 0 -> {a1..aa} (a vertices), 1 -> {b1..bb} (b vertices),
    // t is a vertex with ONLY 2 -> t (so 1-dom t requires 2 or t).
    // If we pick 2: 2 -> 0 blocks 0, leaving {a1..aa} uncovered? Wait: 2->0->a_i 2-dominates a_i!
    // To make picking 2 force a_i into Q: put a_i at dist 3 from 2, i.e., 0 -> u_i -> a_i (no, 0 -> a_i is dist 2 from 2; 1 -> a_i is dist 3 from 2!).
    // YES! 1 -> a_i (so 2 -> 0 -> 1 -> a_i is dist 3 from 2!!).
    // And t -> 0? No, if we pick t, t -> 1 blocks 1, so a_i is uncovered!
    // Wait: if 0 -> t, then picking 0 1-dominates t, and 0 -> 1 -> a_i 2-dominates a_i!
    // So to force M > m/2:
    // 1. Only vertex 2 has an arc to t (2 -> t).
    // 2. If Q contains 2: 2 -> 0 -> 1 -> a_1..a_a (dist 3!), so a_1..a_a MUST be in Q (size a+1)!
    // 3. If Q contains t: t has NO arc to 1, and t -> 2? No, 2 -> t so t and 2 can't both be in Q.
    //    If Q contains t, we could pick 0 (0 -> 1 -> a_i), so add an arc t -> 0 (or 0 -> t? no, t -> 0 blocks 0!).
    //    Wait: if t -> 0, then t -> 0 -> 1 is dist 2, and a_i is dist 3 from t!!
    //    AND if Q contains t and 1, then 1 -> a_i 1-dominates a_i! So ALSO add t -> 1? No, if t -> 1 then t -> 1 -> a_i 2-dominates a_i!
    //    Instead, add 1 -> t? No, then 1 1-dominates t.
    //    Let's check: how did Lane 61's D_sink(8, 4) (m=25, M=13, gamma=1) work?!
    //    A vertex x (king!) 1-dominates 1, and x -> u_1..u_b -> a_i!
    //    If we pick x: x is a 1-vertex QK (gamma=1), and x does NOT 1-dominate t (x -> 2 -> t, dist 2!).
    //    If we want to 1-dominate t: we must pick 2 or t.
    //    We block x by 2 -> x and t -> x? No, then 2 -> x -> u_i 2-dominates u_i.
    //    So put a_i as sinks of u_i (x -> u_i -> a_i, and 2 -> x, t -> x):
    //    Then BOTH 2 and t block x, putting a_i at dist 3!!
    //    AND to prevent picking u_i instead of a_i: make each u_i have 2 sinks a_{i,1}, a_{i,2}? No, picking u_i has size b < a!
    //    Make u_i = single vertex u (with a sinks a_1..a_a) and block u too?!
    //    YES! Let x -> u_1..u_b, u_j -> a_{j,1}..a_{j,r}, AND 2 -> u_j, t -> u_j? No, 2 -> u_j -> a is dist 2!
    //    Aha: u_j -> 2 and u_j -> t!! Because u_j -> 2 blocks u_j from being in Q with 2, WITHOUT letting 2 reach a_{j,*}!!
    //    WHOA!! CHECK THAT!!
    //    - x -> 2 -> t (so x is a QK of size 1, gamma=1, and x only 2-dominates t!)
    //    - x -> u_1..u_b (so x 1-dominates u_j)
    //    - u_j -> a_1..a_a (so x 2-dominates all a_i!)
    //    - u_j -> 2 and u_j -> t (so NEITHER 2 nor t can coexist with ANY u_j!)
    //    - x -> a_i? NO!
    //    - 2 -> x and t -> x? NO, then 2 -> x -> u_j -> a_i is dist 3, wait: 2 -> x blocks x, and u_j -> 2 blocks u_j!
    //    - Wait: if Q contains 2 (or t), then x is blocked (by 2->x or t->x), ALL u_j are blocked (by u_j->2 and u_j->t),
    //      so ALL a_1..a_a MUST be in Q!!
    //    - Check total vertices: {x, 2, t} (3) + {u_1..u_b} (b) + {a_1..a_a} (a) = 3 + b + a!
    //    -Wait: if b=1, u_1 -> a_1..a_a, then m = 4 + a, and M = 1 + a (2 + a_1..a_a)!!
    //    WAIT A SECOND!! CHECK THAT!!
    //    m = 4 + a, M = 1 + a!!
    //    For a = 4: m = 8, M = 5 > 4 = m/2!!
    //    Wait: can Q = {t, ...} or {2, ...} avoid a_i?
    //    Wait: is x source-free? 2 -> x!
    //    Is 2 source-free? x -> 2! (DIGON 2 <-> x! For oriented, put a C3 or x -> w -> 2!)
    //    Let's build BOTH the digon version AND the oriented version + extra_k2 disjoint K2*'s!
    int n = 4 + a + 2 * extra_k2;
    Digraph D(n);
    int x = 0, v2 = 1, t = 2, u = 3;
    // x -> v2 -> t, v2 -> x (digon), t -> x
    D.add_arc(x, v2); D.add_arc(v2, t);
    D.add_arc(v2, x); D.add_arc(t, x);
    D.add_arc(x, u);
    D.add_arc(u, v2); D.add_arc(u, t);
    for (int i = 0; i < a; ++i) D.add_arc(u, 4 + i);
    for (int j = 0; j < extra_k2; ++j) {
        int p = 4 + a + 2 * j;
        D.add_arc(p, p + 1);
        D.add_arc(p + 1, p);
    }
    return D;
}

int main() {
    std::cout << "=== Testing Digon V1D-SQK family (m = 4 + a + 2*k) ===\n";
    for (int a = 3; a <= 8; ++a) {
        for (int k = 0; k <= 4; ++k) {
            Digraph D = make_v1d_seed(a, 1, k);
            int m = D.n;
            int g = min_qk_size(D);
            int M = min_qk_1dom(D, 2);
            std::cout << "a=" << a << " k=" << k << " m=" << m
                      << " g=" << g << " M=" << M
                      << " M+g-m=" << (M + g - m)
                      << (M > m / 2 ? " [V1D-CE!]" : "") << "\n";
        }
    }
    return 0;
}
