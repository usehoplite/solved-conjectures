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
    Digraph(int n_ = 0) : n(n_), out(n_, 0), inn(n_, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1ULL << v); inn[v] |= (1ULL << u); } }
    void del_arc(int u, int v) { out[u] &= ~(1ULL << v); inn[v] &= ~(1ULL << u); }
    bool source_free() const { for (int i = 0; i < n; ++i) if (!inn[i]) return false; return true; }
    u64 all_mask() const { return (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL); }
};

int min_qk_size(const Digraph& D) {
    int n = D.n; u64 all = D.all_mask();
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
    int n = D.n; u64 all = D.all_mask();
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

// Build Lane 61's D_sink(r, s) with optional digon-replacement of the C3 or splitting vertex 1 into a tight gadget!
// Idea: In D_sink(r, s), gamma=1 because {1} is a king.
// What if we attach a tight tail T(K2*, k) OR replace {1} by k independent hubs {a_1..a_k} (each with a_i <-> a'_i digon or C3)
// so that ANY QK must pick at least k vertices, boosting gamma from 1 to k?!
// Wait: if we replace {1} by k vertices a_1..a_k, each with its own partner c_i (c_i <-> a_i) and a_i -> B_core,
// then picking all a_i gives gamma = k, while 1-dom t blocks all a_i -> forces c_i OR leaves!
// Let's test BOTH:
// (1) D_sink(r, s) exact baseline
// (2) Boosted-gamma D_sink: replace 1 by k digon pairs (a_i <-> c_i) where t -> a_i, b_j -> t, a_i -> b_j, a_i -> r_i leaves!
Digraph build_d_sink(int r, int s) {
    int n = 5 + r + 3 * s;
    Digraph D(n);
    D.add_arc(0, 1);
    for (int b : {2, 3, 4}) { D.add_arc(1, b); D.add_arc(b, 0); }
    D.add_arc(2, 3); D.add_arc(3, 4); D.add_arc(4, 2);
    for (int j = 0; j < r; ++j) D.add_arc(1, 5 + j);
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < s; ++j)
            D.add_arc(2 + i, 5 + r + i * s + j);
    return D;
}

// Generalized multi-hub D_sink with k hubs a_0..a_{k-1} (each independent, each with p leaves,
// and each with a digon partner? No, if a_i is independent, picking all a_i gives gamma=k!
// Wait: if a_0..a_{k-1} are ALL independent and ALL have t -> a_i and a_i -> {b0,b1,b2},
// AND each a_i has its own private leaf bag L_i of size r_i (a_i -> L_i),
// then ANY QK avoiding a_i must pick L_i!
// To force gamma = k: make sure {a_0..a_{k-1}} is the UNIQUE minimum QK (so r_i >= 2, s >= 2)!
// WAIT A SECOND!! CHECK THAT!!
// Order m = 4 + k + k*r_each + 3*s!
// gamma = k (via {a_0..a_{k-1}})!
// When 1-dominating t=0:
//   - Pick t=0: 0 -> a_i blocks ALL a_i, and 0 -> a_i -> L_i 2-dominates L_i! And 0 -> a_i -> b_j 2-dominates b_j!
//     Leaves ONLY the 3*s leaves of b_j uncovered => size = 1 + 3*s!
//   - Pick b_0: b_0 -> 0 -> a_i 2-dominates a_i, b_0 -> b_1 -> b_2, leaves s leaves of b_2 AND ALL k*r_each leaves of a_i uncovered!
//     Wait: b_0 does NOT block a_i? YES, a_i -> b_0 blocks a_i!!
//     So size = 1 + s + k*r_each!
// Compare M = min(1 + 3*s, 1 + s + k*r_each) with m = 4 + k + k*r_each + 3*s and gamma = k!!
// Set k*r_each = 2*s => M = 1 + 3*s, m = 4 + k + 5*s, gamma = k!
// THEN M + gamma - m = (1 + 3*s) + k - (4 + k + 5*s) = -3 - 2*s (INDEPENDENT OF k!!)!
// WAIT A SECOND!! WHAT IF WE USE r_each = 1 (1 leaf per a_i) AND s = k/2?!
// Then m = 4 + 2k + 3s, M = 1 + 3s, gamma = k => M + gamma - m = -3 - 2s STILL!!
Digraph build_multihub(int k, int r_each, int s) {
    int n = 4 + k + k * r_each + 3 * s;
    Digraph D(n);
    int t = 0;
    // C3 = 1, 2, 3
    D.add_arc(1, 2); D.add_arc(2, 3); D.add_arc(3, 1);
    for (int b : {1, 2, 3}) D.add_arc(b, t);
    int baseA = 4;
    for (int i = 0; i < k; ++i) {
        int a = baseA + i;
        D.add_arc(t, a);
        for (int b : {1, 2, 3}) D.add_arc(a, b);
    }
    int baseLA = baseA + k;
    for (int i = 0; i < k; ++i)
        for (int j = 0; j < r_each; ++j)
            D.add_arc(baseA + i, baseLA + i * r_each + j);
    int baseLB = baseLA + k * r_each;
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < s; ++j)
            D.add_arc(1 + i, baseLB + i * s + j);
    return D;
}

int main() {
    std::cout << "=== Baseline D_sink(2s, s) ===\n";
    for (int s = 1; s <= 5; ++s) {
        Digraph D = build_d_sink(2 * s, s);
        int m = D.n, g = min_qk_size(D), M = min_qk_1dom(D, 0);
        std::cout << "D_sink(" << 2 * s << "," << s << "): m=" << m << " g=" << g << " M=" << M
                  << " M-m/2=" << (M - m / 2.0) << " M+g-m=" << (M + g - m) << "\n";
    }

    std::cout << "\n=== Multi-hub D_sink(k, r_each, s) ===\n";
    for (int s = 2; s <= 4; ++s) {
        for (int k : {2, 4, 6}) {
            int r_each = (2 * s + k - 1) / k;
            Digraph D = build_multihub(k, r_each, s);
            if (D.n > 34) continue;
            int m = D.n, g = min_qk_size(D), M = min_qk_1dom(D, 0);
            std::cout << "MultiHub(k=" << k << ",r=" << r_each << ",s=" << s << "): m=" << m
                      << " g=" << g << " M=" << M << " M+g-m=" << (M + g - m)
                      << (M > m / 2 ? " [V1D-CE]" : "") << "\n";
        }
    }

    std::cout << "\n=== Seeded SA from D_sink(8,4) (m=25) & smaller m=15..25 optimizing M+g-m ===\n";
    std::mt19937_64 rng(31415926);
    // Start from D_sink(8,4) and mutate arcs to maximize M + g - m while keeping M > m/2!
    // Also try removing sinks/vertices (m = 19, 21, 23, 25) and allowing digons!
    for (int allow_digons : {0, 1}) {
        int best_mgm = -1000;
        int best_M = 0, best_g = 0, best_m = 0;
        Digraph best_D;
        for (int s_seed : {3, 4}) {
            for (int restart = 0; restart < 12; ++restart) {
                Digraph D = build_d_sink(2 * s_seed, s_seed);
                int m = D.n;
                // Randomize a few arcs on restart > 0
                for (int k = 0; k < restart * 3; ++k) {
                    int u = rng() % m, v = rng() % m;
                    if (u == v) continue;
                    if (!allow_digons && ((D.out[v] >> u) & 1ULL)) continue;
                    D.add_arc(u, v);
                }
                int g = min_qk_size(D), M = min_qk_1dom(D, 0);
                int sc = (M > m / 2 ? 200 : 0) + (M + g - m) * 10 + (M - m / 2) * 5;
                for (int it = 0; it < 200; ++it) {
                    if (M > m / 2 && (M + g - m) > best_mgm) {
                        best_mgm = M + g - m; best_M = M; best_g = g; best_m = m; best_D = D;
                    }
                    Digraph D2 = D;
                    int u = rng() % m, v = rng() % m;
                    if (u == v) continue;
                    if ((D2.out[u] >> v) & 1ULL) {
                        D2.del_arc(u, v);
                        if (!D2.source_free()) continue;
                    } else {
                        if (!allow_digons && ((D2.out[v] >> u) & 1ULL)) D2.del_arc(v, u);
                        if (!D2.source_free()) continue;
                        D2.add_arc(u, v);
                    }
                    int g2 = min_qk_size(D2), M2 = min_qk_1dom(D2, 0);
                    int sc2 = (M2 > m / 2 ? 200 : 0) + (M2 + g2 - m) * 10 + (M2 - m / 2) * 5;
                    if (sc2 >= sc || (rng() % 18 == 0)) {
                        D = std::move(D2); g = g2; M = M2; sc = sc2;
                    }
                }
            }
        }
        std::cout << "SA allow_digons=" << allow_digons << ": best V1D-CE has m=" << best_m
                  << " M=" << best_M << " g=" << best_g << " M+g-m=" << best_mgm << "\n";
        if (best_m > 0) {
            std::cout << "  masks=[";
            for (int i = 0; i < best_m; ++i) { if (i) std::cout << ","; std::cout << best_D.out[i]; }
            std::cout << "]\n";
        }
    }
    return 0;
}
