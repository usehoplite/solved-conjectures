#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_sf() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    bool is_sc() const {
        if (n <= 1) return true;
        uint32_t vis = 1u, q = 1u;
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            uint32_t nxt = out[u] & ~vis;
            vis |= nxt; q |= nxt;
        }
        if (vis != ((1u << n) - 1u)) return false;
        vis = 1u; q = 1u;
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            uint32_t nxt = in[u] & ~vis;
            vis |= nxt; q |= nxt;
        }
        return vis == ((1u << n) - 1u);
    }
};

bool is_acyclic(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask;
    while (rem) {
        uint32_t sources = 0;
        for (uint32_t m = rem; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            if ((D.in[v] & rem) == 0) sources |= (1u << v);
        }
        if (!sources) return false;
        rem &= ~sources;
    }
    return true;
}

uint32_t dag_kernel(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask;
    uint32_t K = 0;
    while (rem) {
        uint32_t srcs = 0;
        for (uint32_t m = rem; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            if ((D.in[v] & rem) == 0) srcs |= (1u << v);
        }
        K |= srcs;
        uint32_t covered = srcs;
        for (uint32_t m = srcs; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            covered |= (D.out[v] & rem);
        }
        rem &= ~covered;
    }
    return K;
}

uint32_t n_plus_closed(const Digraph& D, uint32_t S) {
    uint32_t res = S;
    for (uint32_t m = S; m; m &= m - 1) res |= D.out[__builtin_ctz(m)];
    return res;
}
uint32_t n_minus_open(const Digraph& D, uint32_t S) {
    uint32_t res = 0;
    for (uint32_t m = S; m; m &= m - 1) res |= D.in[__builtin_ctz(m)];
    return res;
}
uint32_t n_plus2_closed(const Digraph& D, uint32_t S) {
    return n_plus_closed(D, n_plus_closed(D, S));
}
bool is_indep(const Digraph& D, uint32_t S) {
    for (uint32_t m = S; m; m &= m - 1) {
        if (D.out[__builtin_ctz(m)] & S) return false;
    }
    return true;
}
bool is_strong_p(const Digraph& D, uint32_t Q1, uint32_t Q2) {
    uint32_t all = (1u << D.n) - 1u;
    if (Q1 & Q2) return false;
    if (!is_indep(D, Q1) || !is_indep(D, Q2)) return false;
    if ((n_plus_closed(D, Q1) | n_plus_closed(D, Q2)) != all) return false;
    if (n_plus2_closed(D, Q1) != all || n_plus2_closed(D, Q2) != all) return false;
    return true;
}

bool is_min_fvs(const Digraph& D, uint32_t V1) {
    uint32_t all = (1u << D.n) - 1u;
    uint32_t V2 = all ^ V1;
    if (!is_acyclic(D, V2)) return false;
    for (uint32_t m = V1; m; m &= m - 1) {
        int v = __builtin_ctz(m);
        if (is_acyclic(D, V2 | (1u << v))) return false;
    }
    return true;
}

// Check V1 <= N^+(V2)
bool v1_in_covered_by_v2(const Digraph& D, uint32_t V1) {
    uint32_t V2 = ((1u << D.n) - 1u) ^ V1;
    for (uint32_t m = V1; m; m &= m - 1) {
        int v = __builtin_ctz(m);
        if ((D.in[v] & V2) == 0) return false;
    }
    return true;
}

// General Thm 3.3 on ANY 2-dicoloring (V1, V2) with V1 <= N^+(V2)
bool test_thm33_gen(const Digraph& D, uint32_t V1, uint32_t& K1star, uint32_t& K2, uint32_t& U) {
    uint32_t all = (1u << D.n) - 1u;
    uint32_t V2 = all ^ V1;
    uint32_t K1 = dag_kernel(D, V1);
    K2 = dag_kernel(D, V2);
    uint32_t W = V2 & ~(K2 | n_plus_closed(D, K1) | n_minus_open(D, K1));
    uint32_t KW = dag_kernel(D, W);
    K1star = K1 | KW;
    U = all & ~n_plus2_closed(D, K1star);
    return is_strong_p(D, K1star, K2);
}

// Deterministic repair algorithm starting from ANY 2-dicoloring (V1, V2) with V1 <= N^+(V2):
// Idea A (Swap-and-Grow): Try Thm 3.3 on (V1, V2). If U != 0:
//   Try moving a vertex x in U (or in N^-(U) \cap V2, or ANY x in V2) into V1,
//   preserving D[V1 U {x}] acyclic AND V1 U {x} <= N^+(V2 \ {x})!
//   Wait: moving x from V2 to V1 strictly increases |V1|, so terminates in <= n steps!
// Idea B (Minimal-FVS Flip): Starting from a 2-dicoloring (V1, V2):
//   Step 1: Shrink V1 to a minimal FVS (moving unnecessary vertices to V2 while V2 stays acyclic).
//   Step 2: Try Thm 3.3 on (V1, V2). If fails, try swapping V1 <-> V2 and shrinking!
//   Step 3: Try greedily growing V1 with vertices from U (or V2) that keep D[V1] acyclic and V1 <= N^+(V2)!
bool run_repair_grow(const Digraph& D, uint32_t V1_init, uint32_t& outQ1, uint32_t& outQ2) {
    uint32_t all = (1u << D.n) - 1u;
    uint32_t V1 = V1_init;
    // First ensure V1 <= N^+(V2) by moving any v in V1 with N^-(v) <= V1 to V2 if possible
    for (int step = 0; step <= D.n; step++) {
        uint32_t K1s, K2, U;
        if (v1_in_covered_by_v2(D, V1) && test_thm33_gen(D, V1, K1s, K2, U)) {
            outQ1 = K1s; outQ2 = K2;
            return true;
        }
        // Pick a vertex x in V2 to move to V1:
        // Priority 1: x in U
        // Priority 2: x in N^-(U) \cap V2
        // Priority 3: x in K2 \ (N^+[K1] U N^-(K1))
        uint32_t V2 = all ^ V1;
        uint32_t cands[3] = {
            U & V2,
            n_minus_open(D, U) & V2,
            V2
        };
        bool moved = false;
        for (int p = 0; p < 3 && !moved; p++) {
            for (uint32_t m = cands[p]; m; m &= m - 1) {
                int x = __builtin_ctz(m);
                uint32_t nV1 = V1 | (1u << x);
                if (is_acyclic(D, nV1) && v1_in_covered_by_v2(D, nV1)) {
                    V1 = nV1;
                    moved = true;
                    break;
                }
            }
        }
        if (!moved) break;
    }
    return false;
}

// Idea C: Direct K2-Steal / Q1-Augment without changing 2-dicoloring!
// Given (V1, V2) with V1 <= N^+(V2), K1* and K2:
// If U != 0, can we move a vertex x in K2 (non-adjacent to K1*) into K1*?
bool run_k2_steal(const Digraph& D, uint32_t V1, uint32_t& outQ1, uint32_t& outQ2) {
    uint32_t K1s, K2, U;
    if (test_thm33_gen(D, V1, K1s, K2, U)) { outQ1 = K1s; outQ2 = K2; return true; }
    // Try moving 1 vertex from K2 to K1*
    for (uint32_t m = K2; m; m &= m - 1) {
        int x = __builtin_ctz(m);
        uint32_t Q1 = K1s | (1u << x);
        uint32_t Q2 = K2 & ~(1u << x);
        if (is_strong_p(D, Q1, Q2)) { outQ1 = Q1; outQ2 = Q2; return true; }
    }
    return false;
}

// Idea D: Direct Iterative Mutual-Kernel / Alternate-Kernel!
// Start with ANY 2-dicoloring (V1, V2) of SF digraph D.
// Wait: what if we just look at D[V2] and D[V1] and see if ANY 2-dicoloring works with Thm 3.3 (without min-FVS, just V1 <= N^+(V2))?
bool exists_gen_thm33(const Digraph& D) {
    uint32_t all = (1u << D.n) - 1u;
    for (uint32_t V1 = 1; V1 < all; V1++) {
        uint32_t V2 = all ^ V1;
        if (!is_acyclic(D, V1) || !is_acyclic(D, V2)) continue;
        if (!v1_in_covered_by_v2(D, V1)) continue;
        uint32_t K1s, K2, U;
        if (test_thm33_gen(D, V1, K1s, K2, U)) return true;
    }
    return false;
}

// Generate a random 2-dicolorable SF digraph (general: arbitrary degree, optional digons!)
Digraph gen_rand_2dicol_sf(int n, bool allow_digons, mt19937& rng) {
    while (true) {
        Digraph D(n);
        // Partition into A and B randomly, each acyclic (topological order 0..k-1 and k..n-1)
        int k = 1 + (rng() % (n - 1));
        // Internal arcs within A (only i < j)
        int p_int = 20 + (rng() % 60);
        int p_cross = 20 + (rng() % 60);
        for (int i = 0; i < k; i++)
            for (int j = i + 1; j < k; j++)
                if ((int)(rng() % 100) < p_int) D.add_arc(i, j);
        for (int i = k; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if ((int)(rng() % 100) < p_int) D.add_arc(i, j);
        // Cross arcs between A and B
        for (int i = 0; i < k; i++) {
            for (int j = k; j < n; j++) {
                if (allow_digons) {
                    if ((int)(rng() % 100) < p_cross) D.add_arc(i, j);
                    if ((int)(rng() % 100) < p_cross) D.add_arc(j, i);
                } else {
                    int r = rng() % 100;
                    if (r < p_cross / 2) D.add_arc(i, j);
                    else if (r < p_cross) D.add_arc(j, i);
                }
            }
        }
        if (D.is_sf()) return D;
    }
}

uint64_t canon6(const Digraph& D) {
    int p[6] = {0,1,2,3,4,5};
    uint64_t best = UINT64_MAX;
    do {
        uint64_t code = 0;
        for (int i = 0; i < 6; i++) {
            uint32_t o = D.out[p[i]];
            for (int j = 0; j < 6; j++) {
                if ((o >> p[j]) & 1u) code |= (1ULL << (i*6 + j));
            }
        }
        if (code < best) best = code;
    } while (next_permutation(p, p+6));
    return best;
}

int main() {
    // 1. Test on ALL 638 n=6 OriSC Delta^+<=2
    vector<pair<int,int>> pairs6;
    for (int i = 0; i < 6; i++) for (int j = i+1; j < 6; j++) pairs6.push_back({i, j});
    unordered_set<uint64_t> seen;
    vector<Digraph> graphs6;
    int out_deg[6] = {0};
    Digraph cur(6);
    function<void(int)> dfs6 = [&](int idx) {
        if (idx == 15) {
            if (!cur.is_sf() || !cur.is_sc()) return;
            if (seen.insert(canon6(cur)).second) graphs6.push_back(cur);
            return;
        }
        int u = pairs6[idx].first, v = pairs6[idx].second;
        dfs6(idx + 1);
        if (out_deg[u] < 2) {
            out_deg[u]++; cur.out[u] |= (1u << v); cur.in[v] |= (1u << u);
            dfs6(idx + 1);
            cur.out[u] &= ~(1u << v); cur.in[v] &= ~(1u << u); out_deg[u]--;
        }
        if (out_deg[v] < 2) {
            out_deg[v]++; cur.out[v] |= (1u << u); cur.in[u] |= (1u << v);
            dfs6(idx + 1);
            cur.out[v] &= ~(1u << u); cur.in[u] &= ~(1u << v); out_deg[v]--;
        }
    };
    dfs6(0);

    int pass_gen_t33 = 0, pass_grow_from_1_mfvs = 0, pass_steal_from_1_mfvs = 0, pass_grow_any_mfvs = 0;
    int pass_swap_only = 0;
    for (const auto& D : graphs6) {
        if (exists_gen_thm33(D)) pass_gen_t33++;
        // Pick ONE deterministic minimal FVS (greedy V2 in order 0..n-1)
        uint32_t V2 = 0;
        for (int v = 0; v < 6; v++) if (is_acyclic(D, V2 | (1u << v))) V2 |= (1u << v);
        uint32_t V1 = 63u ^ V2;
        uint32_t Q1, Q2;
        bool ok_grow = run_repair_grow(D, V1, Q1, Q2);
        if (ok_grow) pass_grow_from_1_mfvs++;
        if (run_k2_steal(D, V1, Q1, Q2)) pass_steal_from_1_mfvs++;

        // Also check: starting from ANY minimal FVS, does grow work?
        bool all_ok = true;
        for (uint32_t mV1 = 1; mV1 < 63; mV1++) {
            if (is_min_fvs(D, mV1) && is_acyclic(D, mV1)) {
                if (!run_repair_grow(D, mV1, Q1, Q2)) { all_ok = false; break; }
            }
        }
        if (all_ok) pass_grow_any_mfvs++;

        // Check swap: either (V1, V2) or shrink(V2) works
        uint32_t K1s, K2, U;
        bool ok_sw = test_thm33_gen(D, V1, K1s, K2, U);
        if (!ok_sw) {
            // Grow V1 into V1' (keeping acyclic) so V2' = V\V1' is minimal FVS
            uint32_t nV1 = V1;
            for (int v = 0; v < 6; v++) if (!((nV1 >> v) & 1u) && is_acyclic(D, nV1 | (1u << v))) nV1 |= (1u << v);
            uint32_t nV2 = 63u ^ nV1;
            ok_sw = test_thm33_gen(D, nV2, K1s, K2, U);
        }
        if (ok_sw) pass_swap_only++;
    }
    cout << "[n=6 OriSC Delta^+<=2 (638)] exists_gen_Thm33=" << pass_gen_t33
         << ", 1-minFVS+Grow=" << pass_grow_from_1_mfvs
         << ", ALL-minFVS+Grow=" << pass_grow_any_mfvs
         << ", 1-minFVS+K2Steal=" << pass_steal_from_1_mfvs
         << ", 1-minFVS+Swap=" << pass_swap_only << "\n";

    // 2. Test on general 2-dicolorable SF digraphs (arbitrary degree, WITH and WITHOUT digons!)
    mt19937 rng(12345);
    for (bool digons : {false, true}) {
        for (int n : {6, 8, 10, 12, 14}) {
            int N = 500;
            int p_t33_1 = 0, p_grow_1 = 0, p_grow_swap = 0, p_20 = 0, p_steal_1 = 0;
            int no_minfvs_t33 = 0;
            for (int t = 0; t < N; t++) {
                Digraph D = gen_rand_2dicol_sf(n, digons, rng);
                // Use the planted 2-dicoloring: shrink A to minimal FVS V1 (grow B to maximal acyclic V2)
                // Wait: we don't even need planted! Just take the planted split, grow V2 to max acyclic.
                uint32_t all = (1u << n) - 1u;
                // Find k from planted: actually just find a 2-dicoloring by growing from planted?
                // Let's do better: find minimal FVS from planted B! Wait: we didn't return k, let's check both:
                // Pick a random minimal FVS that is acyclic, or find one from vertices 0..n-1
                uint32_t V1 = 0, V2 = 0;
                // Since 0..k-1 and k..n-1 are acyclic, find k where both [0,k) and [k,n) are acyclic!
                for (int k = 1; k < n; k++) {
                    uint32_t A = (1u << k) - 1u;
                    uint32_t B = all ^ A;
                    if (is_acyclic(D, A) && is_acyclic(D, B)) { V1 = A; V2 = B; break; }
                }
                // Shrink V1 to minimal FVS
                for (int v = 0; v < n; v++) {
                    if (((V1 >> v) & 1u) && is_acyclic(D, V2 | (1u << v))) {
                        V1 &= ~(1u << v); V2 |= (1u << v);
                    }
                }
                uint32_t K1s, K2, U, Q1, Q2;
                bool ok1 = test_thm33_gen(D, V1, K1s, K2, U);
                if (ok1) p_t33_1++;
                bool okg = run_repair_grow(D, V1, Q1, Q2);
                if (okg) p_grow_1++;
                if (run_k2_steal(D, V1, Q1, Q2)) p_steal_1++;

                // Try grow on (V1, V2) OR on swapped (shrink V2)
                bool okgs = okg;
                if (!okgs) {
                    uint32_t nV1 = V1, nV2 = V2;
                    for (int v = 0; v < n; v++) {
                        if (((nV2 >> v) & 1u) && is_acyclic(D, nV1 | (1u << v))) {
                            nV2 &= ~(1u << v); nV1 |= (1u << v);
                        }
                    }
                    okgs = run_repair_grow(D, nV2, Q1, Q2);
                }
                if (okgs) p_grow_swap++;

                // Try 20 random permutations of shrinking A->V1 or B->V2
                bool ok20 = okgs;
                for (int tr = 0; tr < 20 && !ok20; tr++) {
                    vector<int> ord(n); iota(ord.begin(), ord.end(), 0);
                    shuffle(ord.begin(), ord.end(), rng);
                    uint32_t rV2 = 0;
                    for (int v : ord) if (is_acyclic(D, rV2 | (1u << v))) rV2 |= (1u << v);
                    uint32_t rV1 = all ^ rV2;
                    if (is_acyclic(D, rV1) && run_repair_grow(D, rV1, Q1, Q2)) ok20 = true;
                }
                if (ok20) p_20++;
                if (!ok20 && n <= 8 && no_minfvs_t33 < 2) {
                    no_minfvs_t33++;
                    cout << "  [ESCAPER digons=" << digons << " n=" << n << " exists_gen=" << exists_gen_thm33(D) << "]\n";
                }
            }
            cout << "[2-dicol SF digons=" << digons << " n=" << n << "] "
                 << "T3.3=" << p_t33_1 << "/" << N
                 << ", +Grow=" << p_grow_1 << "/" << N
                 << ", +Grow+Swap=" << p_grow_swap << "/" << N
                 << ", +K2Steal=" << p_steal_1 << "/" << N
                 << ", 20-try=" << p_20 << "/" << N << "\n";
        }
    }
    return 0;
}
