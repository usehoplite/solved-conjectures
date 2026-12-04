#include <bits/stdc++.h>
using namespace std;

// Exhaustive theorem prover for Case 3a of n = 8 oriented SC Delta^-(C) <= 3:
// Let C be a non-2-acyclic oriented SC Delta^-(C) <= 3 digraph on n = 8 with delta^-, delta^+ >= 2 and NOT 3-regular.
// Then C has a vertex v with d^+_C(v) = 2, say N^+_C(v) = {0, 1}.
// Let H = C - v (on vertices {0,1,2,3,4,5,6}):
//   - H is oriented, Delta^-(H) <= 3,
//   - d^-_H(0) <= 2, d^-_H(1) <= 2 (since v -> 0 and v -> 1 in C!),
//   - EVERY vertex w in {2,3,4,5,6} has d^-_H(w) = d^-_C(w) >= 2 (since v has no arcs to {2..6}!),
//   - EVERY vertex w in {0..6} has d^+_H(w) >= d^+_C(w) - 1 >= 1,
//   - Since C is NOT 2-acyclic, in EVERY 2-acyclic coloring of H, vertices 0 and 1 MUST receive DIFFERENT colors!
//     (Equivalently: there is NO 2-acyclic partition A1 u A2 of V(H) with {0, 1} <= A1!)
//
// Notice: If H is a minimal counterexample to having a same-color 2-acyclic coloring of {0,1},
// we can check ALL oriented digraphs H on {0..6} with:
//   - d^-_H(0) <= 2, d^-_H(1) <= 2,
//   - d^-_H(w) in {2, 3} for all w in {2,3,4,5,6},
//   - NO 2-acyclic partition A1 u A2 with {0, 1} <= A1!
//
// WAIT: Notice that adding arcs to H only makes 2-acyclic coloring HARDER (monotone!).
// So to find ALL such H, we can either:
//   (A) Enumerate ALL maximal ones (with d^-_H(0)=2, d^-_H(1)=2, d^-_H(2..6)=3, |A|=19!) — wait:
//       NO! Because adding an arc u->w is only allowed if w->u is not already present (oriented!).
//       Still, we can enumerate EVERY oriented H with d^-(0)<=2, d^-(1)<=2, d^-(2..6) in {2,3} directly!
//   Even faster: since adding arcs into {0,1} (up to d^-=2) or into {2..6} (up to d^-=3) when the pair is non-adjacent
//   only makes it harder, wait — we can ALSO prune by:
//   In any H where {0,1} cannot be monochromatic in a 2-acyclic coloring:
//   1. Since {0,1} <= A1 is forbidden, {0,1} can't be a 2-cycle (H is oriented!).
//   2. In particular, H[{2,3,4,5,6}] CANNOT be acyclic (if H[{2..6}] were acyclic, A1={0,1}, A2={2..6} would be a valid 2-acyclic coloring!!).
//   3. Even better: for EVERY w in {2..6} such that H[{2..6} \ {w}] is acyclic, H[{0,1,w}] MUST contain a directed 3-cycle!!
//      (Otherwise A1={0,1,w}, A2={2..6}\{w} is a valid 2-acyclic coloring with {0,1} <= A1!!)
//   4. We can check ALL oriented digraphs on {2,3,4,5,6} (only 5 vertices! At most 3^10 = 59,049, and up to S_5 isomorphism only 1,044 non-isomorphic oriented 5-vertex digraphs, and only those with a cycle!!)!
//
// WHOA!! STOP AND CHECK THAT!!
// Fixing the isomorphism class of H[{2,3,4,5,6}] (on 5 vertices, MUST contain a cycle, Delta^- <= 3):
// How many non-isomorphic 5-vertex oriented digraphs have a cycle and Delta^- <= 3? Probably ~300!!
// Wait: let's count them AND enumerate all extensions to {0, 1} with d^-_H(0)<=2, d^-_H(1)<=2, d^-_H(2..6) in {2,3}!!
// Actually, we can make it 100% EXACT and FAST:
// First, enumerate all non-isomorphic 5-vertex oriented digraphs G5 with Delta^-(G5) <= 3 that are NOT acyclic!
// Wait: in G5 = H[{2,3,4,5,6}], EVERY vertex w in {2..6} has d^-_H(w) in {2, 3}, and can receive at most 2 arcs from {0, 1},
// so d^-_{G5}(w) can be 0, 1, 2, or 3 (as long as d^-_H(w) <= 3).
// And there are only 2*5 + 1 = 11 pairs involving {0, 1} (5 pairs (0,w), 5 pairs (1,w), 1 pair (0,1))!
// Wait: 3^11 = 177,147, and with d^-_H(0)<=2, d^-_H(1)<=2, and d^-_H(w) in {2,3}, it's TINY!

struct Digraph {
    int n;
    uint16_t out[8], in[8];
    Digraph(int n = 0) : n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    inline void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    inline void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    inline bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
};

inline bool is_acyclic_mask(const uint16_t in_adj[8], uint16_t mask) {
    uint16_t rem = mask;
    while (rem) {
        uint16_t srcs = 0, m = rem;
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            if ((in_adj[v] & rem) == 0) srcs |= (1u << v);
        }
        if (!srcs) return false;
        rem &= ~srcs;
    }
    return true;
}

// Check if there exists a 2-acyclic partition A1 u A2 of {0..6} with {0, 1} <= A1
inline bool has_same_color_01(const uint16_t in_adj[8]) {
    // A1 = {0, 1} | S where S <= {2,3,4,5,6}, A2 = {2,3,4,5,6} \ S
    for (uint16_t s = 0; s < 32; ++s) {
        uint16_t a1 = 3u | (s << 2);
        uint16_t a2 = ((~s) & 31u) << 2;
        if (is_acyclic_mask(in_adj, a2) && is_acyclic_mask(in_adj, a1)) return true;
    }
    return false;
}

// Canonical form of a 5-vertex oriented digraph (10 pairs, 2 bits each -> uint32_t)
uint32_t canon5(const uint16_t out5[5]) {
    int p[5] = {0, 1, 2, 3, 4};
    uint32_t best = UINT32_MAX;
    do {
        uint32_t code = 0;
        int bit = 0;
        for (int i = 0; i < 5; ++i) {
            for (int j = i + 1; j < 5; ++j) {
                int u = p[i], v = p[j];
                uint32_t val = 0;
                if ((out5[u] >> v) & 1u) val = 1;
                else if ((out5[v] >> u) & 1u) val = 2;
                code |= (val << bit);
                bit += 2;
            }
        }
        if (code < best) best = code;
    } while (next_permutation(p, p + 5));
    return best;
}

int main() {
    // Step 1: Enumerate all non-isomorphic 5-vertex oriented digraphs G5 with Delta^-(G5) <= 3 and NOT acyclic!
    // Also notice: in H, every w in {2..6} has d^-_H(w) >= 2 and receives <= 2 arcs from {0,1},
    // and d^-_H(w) <= 3. So d^-_{G5}(w) <= 3 is the only constraint on G5!
    unordered_set<uint32_t> seen;
    vector<array<uint16_t, 5>> g5_list;
    vector<pair<int,int>> pairs5;
    for (int i = 0; i < 5; ++i)
        for (int j = i + 1; j < 5; ++j)
            pairs5.push_back({i, j});

    uint16_t out5[5] = {}, in5[5] = {};
    int ind5[5] = {};
    function<void(int)> gen5 = [&](int idx) {
        if (idx == 10) {
            // Must NOT be acyclic!
            uint16_t tmp_in[8] = {};
            for (int i = 0; i < 5; ++i) tmp_in[i] = in5[i];
            if (is_acyclic_mask(tmp_in, 31u)) return;
            uint32_t c = canon5(out5);
            if (seen.insert(c).second) {
                array<uint16_t, 5> arr;
                for (int i = 0; i < 5; ++i) arr[i] = out5[i];
                g5_list.push_back(arr);
            }
            return;
        }
        auto [u, v] = pairs5[idx];
        // Option 0: no arc
        gen5(idx + 1);
        // Option 1: u -> v
        if (ind5[v] < 3) {
            out5[u] |= (1u << v); in5[v] |= (1u << u); ind5[v]++;
            gen5(idx + 1);
            out5[u] &= ~(1u << v); in5[v] &= ~(1u << u); ind5[v]--;
        }
        // Option 2: v -> u
        if (ind5[u] < 3) {
            out5[v] |= (1u << u); in5[u] |= (1u << v); ind5[u]++;
            gen5(idx + 1);
            out5[v] &= ~(1u << u); in5[u] &= ~(1u << v); ind5[u]--;
        }
    };
    gen5(0);
    cout << "Non-isomorphic non-acyclic 5-vertex oriented digraphs (Delta^-<=3): " << g5_list.size() << "\n";

    // Step 2: For each G5, check ALL extensions to vertices {0, 1} (with G5 on {2,3,4,5,6}):
    // Constraints on H:
    //   - oriented,
    //   - d^-_H(0) <= 2, d^-_H(1) <= 2,
    //   - d^-_H(w) in {2, 3} for all w in {2..6},
    //   - NO 2-acyclic partition with {0, 1} <= A1!
    // Symmetry between 0 and 1: on pair (0, 1), only need {no arc, 0 -> 1} (since 1 -> 0 is symmetric by swapping 0,1!).
    // Even better pruning! Precompute for G5 all masks s <= 31 such that G5[{2..6}\s] is acyclic!
    // Notice: if for some s (with G5[{2..6}\s] acyclic), H[{0,1} u s] is acyclic, then H FAILS (it HAS a same-color 01 coloring)!
    // In particular, for EVERY minimal feedback vertex set s of G5 (usually size 1 or 2!), H[{0,1} u s] MUST contain a cycle!
    long long total_H_checked = 0;
    long long total_forced_01 = 0;
    long long total_C8_non2ac = 0;
    long long total_C8_no2cov = 0;

    for (size_t gi = 0; gi < g5_list.size(); ++gi) {
        const auto& g5 = g5_list[gi];
        uint16_t base_in[8] = {}, base_out[8] = {};
        int base_ind[8] = {};
        for (int i = 0; i < 5; ++i) {
            for (int j = 0; j < 5; ++j) {
                if ((g5[i] >> j) & 1u) {
                    base_out[i + 2] |= (1u << (j + 2));
                    base_in[j + 2] |= (1u << (i + 2));
                    base_ind[j + 2]++;
                }
            }
        }
        // Precompute all FVS masks s of G5 (i.e. G5[{2..6} \ s] is acyclic), ordered by popcount!
        vector<uint16_t> fvs_masks;
        for (uint16_t s = 1; s < 32; ++s) {
            uint16_t a2 = ((~s) & 31u) << 2;
            if (is_acyclic_mask(base_in, a2)) fvs_masks.push_back(s);
        }
        sort(fvs_masks.begin(), fvs_masks.end(), [](uint16_t a, uint16_t b) {
            return __builtin_popcount(a) < __builtin_popcount(b);
        });
        // Keep only inclusion-minimal FVS masks for ultra-fast pruning!
        vector<uint16_t> min_fvs;
        for (uint16_t s : fvs_masks) {
            bool sub = false;
            for (uint16_t m : min_fvs) if ((s & m) == m) { sub = true; break; }
            if (!sub) min_fvs.push_back(s);
        }
        // Note: if EVERY s in min_fvs has a cycle in H[{0,1} u s], then EVERY FVS has a cycle!
        // Wait: TRUE! Because if s' supseteq s and H[{0,1} u s] has a cycle, then H[{0,1} u s'] ALSO has that cycle!
        // SO: has_same_color_01(H) == FALSE  <==>  FOR ALL s in min_fvs, H[{0,1} u s] HAS A CYCLE!!
        // CHECK THAT EQUIVALENCE!
        // (=>) If no same-color 01 coloring, then for every s in min_fvs, A2 = {2..6}\s is acyclic, so A1 = {0,1} u s MUST have a cycle!
        // (<=) If some s0 has A2 = {2..6}\s0 acyclic, then s0 is an FVS of G5, so s0 supseteq some s in min_fvs;
        //      since H[{0,1} u s] has a cycle, H[{0,1} u s0] ALSO has that cycle!
        // 100% EXACT EQUIVALENCE!!

        // Even better: if min_fvs contains a singleton {w} (i.e. G5 - w is acyclic!),
        // then H[{0, 1, w}] MUST be a directed 3-cycle! (Only 2 orientations: 0->1->w->0 or 1->0->w->1!)
        // That forces an arc between 0 and 1!
        uint16_t single_fvs = 0;
        for (uint16_t s : min_fvs) if (__builtin_popcount(s) == 1) single_fvs |= s;

        // Pairs to assign: (0, 1) first (2 options: no arc, or 0->1 by symmetry),
        // then for each w in 2..6: (0, w) and (1, w).
        // Actually, if single_fvs != 0, then (0, 1) MUST have an arc (0 -> 1 by symmetry),
        // AND for every w in single_fvs, we MUST have 1 -> w and w -> 0!!
        uint16_t cur_in[8], cur_out[8];
        int cur_ind[8];
        memcpy(cur_in, base_in, sizeof(base_in));
        memcpy(cur_out, base_out, sizeof(base_out));
        memcpy(cur_ind, base_ind, sizeof(base_ind));

        // Helper to check all min_fvs
        auto check_all_fvs = [&]() {
            for (uint16_t s : min_fvs) {
                if (is_acyclic_mask(cur_in, 3u | (s << 2))) return false;
            }
            return true;
        };

        // Recursive assignment over w = 2..6
        // For each w: assign pair (0, w) and pair (1, w) subject to:
        //   cur_ind[w] in {2, 3} after both, cur_ind[0] <= 2, cur_ind[1] <= 2.
        function<void(int)> dfs_w = [&](int w) {
            if (w == 7) {
                total_H_checked++;
                if (check_all_fvs()) {
                    total_forced_01++;
                    // Verify with full has_same_color_01 just to be 1000% sure!
                    assert(!has_same_color_01(cur_in));
                    // Check ALL valid ways to attach vertex 7 with N^+(7) = {0, 1}, d^-(7) in {2, 3}, 0,1 not in N^-(7)!
                    // (Wait: C has delta^- >= 2, delta^+ >= 2, oriented, so N^-(7) <= {2,3,4,5,6}, |N^-(7)| in {2,3}!)
                    for (uint16_t in7 = 0; in7 < 32; ++in7) {
                        int pc = __builtin_popcount(in7);
                        if (pc < 2 || pc > 3) continue;
                        // Build C on 8 vertices
                        uint16_t cin8[8], cout8[8];
                        memcpy(cin8, cur_in, sizeof(cur_in));
                        memcpy(cout8, cur_out, sizeof(cur_out));
                        cout8[7] = 3u; // 7 -> 0, 7 -> 1
                        cin8[0] |= (1u << 7);
                        cin8[1] |= (1u << 7);
                        cin8[7] = (in7 << 2);
                        for (int u = 0; u < 5; ++u) if ((in7 >> u) & 1u) cout8[u + 2] |= (1u << 7);
                        // Check delta^-(C) >= 2, delta^+(C) >= 2
                        bool deg_ok = true;
                        for (int u = 0; u < 8; ++u) {
                            if (__builtin_popcount(cin8[u]) < 2 || __builtin_popcount(cout8[u]) < 2) { deg_ok = false; break; }
                        }
                        if (!deg_ok) continue;
                        // Check if C is non-2-acyclic!
                        bool is2ac = false;
                        for (uint16_t s = 0; s < 128; ++s) {
                            uint16_t a1 = (s << 1) | 1u;
                            uint16_t a2 = 255u & ~a1;
                            if (is_acyclic_mask(cin8, a1) && is_acyclic_mask(cin8, a2)) { is2ac = true; break; }
                        }
                        if (is2ac) continue;
                        total_C8_non2ac++;
                        // Check 2-Disjoint-QK N^+-Cover of C!
                        vector<uint16_t> qks;
                        auto nplus_cl = [&](uint16_t S) {
                            uint16_t r = S, m = S;
                            while (m) { int u = __builtin_ctz(m); m &= m - 1; r |= cout8[u]; }
                            return r;
                        };
                        function<void(uint16_t, uint16_t)> enum_q = [&](uint16_t ch, uint16_t av) {
                            uint16_t c1 = nplus_cl(ch);
                            if (nplus_cl(c1) == 255u) qks.push_back(ch);
                            uint16_t cur = av;
                            while (cur) {
                                int u = __builtin_ctz(cur); cur &= cur - 1;
                                uint16_t fb = (1u << u) | cout8[u] | cin8[u];
                                enum_q(ch | (1u << u), cur & ~fb);
                            }
                        };
                        enum_q(0, 255u);
                        bool has2 = false;
                        for (size_t i = 0; i < qks.size() && !has2; ++i) {
                            uint16_t c1 = nplus_cl(qks[i]);
                            for (size_t j = i + 1; j < qks.size(); ++j)
                                if ((qks[i] & qks[j]) == 0 && (c1 | nplus_cl(qks[j])) == 255u) { has2 = true; break; }
                        }
                        if (!has2) total_C8_no2cov++;
                    }
                }
                return;
            }
            int need_min = max(0, 2 - cur_ind[w]);
            int need_max = 3 - cur_ind[w];
            if (need_min > 2 || need_max < 0) return;
            bool is_sfvs = ((single_fvs >> (w - 2)) & 1u) != 0;
            // Try all 3x3 = 9 combinations of (0, w) and (1, w):
            // state: 0 = none, 1 = i -> w, 2 = w -> i
            for (int s0 = 0; s0 < 3; ++s0) {
                if (s0 == 2 && cur_ind[0] >= 2) continue;
                if (is_sfvs && s0 != 2) continue; // since 0->1, 3-cycle {0,1,w} requires 1->w and w->0!
                for (int s1 = 0; s1 < 3; ++s1) {
                    if (s1 == 2 && cur_ind[1] >= 2) continue;
                    if (is_sfvs && s1 != 1) continue;
                    int added_w = (s0 == 1) + (s1 == 1);
                    if (added_w < need_min || added_w > need_max) continue;
                    // Apply
                    if (s0 == 1) { cur_out[0] |= (1u << w); cur_in[w] |= 1u; cur_ind[w]++; }
                    else if (s0 == 2) { cur_out[w] |= 1u; cur_in[0] |= (1u << w); cur_ind[0]++; }
                    if (s1 == 1) { cur_out[1] |= (1u << w); cur_in[w] |= 2u; cur_ind[w]++; }
                    else if (s1 == 2) { cur_out[w] |= 2u; cur_in[1] |= (1u << w); cur_ind[1]++; }
                    // Early prune: check any min_fvs whose vertices are all <= w!
                    uint16_t done_mask = (1u << (w - 1)) - 1;
                    bool pruned = false;
                    for (uint16_t s : min_fvs) {
                        if ((s & ~done_mask) == 0) {
                            if (is_acyclic_mask(cur_in, 3u | (s << 2))) { pruned = true; break; }
                        }
                    }
                    if (!pruned) dfs_w(w + 1);
                    // Undo
                    if (s0 == 1) { cur_out[0] &= ~(1u << w); cur_in[w] &= ~1u; cur_ind[w]--; }
                    else if (s0 == 2) { cur_out[w] &= ~1u; cur_in[0] &= ~(1u << w); cur_ind[0]--; }
                    if (s1 == 1) { cur_out[1] &= ~(1u << w); cur_in[w] &= ~2u; cur_ind[w]--; }
                    else if (s1 == 2) { cur_out[w] &= ~2u; cur_in[1] &= ~(1u << w); cur_ind[1]--; }
                }
            }
        };

        // Option A for (0, 1): no arc (only valid if single_fvs == 0)
        if (single_fvs == 0) {
            dfs_w(2);
        }
        // Option B for (0, 1): 0 -> 1 (d^-(1) increases by 1, so cur_ind[1] becomes 1 <= 2)
        cur_out[0] |= 2u; cur_in[1] |= 1u; cur_ind[1]++;
        dfs_w(2);
        cur_out[0] &= ~2u; cur_in[1] &= ~1u; cur_ind[1]--;
    }

    cout << "=== EXHAUSTIVE n=8 CASE 3a (d^+(v)=2, delta^-,delta^+>=2, Delta^-<=3) ===\n";
    cout << "  total_H_checked (after pruning) = " << total_H_checked << "\n";
    cout << "  total_forced_01 (H7 with no same-color 01) = " << total_forced_01 << "\n";
    cout << "  total_C8_non2ac (non-2-acyclic C8 found)   = " << total_C8_non2ac << "\n";
    cout << "  total_C8_no2cov (WITHOUT 2-Disj-QK N+-Cov) = " << total_C8_no2cov << "\n";
    return 0;
}
