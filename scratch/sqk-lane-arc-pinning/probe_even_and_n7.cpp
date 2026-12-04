#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    uint16_t out[16];
    uint16_t in[16];
};

static inline void compute_in(Digraph &g) {
    for (int i = 0; i < g.n; ++i) g.in[i] = 0;
    for (int i = 0; i < g.n; ++i) {
        uint16_t m = g.out[i];
        while (m) {
            int j = __builtin_ctz(m);
            m &= m - 1;
            g.in[j] |= (1u << i);
        }
    }
}

static inline bool is_source_free(const Digraph &g) {
    for (int i = 0; i < g.n; ++i)
        if (g.in[i] == 0) return false;
    return true;
}

static inline void compute_r2(const Digraph &g, uint16_t r2[16], uint16_t r2_inv[16]) {
    for (int i = 0; i < g.n; ++i) r2_inv[i] = 0;
    for (int i = 0; i < g.n; ++i) {
        uint16_t cov = (1u << i) | g.out[i];
        uint16_t m = g.out[i];
        while (m) {
            int j = __builtin_ctz(m);
            m &= m - 1;
            cov |= g.out[j];
        }
        r2[i] = cov;
        uint16_t c = cov;
        while (c) {
            int j = __builtin_ctz(c);
            c &= c - 1;
            r2_inv[j] |= (1u << i);
        }
    }
}

static bool dfs_qk(int n, const uint16_t out[16], const uint16_t in[16],
                   const uint16_t r2[16], const uint16_t r2_inv[16],
                   uint16_t all_mask, int k, uint16_t covered, uint16_t avail,
                   uint16_t &chosen_out, uint16_t cur_chosen) {
    uint16_t uncov = all_mask & ~covered;
    if (uncov == 0) {
        chosen_out = cur_chosen;
        return true;
    }
    if (k == 0) return false;

    int best_cnt = 100;
    uint16_t best_cands = 0;
    uint16_t tmp = uncov;
    while (tmp) {
        int u = __builtin_ctz(tmp);
        tmp &= tmp - 1;
        uint16_t cands = r2_inv[u] & avail;
        int cnt = __builtin_popcount(cands);
        if (cnt == 0) return false;
        if (cnt < best_cnt) {
            best_cnt = cnt;
            best_cands = cands;
            if (cnt == 1) break;
        }
    }

    uint16_t c = best_cands;
    while (c) {
        int v = __builtin_ctz(c);
        c &= c - 1;
        uint16_t next_avail = avail & ~((1u << v) | out[v] | in[v]);
        if (dfs_qk(n, out, in, r2, r2_inv, all_mask, k - 1,
                   covered | r2[v], next_avail, chosen_out, cur_chosen | (1u << v))) {
            return true;
        }
    }
    return false;
}

static bool has_qk_le(const Digraph &g, int k) {
    uint16_t r2[16], r2_inv[16];
    compute_r2(g, r2, r2_inv);
    uint16_t all_mask = (1u << g.n) - 1;
    uint16_t w = 0;
    return dfs_qk(g.n, g.out, g.in, r2, r2_inv, all_mask, k, 0, all_mask, w, 0);
}

static int gamma_qk(const Digraph &g) {
    uint16_t r2[16], r2_inv[16];
    compute_r2(g, r2, r2_inv);
    uint16_t all_mask = (1u << g.n) - 1;
    uint16_t w = 0;
    for (int k = 1; k <= g.n; ++k) {
        if (dfs_qk(g.n, g.out, g.in, r2, r2_inv, all_mask, k, 0, all_mask, w, 0))
            return k;
    }
    return g.n + 1;
}

static string canonical_form(const Digraph &g) {
    int n = g.n;
    vector<pair<int,int>> sig(n);
    for (int i = 0; i < n; ++i)
        sig[i] = {__builtin_popcount(g.in[i]), __builtin_popcount(g.out[i])};
    map<pair<int,int>, vector<int>> groups;
    for (int i = 0; i < n; ++i) groups[sig[i]].push_back(i);
    vector<vector<int>> gvec;
    for (auto &kv : groups) gvec.push_back(kv.second);
    vector<int> best_adj, cur_perm;
    auto rec = [&](auto &&self, size_t gi) -> void {
        if (gi == gvec.size()) {
            int inv[16];
            for (int i = 0; i < n; ++i) inv[cur_perm[i]] = i;
            vector<int> adj(n, 0);
            for (int i = 0; i < n; ++i) {
                uint16_t m = g.out[cur_perm[i]];
                int mask = 0;
                while (m) {
                    int j = __builtin_ctz(m); m &= m - 1;
                    mask |= (1 << inv[j]);
                }
                adj[i] = mask;
            }
            if (best_adj.empty() || adj < best_adj) best_adj = adj;
            return;
        }
        auto v = gvec[gi];
        sort(v.begin(), v.end());
        do {
            for (int x : v) cur_perm.push_back(x);
            self(self, gi + 1);
            for (size_t k = 0; k < v.size(); ++k) cur_perm.pop_back();
        } while (next_permutation(v.begin(), v.end()));
    };
    rec(rec, 0);
    ostringstream oss;
    for (int i = 0; i < n; ++i) {
        if (i) oss << ",";
        oss << best_adj[i];
    }
    return oss.str();
}

static void print_arcs(const Digraph &g) {
    for (int u = 0; u < g.n; ++u) {
        uint16_t m = g.out[u];
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            cout << " " << u << "->" << v;
        }
    }
}

// Exhaustive n=7 tight arc-critical non-functional!
// WLOG 0->1 deletable, Q_e = {0, 1} in D-(0,1), 1->2->3 with 3 notin N++[0].
// Also NO 1->0, NO 0->2, NO 0->3, NO 1->3, NO 2->1.
// Furthermore, since gamma(D) = 3, |P_e| = 1 ({0}).
// Look at L_e = V \ N++[0]:
// Case 1: |L_e| = 1 (L_e = {3}). Then since {0, 2} cannot be a QK of size 2, we MUST have 2->0!
//   Wait: also {0, 3} cannot be a QK of size 2, so 3->0!
// Case 2: |L_e| >= 2. WLOG 4 in L_e as well (so 0 not-> 4, 1 not-> 4, and 4 in N++(1)).
// Let's just branch cleanly on (o0, o1, o2) and then (o3, o4, o5, o6) with strong pruning!
static void exhaustive_n7() {
    const int n = 7, h = 3;
    const uint16_t all_mask = 127;
    Digraph g{};
    g.n = n;
    set<string> seen;
    vector<Digraph> found;
    uint64_t tested = 0;

    // To avoid 3! symmetry on {4,5,6}, we can just note:
    // Either L_e = {3} (so 2->0 and 3->0 MUST hold!),
    // OR |L_e| >= 2, in which case WLOG 4 in L_e (so 0 not-> 4, 1 not-> 4, and either 2->4 or 1->5->4).
    // Actually let's split into those two exhaustive cases!
    for (int mode = 0; mode < 2; ++mode) {
        // mode 0: L_e = {3} => 2->0 and 3->0, AND {4,5,6} subset N++_D[0].
        // mode 1: {3, 4} subset L_e => 0 not-> 4, 1 not-> 4, and 4 not in N++_D[0], and 4 in N++_D(1).
        for (int s0 = 0; s0 < 8; ++s0) {
            uint16_t o0 = (1u << 1);
            if (s0 & 1) o0 |= (1u << 4);
            if (s0 & 2) o0 |= (1u << 5);
            if (s0 & 4) o0 |= (1u << 6);
            if (mode == 1 && (o0 & (1u << 4))) continue;
            g.out[0] = o0;

            for (int s1 = 0; s1 < 8; ++s1) {
                uint16_t o1 = (1u << 2);
                if (s1 & 1) o1 |= (1u << 4);
                if (s1 & 2) o1 |= (1u << 5);
                if (s1 & 4) o1 |= (1u << 6);
                if (mode == 1 && (o1 & (1u << 4))) continue;
                // In mode 1, 4 must be in N++(1), so either 2->4, or 5 in o1 (5->4), or 6 in o1 (6->4).
                g.out[1] = o1;

                for (int s2 = 0; s2 < 16; ++s2) {
                    uint16_t o2 = (1u << 3);
                    if (s2 & 1) o2 |= (1u << 0);
                    if (s2 & 2) o2 |= (1u << 4);
                    if (s2 & 4) o2 |= (1u << 5);
                    if (s2 & 8) o2 |= (1u << 6);
                    if (mode == 0 && !(o2 & (1u << 0))) continue; // 2->0 forced when L_e={3}
                    g.out[2] = o2;

                    // Precompute valid out-masks for 3, 4, 5, 6
                    vector<uint16_t> c[7];
                    for (int v = 3; v <= 6; ++v) {
                        for (uint16_t m = 0; m < 128; ++m) {
                            if (m & (1u << v)) continue;
                            if (v == 3 && mode == 0 && !(m & (1u << 0))) continue; // 3->0 forced
                            if ((o0 & (1u << v)) && (m & (1u << 3))) continue; // 3 not in N++[0]
                            if (mode == 1 && (o0 & (1u << v)) && (m & (1u << 4))) continue; // 4 not in N++[0]
                            if ((o1 & (1u << v)) && (m & (1u << 1))) continue; // no digon at 1
                            // Also no digon at 0 if indeg(0)>=2? Don't assume indeg(0)>=2 yet.
                            c[v].push_back(m);
                        }
                    }

                    // Wait: we can prune on Q_e = {0, 1} covering {4, 5, 6} in D-(0,1)!
                    // Notice {0, 1}'s 2-reach in D-(0,1) only depends on o_v for v in (o0\{1}) U o1!
                    // Wait: if o0 & {4,5,6} is small, most of {4,5,6} must be covered by o1/o2!
                    // Let's check which vertices in {4,5,6} can be covered by 0 or 1:
                    // Let's iterate o5, o6, o4, o3 with immediate checks!
                    for (uint16_t o5 : c[5]) {
                        g.out[5] = o5;
                        for (uint16_t o6 : c[6]) {
                            g.out[6] = o6;
                            // Check if 4 is in N++(1) in mode 1
                            uint16_t r2_1 = (1u << 1) | o1 | o2;
                            if (o1 & (1u << 5)) r2_1 |= o5;
                            if (o1 & (1u << 6)) r2_1 |= o6;
                            // Note: if 4 in o1 (mode 0 only), r2_1 will also get o4.
                            if (mode == 1 && !(r2_1 & (1u << 4))) continue;

                            uint16_t r2_0_no01_base = (1u << 0) | (o0 & ~(1u << 1));
                            if (o0 & (1u << 5)) r2_0_no01_base |= o5;
                            if (o0 & (1u << 6)) r2_0_no01_base |= o6;

                            // If 4 is NOT in o0 and NOT in o1, then r2_0_no01 | r2_1 is already final!
                            bool dep4 = ((o0 | o1) & (1u << 4)) != 0;
                            if (!dep4 && (((r2_0_no01_base | r2_1) & all_mask) != all_mask)) continue;

                            for (uint16_t o4 : c[4]) {
                                g.out[4] = o4;
                                if (dep4) {
                                    uint16_t r2_0 = r2_0_no01_base | ((o0 & (1u << 4)) ? o4 : 0);
                                    uint16_t r2_1f = r2_1 | ((o1 & (1u << 4)) ? o4 : 0);
                                    if (((r2_0 | r2_1f) & all_mask) != all_mask) continue;
                                }
                                // Mode 0 check: {4,5,6} must be in N++_D[0] = r2_0_no01 | (1<<1) | o1
                                if (mode == 0) {
                                    uint16_t r2_0D = r2_0_no01_base | ((o0 & (1u << 4)) ? o4 : 0) | (1u << 1) | o1;
                                    if ((r2_0D & ((1u << 4) | (1u << 5) | (1u << 6))) != ((1u << 4) | (1u << 5) | (1u << 6)))
                                        continue;
                                }
                                uint16_t has_in_no3 = o0 | o1 | o2 | o4 | o5 | o6;
                                uint16_t missing_in = all_mask & ~has_in_no3;

                                for (uint16_t o3 : c[3]) {
                                    if ((o3 & missing_in) != missing_in) continue;
                                    if (!((o3 | o4 | o5 | o6) & (1u << 1))) continue; // indeg(1) >= 2
                                    g.out[3] = o3;
                                    compute_in(g);
                                    bool bad_digon = false;
                                    for (int i = 0; i < n; ++i) {
                                        if (__builtin_popcount(g.in[i]) >= 2 && (g.in[i] & g.out[i])) {
                                            bad_digon = true; break;
                                        }
                                    }
                                    if (bad_digon) continue;
                                    tested++;
                                    if (has_qk_le(g, h - 1)) continue;
                                    // Check arc-criticality
                                    bool all_crit = true;
                                    Digraph tmp = g;
                                    for (int v = 0; v < n && all_crit; ++v) {
                                        if (__builtin_popcount(g.in[v]) < 2) continue;
                                        uint16_t m = g.in[v];
                                        while (m) {
                                            int u = __builtin_ctz(m); m &= m - 1;
                                            tmp.out[u] ^= (1u << v); tmp.in[v] ^= (1u << u);
                                            if (!has_qk_le(tmp, h - 1)) { all_crit = false; break; }
                                            tmp.out[u] ^= (1u << v); tmp.in[v] ^= (1u << u);
                                        }
                                    }
                                    if (all_crit) {
                                        string cf = canonical_form(g);
                                        if (seen.insert(cf).second) {
                                            found.push_back(g);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    cout << "=== Exhaustive n=7 (h=3) ===\n";
    cout << "Tested candidates: " << tested << ", unique non-isomorphic tight arc-critical: " << found.size() << "\n";
    for (auto &dg : found) {
        int arcs = 0, del = 0;
        for (int i = 0; i < n; ++i) {
            arcs += __builtin_popcount(dg.out[i]);
            if (__builtin_popcount(dg.in[i]) >= 2) del += __builtin_popcount(dg.in[i]);
        }
        cout << "  n=7 m=" << arcs << " del=" << del << " | arcs:";
        print_arcs(dg);
        cout << "\n";
    }
}

int main() {
    auto t0 = chrono::steady_clock::now();
    exhaustive_n7();
    auto t1 = chrono::steady_clock::now();
    cout << "Elapsed: " << chrono::duration_cast<chrono::milliseconds>(t1 - t0).count() << " ms\n";
    return 0;
}
