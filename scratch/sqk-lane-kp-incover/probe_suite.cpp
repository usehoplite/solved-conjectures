#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

using namespace std;

// Check if a 3-subset (a,b,c) is a directed 3-cycle in a tournament
static inline bool is_c3_tourn(int a, int b, int c, const uint16_t out_m[7]) {
    bool ab = (out_m[a] >> b) & 1;
    bool bc = (out_m[b] >> c) & 1;
    bool ca = (out_m[c] >> a) & 1;
    return (ab && bc && ca) || (!ab && !bc && !ca);
}

// Check if a 4-subset (mask of size 4) in a tournament is transitive (no C_3)
static inline bool is_trans4_tourn(int mask, const uint16_t out_m[7]) {
    int v[4], k = 0;
    for (int i = 0; i < 7; ++i)
        if ((mask >> i) & 1) v[k++] = i;
    // A 4-vertex tournament is transitive iff out-degrees inside mask are {0,1,2,3},
    // equivalently no two vertices have the same out-degree inside mask.
    int seen = 0;
    for (int i = 0; i < 4; ++i) {
        int d = __builtin_popcount(out_m[v[i]] & mask);
        if (seen & (1 << d)) return false;
        seen |= (1 << d);
    }
    return true;
}

// Exhaustive scan of all 2^21 = 2,097,152 labeled 7-vertex tournaments
void scan_7vertex_tournaments() {
    cout << "=== [1] Exhaustive scan of ALL 2^21 = 2,097,152 labeled 7-vertex tournaments ===\n";
    int pairs[21][2];
    int p = 0;
    for (int i = 0; i < 7; ++i)
        for (int j = i + 1; j < 7; ++j) {
            pairs[p][0] = i;
            pairs[p][1] = j;
            ++p;
        }

    // Precompute all 35 3-masks and 35 4-masks
    vector<int> masks3, masks4;
    for (int m = 0; m < 128; ++m) {
        int pc = __builtin_popcount(m);
        if (pc == 3) masks3.push_back(m);
        else if (pc == 4) masks4.push_back(m);
    }

    long long total = 1LL << 21;
    long long non_2kp = 0;
    long long no_trans4 = 0;
    long long non_2kp_has_trans4 = 0;
    long long non_2kp_has_trans4_fkp_gt2 = 0;

    for (long long bits = 0; bits < total; ++bits) {
        uint16_t out_m[7] = {0};
        for (int idx = 0; idx < 21; ++idx) {
            int u = pairs[idx][0], v = pairs[idx][1];
            if ((bits >> idx) & 1) out_m[u] |= (1 << v);
            else out_m[v] |= (1 << u);
        }

        // Check if 2-KP: must partition 7 = 4 + 3 (since any 5-tournament has a C3,
        // wait: 5-tournament ALWAYS has a C3? No! A transitive 5-tournament is KP!
        // If a 5-set is transitive, any 4-subset of it is transitive and the complement 3-set...
        // wait: if 5-set S is transitive and 2-set T=V\S is always KP, then S is transitive =>
        // picking any 4-subset S' of S and T' = T u {x} (size 3): could ALL 5 choices of x make T u {x} a C3?
        // Let's check 5+2 as well to be 100% exact!
        bool ok_2kp = false;
        int trans4_cnt = 0;
        int trans4_cover_cnt[7] = {0};
        vector<int> t4_list;
        for (int m4 : masks4) {
            if (is_trans4_tourn(m4, out_m)) {
                ++trans4_cnt;
                t4_list.push_back(m4);
                int m3 = 127 ^ m4;
                int v[3], k = 0;
                for (int i = 0; i < 7; ++i)
                    if ((m3 >> i) & 1) v[k++] = i;
                if (!is_c3_tourn(v[0], v[1], v[2], out_m)) {
                    ok_2kp = true;
                    break;
                }
            }
        }
        if (!ok_2kp) {
            // Also check 5+2, 6+1, 7+0 (i.e. transitive 5-set)
            for (int m = 0; m < 128 && !ok_2kp; ++m) {
                if (__builtin_popcount(m) == 5) {
                    int seen = 0;
                    bool tr = true;
                    for (int i = 0; i < 7; ++i) {
                        if ((m >> i) & 1) {
                            int d = __builtin_popcount(out_m[i] & m);
                            if (seen & (1 << d)) { tr = false; break; }
                            seen |= (1 << d);
                        }
                    }
                    if (tr) ok_2kp = true;
                }
            }
        }
        if (!ok_2kp) {
            ++non_2kp;
            if (trans4_cnt == 0) {
                ++no_trans4;
            } else {
                ++non_2kp_has_trans4;
                // Check if uniform or simple distribution over trans4 + trans3 covers every vertex >= 1/2
                // Even simpler: check if union of all trans4 covers all 7 vertices; if any vertex is NOT in any trans4,
                // can we still cover it with >= 1/2 using trans3? Yes, if other vertices are in enough trans4s!
                // Actually let's check if every vertex is in at least one trans4:
                for (int m4 : t4_list)
                    for (int i = 0; i < 7; ++i)
                        if ((m4 >> i) & 1) ++trans4_cover_cnt[i];
                int min_cov = 1000;
                for (int i = 0; i < 7; ++i) min_cov = min(min_cov, trans4_cover_cnt[i]);
                if (min_cov * 2 < trans4_cnt) {
                    ++non_2kp_has_trans4_fkp_gt2;
                }
            }
        }
    }
    cout << "Total 7-vertex tournaments: " << total << "\n";
    cout << "Non-2-KP: " << non_2kp << "\n";
    cout << "  - with NO transitive 4-subset (isomorphic to Paley_7; 7!/21 = 240): " << no_trans4 << "\n";
    cout << "  - non-2-KP WITH a transitive 4-subset: " << non_2kp_has_trans4 << "\n";
    cout << "  - of which uniform-over-trans4 misses >=1/2 on some vertex: " << non_2kp_has_trans4_fkp_gt2 << "\n";
}

// General digraph helpers for Pair-Split check
static inline bool is_indep(uint32_t mask, const uint32_t* out_m, int n) {
    uint32_t m = mask;
    while (m) {
        int u = __builtin_ctz(m);
        if (out_m[u] & mask) return false;
        m &= m - 1;
    }
    return true;
}

static inline bool is_qk(uint32_t f, uint32_t full, const uint32_t* out_m) {
    if (!is_indep(f, out_m, 32)) return false;
    uint32_t d1 = f, m = f;
    while (m) {
        int u = __builtin_ctz(m);
        d1 |= out_m[u];
        m &= m - 1;
    }
    uint32_t d2 = d1;
    m = d1;
    while (m) {
        int u = __builtin_ctz(m);
        d2 |= out_m[u];
        m &= m - 1;
    }
    return (d2 & full) == full;
}

void enum_qks_rec(int idx, int n, uint32_t cur, uint32_t forbid, const uint32_t* out_m, const uint32_t* in_m,
                  uint32_t full, vector<uint32_t>& qks) {
    if (idx == n) {
        if (is_qk(cur, full, out_m)) qks.push_back(cur);
        return;
    }
    enum_qks_rec(idx + 1, n, cur, forbid, out_m, in_m, full, qks);
    if (!((forbid >> idx) & 1)) {
        enum_qks_rec(idx + 1, n, cur | (1u << idx), forbid | (1u << idx) | out_m[idx] | in_m[idx],
                     out_m, in_m, full, qks);
    }
}

void check_named_h_plus() {
    cout << "\n=== [2] Named H^+ Pair-Split & Uniform-QK Avoidance ===\n";
    auto test_circulant_plus = [](const string& name, int k, const vector<int>& jumps) {
        int n = 2 * k;
        vector<uint32_t> out_m(n, 0), in_m(n, 0);
        for (int i = 0; i < k; ++i) {
            for (int d : jumps) {
                int j = (i + d) % k;
                out_m[i] |= (1u << j);
                in_m[j] |= (1u << i);
            }
            out_m[i] |= (1u << (k + i));
            in_m[k + i] |= (1u << i);
        }
        // For H^+, Q = {k..2k-1}. Any QK of H^+ is S u {k+j : j notin N^+_H[S]} where S is a QK of H.
        // So F1 cap F2 cap Q = empty <=> N^+_H[S1] u N^+_H[S2] = V(H).
        uint32_t full_H = (1u << k) - 1;
        vector<uint32_t> qks_H;
        enum_qks_rec(0, k, 0, 0, out_m.data(), in_m.data(), full_H, qks_H);
        vector<uint32_t> cov(qks_H.size(), 0);
        for (size_t i = 0; i < qks_H.size(); ++i) {
            uint32_t c = qks_H[i], m = qks_H[i];
            while (m) {
                int u = __builtin_ctz(m);
                c |= (out_m[u] & full_H);
                m &= m - 1;
            }
            cov[i] = c;
        }
        bool pair_split = false;
        int best_pair_cov = 0;
        for (size_t i = 0; i < cov.size(); ++i) {
            for (size_t j = i; j < cov.size(); ++j) {
                uint32_t u = cov[i] | cov[j];
                int pc = __builtin_popcount(u);
                if (pc > best_pair_cov) best_pair_cov = pc;
                if (u == full_H) pair_split = true;
            }
        }
        // Also check max single QK coverage (by symmetry, uniform over rotations covers cov_size/k)
        int max_single_cov = 0;
        for (uint32_t c : cov) max_single_cov = max(max_single_cov, __builtin_popcount(c));
        cout << name << " (|V|=" << n << ", |Q(H)|=" << qks_H.size()
             << "): Pair-Split on Q_sinks? " << (pair_split ? "YES" : "NO")
             << " (best 2-QK cover=" << best_pair_cov << "/" << k
             << ", max 1-QK cover=" << max_single_cov << "/" << k
             << " => symmetric sink prob = " << (k - max_single_cov) << "/" << k << ")\n";
    };

    test_circulant_plus("Paley_7^+", 7, {1, 2, 4});
    test_circulant_plus("C_7(1,2)^+", 7, {1, 2});
    test_circulant_plus("C_9(1,4)^+", 9, {1, 4});
    test_circulant_plus("Paley_11^+", 11, {1, 3, 4, 5, 9});
    test_circulant_plus("C_11(1,3,4,5)^+", 11, {1, 3, 4, 5});
}

void probe_5col_pair_split() {
    cout << "\n=== [3] Stress-test Pair-Split on 5-colorable & general source-free digraphs ===\n";
    mt19937 rng(2026);
    int tested_5col = 0, fail_5col = 0;
    int tested_gen = 0, fail_gen = 0;

    for (int trial = 0; trial < 1500; ++trial) {
        int n = 8 + (trial % 4); // n = 8..11
        // 5-colorable: assign each vertex a color in 0..4, only add arcs between different colors
        vector<int> col(n);
        for (int i = 0; i < n; ++i) col[i] = i % 5;
        vector<uint32_t> out_m(n, 0), in_m(n, 0);
        double p_arc = (trial % 2 == 0) ? 0.55 : 0.4;
        bool allow_digon = (trial % 3 == 0);
        for (int u = 0; u < n; ++u) {
            for (int v = u + 1; v < n; ++v) {
                if (col[u] == col[v]) continue;
                if (allow_digon) {
                    if (uniform_real_distribution<>(0, 1)(rng) < p_arc) {
                        out_m[u] |= (1u << v); in_m[v] |= (1u << u);
                    }
                    if (uniform_real_distribution<>(0, 1)(rng) < p_arc) {
                        out_m[v] |= (1u << u); in_m[u] |= (1u << v);
                    }
                } else {
                    if (uniform_real_distribution<>(0, 1)(rng) < p_arc * 1.4) {
                        if (rng() & 1) { out_m[u] |= (1u << v); in_m[v] |= (1u << u); }
                        else { out_m[v] |= (1u << u); in_m[u] |= (1u << v); }
                    }
                }
            }
        }
        // Ensure source-free
        for (int v = 0; v < n; ++v) {
            if (in_m[v] == 0) {
                vector<int> cands;
                for (int u = 0; u < n; ++u) if (col[u] != col[v]) cands.push_back(u);
                int u = cands[rng() % cands.size()];
                out_m[u] |= (1u << v); in_m[v] |= (1u << u);
            }
        }
        uint32_t full = (1u << n) - 1;
        vector<uint32_t> qks;
        enum_qks_rec(0, n, 0, 0, out_m.data(), in_m.data(), full, qks);
        // Enumerate all maximal ISs (checking Pair-Split on all maximal ISs implies all ISs)
        // Just check all ISs of size >= 3 (since |Q|<=6 is already guaranteed Pair-Split!)
        // Wait: if n <= 11, alpha(D) could be <= 6 anyway! Only check ISs of size >= 7?
        // No, check ALL ISs (for 5-colorable on n=11, alpha can be 3..7).
        bool ok = true;
        vector<uint32_t> isets;
        auto enum_is = [&](auto&& self, int idx, uint32_t cur, uint32_t forbid) -> void {
            if (idx == n) {
                if (__builtin_popcount(cur) >= 2) isets.push_back(cur);
                return;
            }
            self(self, idx + 1, cur, forbid);
            if (!((forbid >> idx) & 1)) {
                self(self, idx + 1, cur | (1u << idx), forbid | (1u << idx) | out_m[idx] | in_m[idx]);
            }
        };
        enum_is(enum_is, 0, 0, 0);
        for (uint32_t Q : isets) {
            bool found = false;
            for (size_t i = 0; i < qks.size() && !found; ++i) {
                uint32_t r = qks[i] & Q;
                if (r == 0) { found = true; break; }
                for (size_t j = i + 1; j < qks.size(); ++j) {
                    if ((r & qks[j]) == 0) { found = true; break; }
                }
            }
            if (!found) { ok = false; break; }
        }
        ++tested_5col;
        if (!ok) ++fail_5col;
    }

    // Also test 5-colorable H^+ where H is 5-colorable (e.g. n_H = 7..10, total = 14..20, Q = sinks!)
    int tested_5col_hp = 0, fail_5col_hp = 0;
    for (int trial = 0; trial < 2000; ++trial) {
        int k = 7 + (trial % 4); // k = 7..10
        vector<int> col(k);
        for (int i = 0; i < k; ++i) col[i] = i % 5;
        vector<uint32_t> out_m(k, 0), in_m(k, 0);
        for (int u = 0; u < k; ++u) {
            for (int v = u + 1; v < k; ++v) {
                if (col[u] == col[v]) continue;
                if (rng() % 100 < 75) {
                    if (rng() & 1) { out_m[u] |= (1u << v); in_m[v] |= (1u << u); }
                    else { out_m[v] |= (1u << u); in_m[u] |= (1u << v); }
                }
            }
        }
        for (int v = 0; v < k; ++v) {
            if (in_m[v] == 0) {
                int u = (v + 1) % k;
                out_m[u] |= (1u << v); in_m[v] |= (1u << u);
            }
        }
        uint32_t full_H = (1u << k) - 1;
        vector<uint32_t> qks_H;
        enum_qks_rec(0, k, 0, 0, out_m.data(), in_m.data(), full_H, qks_H);
        vector<uint32_t> cov(qks_H.size(), 0);
        for (size_t i = 0; i < qks_H.size(); ++i) {
            uint32_t c = qks_H[i], m = qks_H[i];
            while (m) { int u = __builtin_ctz(m); c |= (out_m[u] & full_H); m &= m - 1; }
            cov[i] = c;
        }
        bool pair_split = false;
        for (size_t i = 0; i < cov.size() && !pair_split; ++i)
            for (size_t j = i; j < cov.size(); ++j)
                if ((cov[i] | cov[j]) == full_H) { pair_split = true; break; }
        ++tested_5col_hp;
        if (!pair_split) ++fail_5col_hp;
    }

    // General H^+ (k = 7..10, source-free)
    for (int trial = 0; trial < 2000; ++trial) {
        int k = 7 + (trial % 4);
        vector<uint32_t> out_m(k, 0), in_m(k, 0);
        for (int u = 0; u < k; ++u) {
            for (int v = u + 1; v < k; ++v) {
                if (rng() % 100 < 85) {
                    if (rng() & 1) { out_m[u] |= (1u << v); in_m[v] |= (1u << u); }
                    else { out_m[v] |= (1u << u); in_m[u] |= (1u << v); }
                }
            }
        }
        for (int v = 0; v < k; ++v) {
            if (in_m[v] == 0) {
                int u = (v + 1) % k;
                out_m[u] |= (1u << v); in_m[v] |= (1u << u);
            }
        }
        uint32_t full_H = (1u << k) - 1;
        vector<uint32_t> qks_H;
        enum_qks_rec(0, k, 0, 0, out_m.data(), in_m.data(), full_H, qks_H);
        vector<uint32_t> cov(qks_H.size(), 0);
        for (size_t i = 0; i < qks_H.size(); ++i) {
            uint32_t c = qks_H[i], m = qks_H[i];
            while (m) { int u = __builtin_ctz(m); c |= (out_m[u] & full_H); m &= m - 1; }
            cov[i] = c;
        }
        bool pair_split = false;
        for (size_t i = 0; i < cov.size() && !pair_split; ++i)
            for (size_t j = i; j < cov.size(); ++j)
                if ((cov[i] | cov[j]) == full_H) { pair_split = true; break; }
        ++tested_gen;
        if (!pair_split) ++fail_gen;
    }

    cout << "5-colorable random sf digraphs (n=8..11): " << fail_5col << "/" << tested_5col << " failed Pair-Split\n";
    cout << "5-colorable H^+ (k=7..10, |V|=14..20, Q=sinks): " << fail_5col_hp << "/" << tested_5col_hp << " failed Pair-Split\n";
    cout << "General H^+ (k=7..10, |V|=14..20, Q=sinks): " << fail_gen << "/" << tested_gen << " failed Pair-Split\n";
}

int main() {
    scan_7vertex_tournaments();
    check_named_h_plus();
    probe_5col_pair_split();
    return 0;
}
