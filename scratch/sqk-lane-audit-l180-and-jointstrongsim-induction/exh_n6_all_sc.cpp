#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>

// Exhaustive Strong P(D) certifier for ALL strongly connected digraphs on n = 6 (arbitrary digons!).
// Symmetry breaking (lossless for isomorphism classes):
//   Every SC digraph on n = 6 has a vertex of minimum out-degree d_min >= 1.
//   Relabel so vertex 0 has minimum out-degree (outdeg[0] <= outdeg[v] for all v in 1..5).
//   For each i in 1..5, let state[i] in {0, 1, 2, 3} encode (0->i) | ((i->0)<<1).
//   Relabel {1..5} so state[1] <= state[2] <= state[3] <= state[4] <= state[5].
//   There are only 45 valid nondecreasing 5-tuples with outdeg[0]>=1 and indeg[0]>=1.
//   For each tuple, we iterate over all 4^10 = 1,048,576 digraphs on {1..5} (total ~47.2M),
//   pruning by outdeg[v] >= outdeg[0] and indeg[v] >= 1, checking strong connectivity,
//   and verifying Strong P(D).

static constexpr int N = 6;
static constexpr uint8_t ALL = 63;

static inline bool is_sc(const uint8_t out[N], const uint8_t in_m[N]) {
    uint8_t vis = 1, fr = 1;
    while (fr) {
        uint8_t nxt = 0;
        uint8_t tmp = fr;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            nxt |= out[u];
            tmp &= tmp - 1;
        }
        nxt &= ~vis;
        vis |= nxt;
        fr = nxt;
    }
    if (vis != ALL) return false;
    vis = 1;
    fr = 1;
    while (fr) {
        uint8_t nxt = 0;
        uint8_t tmp = fr;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            nxt |= in_m[u];
            tmp &= tmp - 1;
        }
        nxt &= ~vis;
        vis |= nxt;
        fr = nxt;
    }
    return vis == ALL;
}

static inline bool has_strong_p(const uint8_t out[N]) {
    uint8_t qks[64], nplus[64];
    int nq = 0;
    // Fast path: check singletons first (if two vertices u, v are non-adjacent or even adjacent, wait:
    // QKs must be disjoint; singletons are always independent!)
    for (int u = 0; u < N; ++u) {
        uint8_t r1 = (1u << u) | out[u];
        uint8_t r2 = r1;
        uint8_t s1 = out[u];
        while (s1) {
            int x = __builtin_ctz(s1);
            r2 |= out[x];
            s1 &= s1 - 1;
        }
        if (r2 == ALL) {
            // Check against previous singletons immediately!
            for (int i = 0; i < nq; ++i) {
                if ((nplus[i] | r1) == ALL) return true;
            }
            qks[nq] = (1u << u);
            nplus[nq] = r1;
            ++nq;
        }
    }
    // Check all remaining masks of popcount >= 2
    for (uint8_t mask = 3; mask <= ALL; ++mask) {
        if ((mask & (mask - 1)) == 0) continue; // already checked singletons
        uint8_t r1 = mask;
        bool indep = true;
        uint8_t tmp = mask;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            if (out[u] & mask) {
                indep = false;
                break;
            }
            r1 |= out[u];
            tmp &= tmp - 1;
        }
        if (!indep) continue;
        uint8_t r2 = r1;
        uint8_t s1 = r1 & ~mask;
        while (s1) {
            int u = __builtin_ctz(s1);
            r2 |= out[u];
            s1 &= s1 - 1;
        }
        if (r2 == ALL) {
            for (int i = 0; i < nq; ++i) {
                if ((qks[i] & mask) == 0 && (nplus[i] | r1) == ALL) return true;
            }
            qks[nq] = mask;
            nplus[nq] = r1;
            ++nq;
        }
    }
    return false;
}

int main() {
    auto t0 = std::chrono::steady_clock::now();

    // Generate all 45 valid nondecreasing 5-tuples in {0,1,2,3}^5
    std::vector<std::array<int, 5>> tuples;
    for (int a = 0; a < 4; ++a)
        for (int b = a; b < 4; ++b)
            for (int c = b; c < 4; ++c)
                for (int d = c; d < 4; ++d)
                    for (int e = d; e < 4; ++e) {
                        int s[5] = {a, b, c, d, e};
                        bool has_out = false, has_in = false;
                        for (int i = 0; i < 5; ++i) {
                            if (s[i] & 1) has_out = true;
                            if (s[i] & 2) has_in = true;
                        }
                        if (has_out && has_in) tuples.push_back({a, b, c, d, e});
                    }

    // 10 pairs among {1,2,3,4,5}
    int pu[10], pv[10];
    int pidx = 0;
    for (int i = 1; i <= 5; ++i)
        for (int j = i + 1; j <= 5; ++j) {
            pu[pidx] = i;
            pv[pidx] = j;
            ++pidx;
        }

    uint64_t total_candidates = 0;
    uint64_t total_sc = 0;
    uint64_t total_non_sp = 0;

    for (const auto& tup : tuples) {
        uint8_t base_out[N] = {};
        uint8_t base_in[N] = {};
        int d0 = 0;
        for (int i = 0; i < 5; ++i) {
            int v = i + 1;
            if (tup[i] & 1) {
                base_out[0] |= (1u << v);
                base_in[v] |= 1u;
                ++d0;
            }
            if (tup[i] & 2) {
                base_out[v] |= 1u;
                base_in[0] |= (1u << v);
            }
        }
        // Iterate over all 2^20 = 1,048,576 arc patterns on the 10 pairs among {1..5}
        // Use 20-bit integer m: bit 2*k is pu[k]->pv[k], bit 2*k+1 is pv[k]->pu[k]
        for (uint32_t m = 0; m < (1u << 20); ++m) {
            uint8_t out[N] = {base_out[0], base_out[1], base_out[2], base_out[3], base_out[4], base_out[5]};
            uint8_t in_m[N] = {base_in[0], base_in[1], base_in[2], base_in[3], base_in[4], base_in[5]};
            uint32_t x = m;
            while (x) {
                int b = __builtin_ctz(x);
                int k = b >> 1;
                if (b & 1) {
                    out[pv[k]] |= (1u << pu[k]);
                    in_m[pu[k]] |= (1u << pv[k]);
                } else {
                    out[pu[k]] |= (1u << pv[k]);
                    in_m[pv[k]] |= (1u << pu[k]);
                }
                x &= x - 1;
            }
            ++total_candidates;
            // Degree pruning: vertex 0 has minimum out-degree, and every vertex has indeg >= 1
            bool deg_ok = true;
            for (int v = 1; v < N; ++v) {
                if (__builtin_popcount(out[v]) < d0 || in_m[v] == 0) {
                    deg_ok = false;
                    break;
                }
            }
            if (!deg_ok) continue;
            if (!is_sc(out, in_m)) continue;
            ++total_sc;
            if (!has_strong_p(out)) {
                ++total_non_sp;
                if (total_non_sp <= 10) {
                    std::cout << "NON-STRONG-P n=6 SC FOUND:";
                    for (int u = 0; u < N; ++u) std::cout << " " << (int)out[u];
                    std::cout << "\n";
                }
            }
        }
    }

    double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "tuples=" << tuples.size() << "\n";
    std::cout << "total_candidates=" << total_candidates << "\n";
    std::cout << "total_sc_checked=" << total_sc << "\n";
    std::cout << "total_non_sp=" << total_non_sp << "\n";
    std::cout << "elapsed_sec=" << elapsed << "\n";
    return total_non_sp == 0 ? 0 : 1;
}
