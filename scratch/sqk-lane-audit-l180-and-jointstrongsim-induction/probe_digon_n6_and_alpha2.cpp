#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

// Bounded C++17 search for:
// 1) Digon-bearing n=6 strongly connected digraphs failing Strong P(D).
// 2) alpha(D) <= 2 strongly connected digraphs (arbitrary digons, n=7..9) failing Strong P(D),
//    checking whether generalized in-domination applies.

static inline bool is_sc(int n, const uint32_t* out) {
    uint32_t all = (1u << n) - 1;
    uint32_t vis = 1, fr = 1;
    while (fr) {
        uint32_t nxt = 0;
        uint32_t tmp = fr;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            nxt |= out[u];
            tmp &= tmp - 1;
        }
        nxt &= ~vis;
        vis |= nxt;
        fr = nxt;
    }
    if (vis != all) return false;
    uint32_t in_m[16] = {};
    for (int u = 0; u < n; ++u) {
        uint32_t m = out[u];
        while (m) {
            int v = __builtin_ctz(m);
            in_m[v] |= (1u << u);
            m &= m - 1;
        }
    }
    vis = 1; fr = 1;
    while (fr) {
        uint32_t nxt = 0;
        uint32_t tmp = fr;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            nxt |= in_m[u];
            tmp &= tmp - 1;
        }
        nxt &= ~vis;
        vis |= nxt;
        fr = nxt;
    }
    return vis == all;
}

static inline bool has_digon(int n, const uint32_t* out) {
    for (int u = 0; u < n; ++u) {
        uint32_t m = out[u];
        while (m) {
            int v = __builtin_ctz(m);
            if (out[v] & (1u << u)) return true;
            m &= m - 1;
        }
    }
    return false;
}

static inline bool has_strong_p(int n, const uint32_t* out, int& qk_count) {
    uint32_t all = (1u << n) - 1;
    std::vector<uint32_t> qks, nplus;
    qks.reserve(64);
    nplus.reserve(64);
    for (uint32_t mask = 1; mask <= all; ++mask) {
        uint32_t r1 = mask;
        bool indep = true;
        uint32_t tmp = mask;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            if (out[u] & mask) { indep = false; break; }
            r1 |= out[u];
            tmp &= tmp - 1;
        }
        if (!indep) continue;
        uint32_t r2 = r1;
        uint32_t s1 = r1 & ~mask;
        while (s1) {
            int u = __builtin_ctz(s1);
            r2 |= out[u];
            s1 &= s1 - 1;
        }
        if (r2 == all) {
            qks.push_back(mask);
            nplus.push_back(r1);
        }
    }
    qk_count = (int)qks.size();
    for (size_t i = 0; i < qks.size(); ++i) {
        for (size_t j = i + 1; j < qks.size(); ++j) {
            if ((qks[i] & qks[j]) == 0 && (nplus[i] | nplus[j]) == all) {
                return true;
            }
        }
    }
    return false;
}

static inline bool is_alpha_le_2(int n, const uint32_t* out) {
    uint32_t adj[16] = {};
    for (int u = 0; u < n; ++u) {
        adj[u] |= out[u];
        uint32_t m = out[u];
        while (m) {
            int v = __builtin_ctz(m);
            adj[v] |= (1u << u);
            m &= m - 1;
        }
    }
    for (int i = 0; i < n; ++i) {
        uint32_t non_i = (((1u << n) - 1) & ~adj[i] & ~(1u << i)) >> (i + 1) << (i + 1);
        uint32_t tmp = non_i;
        while (tmp) {
            int j = __builtin_ctz(tmp);
            uint32_t non_ij = (non_i & ~adj[j] & ~(1u << j)) >> (j + 1) << (j + 1);
            if (non_ij) return false;
            tmp &= tmp - 1;
        }
    }
    return true;
}

static inline bool has_gen_in_dom(int n, const uint32_t* out) {
    uint32_t in_m[16] = {};
    for (int u = 0; u < n; ++u) {
        uint32_t m = out[u];
        while (m) {
            int v = __builtin_ctz(m);
            in_m[v] |= (1u << u);
            m &= m - 1;
        }
    }
    for (int v = 0; v < n; ++v) {
        bool sf = true;
        for (int x = 0; x < n; ++x) {
            if (x == v) continue;
            if ((in_m[x] & ~(1u << v)) == 0) { sf = false; break; }
        }
        if (!sf) continue;
        for (int u = 0; u < n; ++u) {
            if (u == v) continue;
            if (!(out[u] & (1u << v))) continue;
            if (((in_m[u] & ~(1u << v)) & ~in_m[v]) == 0) return true;
        }
    }
    return false;
}

int main() {
    auto t0 = std::chrono::steady_clock::now();
    std::mt19937_64 rng(20261205ULL);

    uint64_t n6_tested = 0, n6_digon_sc = 0, n6_non_sp = 0;
    uint64_t n6_min_qk = 999;

    while (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() < 8.0) {
        int regime = rng() % 5;
        uint32_t out[6] = {};
        for (int i = 0; i < 6; ++i) {
            for (int j = i + 1; j < 6; ++j) {
                int r = rng() % 100;
                if (regime == 0) {
                    if (r < 35) out[i] |= (1u << j);
                    else if (r < 70) out[j] |= (1u << i);
                    else if (r < 85) { out[i] |= (1u << j); out[j] |= (1u << i); }
                } else if (regime == 1) {
                    if (r < 25) out[i] |= (1u << j);
                    else if (r < 50) out[j] |= (1u << i);
                    else if (r < 60) { out[i] |= (1u << j); out[j] |= (1u << i); }
                } else if (regime == 2) {
                    if (r < 18) out[i] |= (1u << j);
                    else if (r < 36) out[j] |= (1u << i);
                    else if (r < 42) { out[i] |= (1u << j); out[j] |= (1u << i); }
                } else if (regime == 3) {
                    int s = rng() % 4;
                    if (s & 1) out[i] |= (1u << j);
                    if (s & 2) out[j] |= (1u << i);
                } else {
                    if (r < 20) out[i] |= (1u << j);
                    else if (r < 40) out[j] |= (1u << i);
                    else if (r < 80) { out[i] |= (1u << j); out[j] |= (1u << i); }
                }
            }
        }
        ++n6_tested;
        if (!has_digon(6, out) || !is_sc(6, out)) continue;
        ++n6_digon_sc;
        int qkc = 0;
        if (!has_strong_p(6, out, qkc)) {
            ++n6_non_sp;
            std::cout << "FOUND n=6 DIGON SC NON-STRONG-P:";
            for (int u = 0; u < 6; ++u) std::cout << " " << out[u];
            std::cout << "\n";
        }
        if ((uint64_t)qkc < n6_min_qk) n6_min_qk = qkc;
    }

    auto t1 = std::chrono::steady_clock::now();
    uint64_t sa_steps = 0;
    while (std::chrono::duration<double>(std::chrono::steady_clock::now() - t1).count() < 6.0) {
        uint32_t out[6] = {};
        for (int i = 0; i < 6; ++i) out[i] |= (1u << ((i + 1) % 6));
        out[1] |= (1u << 0);
        int cur_score = 100;
        for (int step = 0; step < 300; ++step) {
            int u = rng() % 6, v = rng() % 5;
            if (v >= u) ++v;
            out[u] ^= (1u << v);
            ++sa_steps;
            if (!has_digon(6, out) || !is_sc(6, out)) {
                out[u] ^= (1u << v);
                continue;
            }
            ++n6_digon_sc;
            uint32_t all = 63;
            uint32_t qks[64], nplus[64];
            int nq = 0;
            for (uint32_t mask = 1; mask <= all; ++mask) {
                uint32_t r1 = mask;
                bool indep = true;
                for (int i = 0; i < 6; ++i) {
                    if (mask & (1u << i)) {
                        if (out[i] & mask) { indep = false; break; }
                        r1 |= out[i];
                    }
                }
                if (!indep) continue;
                uint32_t r2 = r1, s1 = r1 & ~mask;
                while (s1) { int i = __builtin_ctz(s1); r2 |= out[i]; s1 &= s1 - 1; }
                if (r2 == all) { qks[nq] = mask; nplus[nq] = r1; ++nq; }
            }
            int sp_pairs = 0;
            for (int i = 0; i < nq; ++i)
                for (int j = i + 1; j < nq; ++j)
                    if ((qks[i] & qks[j]) == 0 && (nplus[i] | nplus[j]) == all)
                        ++sp_pairs;
            if (sp_pairs == 0) {
                ++n6_non_sp;
                std::cout << "SA FOUND n=6 DIGON SC NON-STRONG-P:";
                for (int i = 0; i < 6; ++i) std::cout << " " << out[i];
                std::cout << "\n";
                break;
            }
            int sc_val = sp_pairs * 10 + nq;
            if (sc_val <= cur_score || (rng() % 20 == 0)) {
                cur_score = sc_val;
            } else {
                out[u] ^= (1u << v);
            }
        }
    }

    auto t2 = std::chrono::steady_clock::now();
    uint64_t a2_sc = 0, a2_non_sp = 0, a2_non_sp_no_indom = 0;
    uint32_t sample_non_sp[10] = {};
    int sample_n = 0;
    while (std::chrono::duration<double>(std::chrono::steady_clock::now() - t2).count() < 6.0) {
        int n = 7 + (rng() % 3);
        uint32_t out[10] = {};
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                int r = rng() % 100;
                if (r < 45) out[i] |= (1u << j);
                else if (r < 90) out[j] |= (1u << i);
                else { out[i] |= (1u << j); out[j] |= (1u << i); }
            }
        }
        int dels = 1 + (rng() % n);
        for (int d = 0; d < dels; ++d) {
            int u = rng() % n, v = rng() % (n - 1);
            if (v >= u) ++v;
            uint32_t ou = out[u], ov = out[v];
            out[u] &= ~(1u << v);
            out[v] &= ~(1u << u);
            if (!is_alpha_le_2(n, out)) {
                out[u] = ou;
                out[v] = ov;
            }
        }
        if (!is_sc(n, out)) continue;
        ++a2_sc;
        int qkc = 0;
        if (!has_strong_p(n, out, qkc)) {
            ++a2_non_sp;
            if (!has_gen_in_dom(n, out)) {
                ++a2_non_sp_no_indom;
                if (sample_n == 0) {
                    sample_n = n;
                    for (int i = 0; i < n; ++i) sample_non_sp[i] = out[i];
                }
            }
        }
    }

    std::cout << "n6_tested=" << n6_tested << " n6_digon_sc=" << n6_digon_sc
              << " n6_non_sp=" << n6_non_sp << " n6_min_qk=" << n6_min_qk
              << " sa_steps=" << sa_steps << "\n";
    std::cout << "a2_sc=" << a2_sc << " a2_non_sp=" << a2_non_sp
              << " a2_non_sp_no_indom=" << a2_non_sp_no_indom << "\n";
    if (sample_n > 0) {
        std::cout << "sample_a2_non_sp_no_indom n=" << sample_n << ":";
        for (int i = 0; i < sample_n; ++i) std::cout << " " << sample_non_sp[i];
        std::cout << "\n";
    }
    return 0;
}
