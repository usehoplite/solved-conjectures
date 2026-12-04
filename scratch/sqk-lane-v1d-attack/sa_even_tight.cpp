#include <iostream>
#include <vector>
#include <cstdint>
#include <random>
#include <algorithm>
#include <cmath>
#include <chrono>
#include <iomanip>

// Targeted adversarial search for non-cycle-union source-free digraphs of EVEN order n
// with gamma_QK(D) = n/2 (which would refute Strict Even-Order SQK and V1D-SQK at n-1).

struct Digraph {
    int n;
    uint32_t out[24];
    uint32_t in[24];
    Digraph(int n_ = 0) : n(n_) {
        for (int i = 0; i < 24; ++i) out[i] = in[i] = 0;
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void rem_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    bool is_cycle_union() const {
        for (int i = 0; i < n; ++i) {
            if (__builtin_popcount(in[i]) != 1 || __builtin_popcount(out[i]) != 1) return false;
        }
        return true;
    }
    int count_non_essential() const {
        uint32_t ess = 0;
        for (int v = 0; v < n; ++v) {
            if (__builtin_popcount(in[v]) == 1) ess |= in[v];
        }
        return n - __builtin_popcount(ess);
    }
};

// Fast branch-and-bound: counts QKs of size <= max_k (capped at cap), and finds min_qk <= max_k.
// Returns pair(min_qk_or_maxk+1, count_of_qks_le_maxk_capped).
struct QKSolver {
    int n;
    uint32_t full;
    uint32_t out[24];
    uint32_t adj[24]; // out[u] | in[u] | (1<<u)
    uint32_t reach2[24]; // N^{++}[u]
    uint32_t rev_reach2[24]; // vertices that 2-reach v
    int max_k;
    int cap;
    int count;
    int min_sz;

    void init(const Digraph& D, int mk, int cp) {
        n = D.n;
        full = (1u << n) - 1u;
        max_k = mk;
        cap = cp;
        count = 0;
        min_sz = mk + 1;
        for (int u = 0; u < n; ++u) {
            out[u] = D.out[u];
            adj[u] = D.out[u] | D.in[u] | (1u << u);
            uint32_t r = (1u << u) | D.out[u];
            uint32_t m = D.out[u];
            while (m) {
                int w = __builtin_ctz(m);
                m &= m - 1;
                r |= D.out[w];
            }
            reach2[u] = r;
            rev_reach2[u] = 0;
        }
        for (int u = 0; u < n; ++u) {
            uint32_t r = reach2[u];
            while (r) {
                int v = __builtin_ctz(r);
                r &= r - 1;
                rev_reach2[v] |= (1u << u);
            }
        }
    }

    void dfs(int k, uint32_t avail, uint32_t dom) {
        if (count >= cap) return;
        if (dom == full) {
            ++count;
            if (k < min_sz) min_sz = k;
            return;
        }
        if (k == max_k) return;

        // Pick uncovered vertex v with minimum number of available candidates in rev_reach2[v]
        uint32_t uncov = full & ~dom;
        int best_v = -1;
        int best_cnt = 100;
        uint32_t best_cands = 0;
        uint32_t u = uncov;
        while (u) {
            int v = __builtin_ctz(u);
            u &= u - 1;
            uint32_t cands = rev_reach2[v] & avail;
            int cnt = __builtin_popcount(cands);
            if (cnt == 0) return;
            if (cnt < best_cnt) {
                best_cnt = cnt;
                best_v = v;
                best_cands = cands;
                if (cnt == 1) break;
            }
        }
        (void)best_v;

        // Branch on candidates in best_cands, removing each tried candidate from avail to avoid duplicates
        uint32_t cur_avail = avail;
        uint32_t c = best_cands;
        while (c && count < cap) {
            int x = __builtin_ctz(c);
            c &= c - 1;
            dfs(k + 1, cur_avail & ~adj[x], dom | reach2[x]);
            cur_avail &= ~(1u << x);
        }
    }

    std::pair<int, int> solve(const Digraph& D, int mk, int cp) {
        init(D, mk, cp);
        dfs(0, full, 0);
        return {min_sz, count};
    }
};

// Build structured even-order test families
std::vector<std::pair<std::string, Digraph>> build_structured_even() {
    std::vector<std::pair<std::string, Digraph>> res;

    // 1. Overlapping gluings of T(K2*, k1) and T(K2*, k2) sharing the K2* (even n = 2 + 2 + 2(k1+k2))
    for (int k1 = 1; k1 <= 3; ++k1) {
        for (int k2 = k1; k2 <= 3; ++k2) {
            int n = 4 + 2 * (k1 + k2);
            Digraph D(n);
            D.add_arc(0, 1); D.add_arc(1, 0);
            int v1 = 2, v2 = 3;
            D.add_arc(0, v1); D.add_arc(1, v1);
            D.add_arc(0, v2); D.add_arc(1, v2);
            int cur = 4;
            for (int i = 0; i < k1; ++i) {
                D.add_arc(v1, cur); D.add_arc(cur, cur + 1);
                cur += 2;
            }
            for (int i = 0; i < k2; ++i) {
                D.add_arc(v2, cur); D.add_arc(cur, cur + 1);
                cur += 2;
            }
            res.push_back({"Glue_TK2_" + std::to_string(k1) + "_" + std::to_string(k2), D});
            // Also with cross-arcs between v1, v2 and sinks -> K2*
            Digraph D2 = D;
            D2.add_arc(v1, v2);
            res.push_back({"Glue_TK2_arc_" + std::to_string(k1) + "_" + std::to_string(k2), D2});
            Digraph D3 = D;
            D3.add_arc(5, 0); D3.add_arc(n - 1, 1);
            res.push_back({"Glue_TK2_back_" + std::to_string(k1) + "_" + std::to_string(k2), D3});
        }
    }

    // 2. Gluing T(C4, k1) and T(C4, k2) sharing 2 vertices of C4 (even n = 6 + 2 + 2(k1+k2))
    for (int k1 = 1; k1 <= 2; ++k1) {
        for (int k2 = k1; k2 <= 2; ++k2) {
            // Share all 4 vertices of C4: n = 4 + 2 + 2(k1+k2) = 6 + 2(k1+k2)
            int n = 6 + 2 * (k1 + k2);
            Digraph D(n);
            for (int i = 0; i < 4; ++i) D.add_arc(i, (i + 1) % 4);
            int v1 = 4, v2 = 5;
            D.add_arc(0, v1); D.add_arc(1, v1);
            D.add_arc(2, v2); D.add_arc(3, v2);
            int cur = 6;
            for (int i = 0; i < k1; ++i) { D.add_arc(v1, cur); D.add_arc(cur, cur + 1); cur += 2; }
            for (int i = 0; i < k2; ++i) { D.add_arc(v2, cur); D.add_arc(cur, cur + 1); cur += 2; }
            res.push_back({"Glue_TC4_same_" + std::to_string(k1) + "_" + std::to_string(k2), D});
        }
    }

    // 3. Digon-coupled gadgets: m disjoint K2*s with a chain of arcs 2i -> 2i+2 (or cyclic)
    for (int m = 3; m <= 8; ++m) {
        int n = 2 * m;
        Digraph D(n);
        for (int i = 0; i < m; ++i) {
            D.add_arc(2 * i, 2 * i + 1);
            D.add_arc(2 * i + 1, 2 * i);
        }
        for (int i = 0; i < m; ++i) {
            D.add_arc(2 * i, 2 * ((i + 1) % m));
        }
        res.push_back({"DigonRing_" + std::to_string(n), D});

        // Also twisted digon ring: 2i -> 2i+2 and 2i+1 -> 2i+3
        Digraph D2 = D;
        for (int i = 0; i < m; ++i) D2.add_arc(2 * i + 1, 2 * ((i + 1) % m) + 1);
        res.push_back({"DigonRing2_" + std::to_string(n), D2});
    }

    // 4. C4-blowups with extra arcs (even n = 8, 12, 16)
    for (int mult = 2; mult <= 4; ++mult) {
        int n = 4 * mult;
        Digraph D(n);
        for (int c = 0; c < 4; ++c) {
            for (int i = 0; i < mult; ++i) {
                int u = c * mult + i;
                for (int j = 0; j < mult; ++j) {
                    int v = ((c + 1) % 4) * mult + j;
                    D.add_arc(u, v);
                }
            }
        }
        res.push_back({"C4_blowup_" + std::to_string(n), D});
    }

    return res;
}

Digraph seed_digraph(int n, int mode, bool oriented, std::mt19937& rng) {
    Digraph D(n);
    if (mode == 0 && !oriented) {
        // n/2 disjoint K2*s + 1..3 random arcs
        for (int i = 0; i < n; i += 2) {
            D.add_arc(i, i + 1);
            D.add_arc(i + 1, i);
        }
        int extra = 1 + (rng() % 3);
        for (int e = 0; e < extra; ++e) {
            int u = rng() % n, v = rng() % n;
            if (u != v && !D.has_arc(u, v)) D.add_arc(u, v);
        }
    } else if (mode == 1) {
        // Disjoint C4s (+ K2* or C6 if n%4==2) + extra arcs
        int cur = 0;
        if (n % 4 == 2) {
            if (!oriented) {
                D.add_arc(0, 1); D.add_arc(1, 0); cur = 2;
            } else {
                for (int i = 0; i < 6; ++i) D.add_arc(i, (i + 1) % 6);
                cur = 6;
            }
        }
        while (cur < n) {
            for (int i = 0; i < 4; ++i) D.add_arc(cur + i, cur + (i + 1) % 4);
            cur += 4;
        }
        int extra = 1 + (rng() % 3);
        for (int e = 0; e < extra; ++e) {
            int u = rng() % n, v = rng() % n;
            if (u != v && !D.has_arc(u, v) && (!oriented || !D.has_arc(v, u))) D.add_arc(u, v);
        }
    } else if (mode == 2 && !oriented && n >= 8) {
        // T(K2*, k) + 1 vertex
        int k = (n - 4) / 2;
        D.add_arc(0, 1); D.add_arc(1, 0);
        D.add_arc(0, 2); D.add_arc(1, 2);
        int cur = 3;
        for (int i = 0; i < k; ++i) { D.add_arc(2, cur); D.add_arc(cur, cur + 1); cur += 2; }
        int last = n - 1;
        D.add_arc(rng() % last, last);
        D.add_arc(last, rng() % last);
    } else {
        // Random sparse source-free digraph
        for (int v = 0; v < n; ++v) {
            int u;
            do { u = rng() % n; } while (u == v || (oriented && D.has_arc(v, u)));
            D.add_arc(u, v);
        }
        int extra = 2 + (rng() % n);
        for (int e = 0; e < extra; ++e) {
            int u = rng() % n, v = rng() % n;
            if (u != v && !D.has_arc(u, v) && (!oriented || !D.has_arc(v, u))) D.add_arc(u, v);
        }
    }
    // Ensure not cycle union
    if (D.is_cycle_union()) {
        for (int tries = 0; tries < 50; ++tries) {
            int u = rng() % n, v = rng() % n;
            if (u != v && !D.has_arc(u, v) && (!oriented || !D.has_arc(v, u))) {
                D.add_arc(u, v);
                break;
            }
        }
    }
    return D;
}

int main() {
    QKSolver solver;
    std::cout << "=== Structured Even-Order Families ===\n";
    auto structs = build_structured_even();
    int struct_ce = 0;
    for (auto& [name, D] : structs) {
        auto [mn, cnt] = solver.solve(D, D.n / 2 - 1, 500);
        if (cnt == 0 && !D.is_cycle_union()) {
            std::cout << "COUNTEREXAMPLE! " << name << " n=" << D.n << "\n";
            ++struct_ce;
        }
    }
    std::cout << "Tested " << structs.size() << " structured even-order digraphs, counterexamples=" << struct_ce << "\n\n";

    std::cout << "=== Targeted SA for Tight Even-Order Non-Cycle-Union Digraphs ===\n";
    std::mt19937 rng(20261204);
    std::vector<int> ns = {8, 10, 12, 14, 16, 18};
    for (int n : ns) {
        int cap = (n <= 12 ? 300 : (n <= 14 ? 150 : 60));
        int restarts = (n <= 12 ? 20 : (n <= 14 ? 12 : (n == 16 ? 8 : 5)));
        int steps = (n <= 12 ? 3000 : (n <= 14 ? 2000 : (n == 16 ? 1200 : 600)));

        for (int ori = 0; ori <= 1; ++ori) {
            bool oriented = (ori == 1);
            int best_cnt = 1e9;
            int best_min_qk = 0;
            int best_noness = 1e9;
            int ce_found = 0;

            for (int r = 0; r < restarts; ++r) {
                Digraph D = seed_digraph(n, r % 4, oriented, rng);
                auto [mn, cnt] = solver.solve(D, n / 2 - 1, cap);
                double E = cnt + 0.05 * D.count_non_essential();

                if (cnt < best_cnt || (cnt == best_cnt && mn > best_min_qk)) {
                    best_cnt = cnt;
                    best_min_qk = mn;
                    best_noness = D.count_non_essential();
                }
                if (cnt == 0 && !D.is_cycle_union()) {
                    ++ce_found;
                    std::cout << "!!! COUNTEREXAMPLE FOUND n=" << n << " ori=" << oriented << " !!!\n";
                    for (int u = 0; u < n; ++u) std::cout << D.out[u] << (u + 1 == n ? "\n" : ",");
                    break;
                }

                for (int step = 0; step < steps; ++step) {
                    double T = 10.0 * std::pow(0.01, (double)step / steps);
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    bool had = D.has_arc(u, v);
                    if (had) {
                        if (__builtin_popcount(D.in[v]) <= 1) continue;
                        D.rem_arc(u, v);
                        if (D.is_cycle_union()) { D.add_arc(u, v); continue; }
                    } else {
                        if (oriented && D.has_arc(v, u)) continue;
                        D.add_arc(u, v);
                    }
                    auto [nmn, ncnt] = solver.solve(D, n / 2 - 1, cap);
                    double nE = ncnt + 0.05 * D.count_non_essential();
                    if (ncnt == 0 && !D.is_cycle_union()) {
                        best_cnt = 0; best_min_qk = n / 2; ce_found++;
                        std::cout << "!!! COUNTEREXAMPLE FOUND n=" << n << " ori=" << oriented << " !!!\n";
                        for (int i = 0; i < n; ++i) std::cout << D.out[i] << (i + 1 == n ? "\n" : ",");
                        break;
                    }
                    if (nE <= E || std::uniform_real_distribution<double>(0.0, 1.0)(rng) < std::exp((E - nE) / T)) {
                        E = nE; cnt = ncnt; mn = nmn;
                        if (cnt < best_cnt || (cnt == best_cnt && mn > best_min_qk)) {
                            best_cnt = cnt; best_min_qk = mn; best_noness = D.count_non_essential();
                        }
                    } else {
                        if (had) D.add_arc(u, v);
                        else D.rem_arc(u, v);
                    }
                }
                if (ce_found) break;
            }
            std::cout << "n=" << std::setw(2) << n << " (" << (oriented ? "oriented" : "digons  ")
                      << "): min_QKs_lt_half=" << best_cnt
                      << ", best_min_qk=" << best_min_qk << "/" << (n / 2 - 1)
                      << ", non_ess=" << best_noness << ", CE=" << ce_found << "\n";
        }
    }
    return 0;
}
