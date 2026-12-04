#include <iostream>
#include <vector>
#include <cstdint>
#include <random>
#include <algorithm>
#include <cmath>
#include <iomanip>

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
    bool is_cycle_union() const {
        for (int i = 0; i < n; ++i) {
            if (__builtin_popcount(in[i]) != 1 || __builtin_popcount(out[i]) != 1) return false;
        }
        return true;
    }
    bool all_out_t_essential(int t) const {
        uint32_t m = out[t];
        while (m) {
            int x = __builtin_ctz(m);
            m &= m - 1;
            bool ess = false;
            uint32_t ox = out[x];
            while (ox) {
                int y = __builtin_ctz(ox);
                ox &= ox - 1;
                if (in[y] == (1u << x)) { ess = true; break; }
            }
            if (!ess) return false;
        }
        return true;
    }
};

// Iterative-deepening exact QK solver: finds exact min_qk (up to max_k+1) AND counts QKs of size == min_qk (capped).
struct ExactMinQKSolver {
    int n;
    uint32_t full;
    uint32_t adj[24], reach2[24], rev_reach2[24];
    int target; // -1 for general SQK, >=0 for V1D-SQK
    uint32_t target_dom;
    int limit_k, cap, cnt;

    void prep(const Digraph& D, int t = -1) {
        n = D.n;
        full = (1u << n) - 1u;
        target = t;
        target_dom = (t >= 0) ? ((1u << t) | D.in[t]) : 0;
        for (int u = 0; u < n; ++u) {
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

    void dfs(int k, uint32_t avail, uint32_t dom, bool t_dom) {
        if (cnt >= cap) return;
        if (dom == full && t_dom) {
            ++cnt;
            return;
        }
        if (k == limit_k) return;

        uint32_t best_cands = 0;
        int best_cnt = 100;
        if (!t_dom) {
            uint32_t cands = target_dom & avail;
            int c = __builtin_popcount(cands);
            if (c == 0) return;
            best_cnt = c;
            best_cands = cands;
        }
        uint32_t uncov = full & ~dom;
        uint32_t u = uncov;
        while (u) {
            int v = __builtin_ctz(u);
            u &= u - 1;
            uint32_t cands = rev_reach2[v] & avail;
            int c = __builtin_popcount(cands);
            if (c == 0) return;
            if (c < best_cnt) {
                best_cnt = c;
                best_cands = cands;
                if (c == 1) break;
            }
        }

        uint32_t cur_avail = avail;
        uint32_t c = best_cands;
        while (c && cnt < cap) {
            int x = __builtin_ctz(c);
            c &= c - 1;
            dfs(k + 1, cur_avail & ~adj[x], dom | reach2[x], t_dom || (target < 0) || ((target_dom >> x) & 1u));
            cur_avail &= ~(1u << x);
        }
    }

    // Returns (min_k, count_at_min_k) where min_k = max_k+1 if no QK of size <= max_k exists
    std::pair<int, int> min_qk_and_count(const Digraph& D, int max_k, int cp, int t = -1) {
        prep(D, t);
        cap = cp;
        for (int k = 1; k <= max_k; ++k) {
            limit_k = k;
            cnt = 0;
            dfs(0, full, 0, t < 0);
            if (cnt > 0) return {k, cnt};
        }
        return {max_k + 1, 0};
    }
};

Digraph seed_even_high_gamma(int n, int mode, bool oriented, std::mt19937& rng) {
    Digraph D(n);
    if (mode == 0 && !oriented) {
        // n/2 disjoint K2*s + 1 arc
        for (int i = 0; i < n; i += 2) { D.add_arc(i, i + 1); D.add_arc(i + 1, i); }
        D.add_arc(0, 2);
    } else if (mode == 1) {
        // Disjoint C4s (+ C6 or K2*) + 1 arc
        int cur = 0;
        if (n % 4 == 2) {
            if (!oriented) { D.add_arc(0, 1); D.add_arc(1, 0); cur = 2; }
            else { for (int i = 0; i < 6; ++i) D.add_arc(i, (i + 1) % 6); cur = 6; }
        }
        while (cur < n) {
            for (int i = 0; i < 4; ++i) D.add_arc(cur + i, cur + (i + 1) % 4);
            cur += 4;
        }
        D.add_arc(0, n - 1);
    } else {
        // T(K2*, k) or T(C4, k) + 1 extra vertex
        if (!oriented && n >= 8) {
            int k = (n - 4) / 2;
            D.add_arc(0, 1); D.add_arc(1, 0);
            D.add_arc(0, 2); D.add_arc(1, 2);
            int cur = 3;
            for (int i = 0; i < k; ++i) { D.add_arc(2, cur); D.add_arc(cur, cur + 1); cur += 2; }
            D.add_arc(0, n - 1);
        } else {
            int k = std::max(1, (n - 6) / 2);
            for (int i = 0; i < 4; ++i) D.add_arc(i, (i + 1) % 4);
            D.add_arc(0, 4); D.add_arc(1, 4);
            int cur = 5;
            for (int i = 0; i < k && cur + 1 < n; ++i) { D.add_arc(4, cur); D.add_arc(cur, cur + 1); cur += 2; }
            for (int v = cur; v < n; ++v) D.add_arc(rng() % v, v);
        }
    }
    if (D.is_cycle_union()) D.add_arc(0, 2);
    return D;
}

Digraph seed_v1d_high_gamma(int n, int mode, bool oriented, std::mt19937& rng) {
    // Vertex 0 is target t. Build tight odd-like structure around t so V1D-QK size is near floor(n/2).
    Digraph D(n);
    if (mode == 0 && !oriented) {
        // t=0 in K2* (0<->1), rest are K2*s or P2s
        D.add_arc(0, 1); D.add_arc(1, 0);
        int cur = 2;
        while (cur + 1 < n) {
            D.add_arc(cur, cur + 1); D.add_arc(cur + 1, cur);
            cur += 2;
        }
        if (cur < n) { D.add_arc(0, cur); D.add_arc(1, cur); }
    } else if (mode == 1) {
        // t=0 is a sink (d^+(t)=0, trivially all out-neighbors essential!), fed by a tight C4/K2* union
        int rem = n - 1;
        int cur = 1;
        if (!oriented && rem % 2 == 0) {
            while (cur + 1 < n) { D.add_arc(cur, cur + 1); D.add_arc(cur + 1, cur); cur += 2; }
        } else {
            while (cur + 3 < n) {
                for (int i = 0; i < 4; ++i) D.add_arc(cur + i, cur + (i + 1) % 4);
                cur += 4;
            }
            if (cur < n) {
                int len = n - cur;
                if (len == 1) { D.add_arc(1, cur); D.add_arc(2, cur); }
                else if (len == 2) { D.add_arc(1, cur); D.add_arc(cur, cur + 1); }
                else if (len == 3) { D.add_arc(cur, cur + 1); D.add_arc(cur + 1, cur + 2); D.add_arc(cur + 2, cur); }
            }
        }
        D.add_arc(1, 0);
    } else {
        // t=0 has d^+(t) = 1 or 2, each with a private out-neighbor
        int k = 1 + (rng() % std::max(1, std::min(3, (n - 3) / 2)));
        for (int i = 0; i < k; ++i) {
            int x = 1 + i, y = 1 + k + i;
            D.add_arc(0, x);
            D.add_arc(x, y);
        }
        int cur = 1 + 2 * k;
        while (cur + 1 < n) {
            if (!oriented) { D.add_arc(cur, cur + 1); D.add_arc(cur + 1, cur); }
            else if (cur + 3 < n) {
                for (int i = 0; i < 4; ++i) D.add_arc(cur + i, cur + (i + 1) % 4);
                cur += 2;
            } else {
                D.add_arc(1 + k, cur); D.add_arc(cur, cur + 1);
            }
            cur += 2;
        }
        if (cur < n) D.add_arc(1 + k, cur);
        D.add_arc(n - 1, 0);
    }
    return D;
}

int main() {
    ExactMinQKSolver solver;
    std::mt19937 rng(202612041);

    std::cout << "=== PART 1: High-Gamma SA for Even-Order Non-Cycle-Union Digraphs (n=8..18) ===\n";
    for (int n : {8, 10, 12, 14, 16, 18}) {
        int target_k = n / 2 - 1;
        int cap = (n <= 12 ? 200 : (n <= 14 ? 100 : 40));
        int restarts = (n <= 12 ? 24 : (n <= 14 ? 16 : (n == 16 ? 10 : 6)));
        int steps = (n <= 12 ? 2500 : (n <= 14 ? 1500 : (n == 16 ? 800 : 400)));
        for (int ori = 0; ori <= 1; ++ori) {
            bool oriented = (ori == 1);
            int best_k = 0, best_cnt = 1e9, ce = 0;
            for (int r = 0; r < restarts; ++r) {
                Digraph D = seed_even_high_gamma(n, r % 3, oriented, rng);
                auto [k, c] = solver.min_qk_and_count(D, target_k, cap, -1);
                // Maximize k (primary), minimize c (secondary) => minimize E = -1000*k + c
                double E = -1000.0 * k + c;
                if (k > best_k || (k == best_k && c < best_cnt)) { best_k = k; best_cnt = c; }
                if (k > target_k) { ++ce; break; }
                for (int step = 0; step < steps; ++step) {
                    double T = 15.0 * std::pow(0.01, (double)step / steps);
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
                    auto [nk, nc] = solver.min_qk_and_count(D, target_k, cap, -1);
                    if (nk > target_k && !D.is_cycle_union()) {
                        best_k = nk; best_cnt = 0; ++ce;
                        std::cout << "!!! EVEN CE n=" << n << " ori=" << oriented << " !!!\n";
                        for (int i = 0; i < n; ++i) std::cout << D.out[i] << (i + 1 == n ? "\n" : ",");
                        break;
                    }
                    double nE = -1000.0 * nk + nc;
                    if (nE <= E || std::uniform_real_distribution<double>(0.0, 1.0)(rng) < std::exp((E - nE) / T)) {
                        E = nE; k = nk; c = nc;
                        if (k > best_k || (k == best_k && c < best_cnt)) { best_k = k; best_cnt = c; }
                    } else {
                        if (had) D.add_arc(u, v);
                        else D.rem_arc(u, v);
                    }
                }
                if (ce) break;
            }
            std::cout << "Even n=" << std::setw(2) << n << " (" << (oriented ? "oriented" : "digons  ")
                      << "): max_gamma=" << best_k << "/" << target_k
                      << ", min_QKs_at_max=" << best_cnt << ", CE=" << ce << "\n";
        }
    }

    std::cout << "\n=== PART 2: High-Gamma SA for Direct V1D-SQK with Essential N^+(t) (n=7..16) ===\n";
    for (int n = 7; n <= 16; ++n) {
        int max_k = n / 2;
        int cap = (n <= 11 ? 200 : (n <= 13 ? 100 : 40));
        int restarts = (n <= 11 ? 20 : (n <= 13 ? 12 : 8));
        int steps = (n <= 11 ? 2000 : (n <= 13 ? 1000 : 500));
        for (int ori = 0; ori <= 1; ++ori) {
            bool oriented = (ori == 1);
            int best_k = 0, best_cnt = 1e9, ce = 0;
            for (int r = 0; r < restarts; ++r) {
                Digraph D = seed_v1d_high_gamma(n, r % 3, oriented, rng);
                auto [k, c] = solver.min_qk_and_count(D, max_k, cap, 0);
                double E = -1000.0 * k + c;
                if (k > best_k || (k == best_k && c < best_cnt)) { best_k = k; best_cnt = c; }
                if (k > max_k) { ++ce; break; }
                for (int step = 0; step < steps; ++step) {
                    double T = 15.0 * std::pow(0.01, (double)step / steps);
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    bool had = D.has_arc(u, v);
                    if (had) {
                        if (__builtin_popcount(D.in[v]) <= 1) continue;
                        D.rem_arc(u, v);
                        if (!D.all_out_t_essential(0)) { D.add_arc(u, v); continue; }
                    } else {
                        if (oriented && D.has_arc(v, u)) continue;
                        D.add_arc(u, v);
                        if (!D.all_out_t_essential(0)) { D.rem_arc(u, v); continue; }
                    }
                    auto [nk, nc] = solver.min_qk_and_count(D, max_k, cap, 0);
                    if (nk > max_k) {
                        best_k = nk; best_cnt = 0; ++ce;
                        std::cout << "!!! V1D CE n=" << n << " ori=" << oriented << " !!!\n";
                        for (int i = 0; i < n; ++i) std::cout << D.out[i] << (i + 1 == n ? "\n" : ",");
                        break;
                    }
                    double nE = -1000.0 * nk + nc;
                    if (nE <= E || std::uniform_real_distribution<double>(0.0, 1.0)(rng) < std::exp((E - nE) / T)) {
                        E = nE; k = nk; c = nc;
                        if (k > best_k || (k == best_k && c < best_cnt)) { best_k = k; best_cnt = c; }
                    } else {
                        if (had) D.add_arc(u, v);
                        else D.rem_arc(u, v);
                    }
                }
                if (ce) break;
            }
            std::cout << "V1D  n=" << std::setw(2) << n << " (" << (oriented ? "oriented" : "digons  ")
                      << "): max_v1d_gamma=" << best_k << "/" << max_k
                      << ", min_V1D_QKs=" << best_cnt << ", CE=" << ce << "\n";
        }
    }
    return 0;
}
