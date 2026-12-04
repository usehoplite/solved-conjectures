#include <iostream>
#include <vector>
#include <cstdint>
#include <random>
#include <algorithm>
#include <cmath>
#include <iomanip>

// Direct V1D-SQK adversarial SA for n = 7..16, specifically seeding and maintaining
// (D, t) where every x in N^+(t) is essential (has a private out-neighbor y_x with N^-(y_x)={x}).

struct Digraph {
    int n;
    uint32_t out[20];
    uint32_t in[20];
    Digraph(int n_ = 0) : n(n_) {
        for (int i = 0; i < 20; ++i) out[i] = in[i] = 0;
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

struct V1DSolver {
    int n, target, max_k, cap;
    uint32_t full, target_dom_set;
    uint32_t adj[20], reach2[20], rev_reach2[20];
    int count, min_sz;

    void init(const Digraph& D, int t, int mk, int cp) {
        n = D.n; target = t; max_k = mk; cap = cp;
        full = (1u << n) - 1u;
        target_dom_set = (1u << t) | D.in[t];
        count = 0;
        min_sz = mk + 1;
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
        if (count >= cap) return;
        if (dom == full && t_dom) {
            ++count;
            if (k < min_sz) min_sz = k;
            return;
        }
        if (k == max_k) return;

        uint32_t best_cands = 0;
        int best_cnt = 100;

        if (!t_dom) {
            uint32_t cands = target_dom_set & avail;
            int cnt = __builtin_popcount(cands);
            if (cnt == 0) return;
            best_cnt = cnt;
            best_cands = cands;
        }

        uint32_t uncov = full & ~dom;
        uint32_t u = uncov;
        while (u) {
            int v = __builtin_ctz(u);
            u &= u - 1;
            uint32_t cands = rev_reach2[v] & avail;
            int cnt = __builtin_popcount(cands);
            if (cnt == 0) return;
            if (cnt < best_cnt) {
                best_cnt = cnt;
                best_cands = cands;
                if (cnt == 1) break;
            }
        }

        uint32_t cur_avail = avail;
        uint32_t c = best_cands;
        while (c && count < cap) {
            int x = __builtin_ctz(c);
            c &= c - 1;
            dfs(k + 1, cur_avail & ~adj[x], dom | reach2[x], t_dom || ((target_dom_set >> x) & 1u));
            cur_avail &= ~(1u << x);
        }
    }

    std::pair<int, int> solve(const Digraph& D, int t, int mk, int cp) {
        init(D, t, mk, cp);
        dfs(0, full, 0, false);
        return {min_sz, count};
    }
};

Digraph seed_essential_v1d(int n, int d_out_t, bool oriented, std::mt19937& rng) {
    // Vertex 0 is target t.
    // Vertices 1..d_out_t are N^+(t), and d_out_t+1..2*d_out_t are private out-neighbors y_x with N^-(y_x)={x}.
    Digraph D(n);
    int k = std::min(d_out_t, (n - 2) / 2);
    for (int i = 0; i < k; ++i) {
        int x = 1 + i;
        int y = 1 + k + i;
        D.add_arc(0, x);
        D.add_arc(x, y);
    }
    // Give t an in-neighbor from remaining vertices (or from a y_x)
    int rem_start = 1 + 2 * k;
    int t_in = (rem_start < n) ? rem_start : (1 + k);
    D.add_arc(t_in, 0);
    // Make remaining vertices source-free, never adding extra in-arcs to y_x (indices 1+k .. 2k)
    uint32_t priv_mask = 0;
    for (int i = 0; i < k; ++i) priv_mask |= (1u << (1 + k + i));
    for (int v = rem_start; v < n; ++v) {
        int u;
        do { u = rng() % n; } while (u == v || (oriented && D.has_arc(v, u)));
        D.add_arc(u, v);
    }
    // Add some random extra arcs not entering priv_mask and not leaving t
    int extra = 2 + (rng() % n);
    for (int e = 0; e < extra; ++e) {
        int u = rng() % n, v = rng() % n;
        if (u == v || u == 0 || ((priv_mask >> v) & 1u)) continue;
        if (oriented && D.has_arc(v, u)) continue;
        D.add_arc(u, v);
    }
    return D;
}

int main() {
    V1DSolver solver;
    std::mt19937 rng(987654321);
    std::cout << "=== Direct V1D-SQK Adversarial SA (Essential N^+(t) Seeded & Enforced) ===\n";
    for (int n = 7; n <= 16; ++n) {
        int max_k = n / 2;
        int cap = (n <= 11 ? 300 : (n <= 13 ? 150 : 60));
        int restarts = (n <= 11 ? 20 : (n <= 13 ? 12 : 8));
        int steps = (n <= 11 ? 2500 : (n <= 13 ? 1500 : 800));
        for (int ori = 0; ori <= 1; ++ori) {
            bool oriented = (ori == 1);
            int best_cnt = 1e9;
            int best_min_sz = 0;
            int ce = 0;
            for (int r = 0; r < restarts; ++r) {
                int d_out = r % ((n - 1) / 2); // includes d_out=0 (sink t!) and d_out=1,2,...
                Digraph D = seed_essential_v1d(n, d_out, oriented, rng);
                auto [mn, cnt] = solver.solve(D, 0, max_k, cap);
                double E = cnt;
                if (cnt < best_cnt || (cnt == best_cnt && mn > best_min_sz)) {
                    best_cnt = cnt; best_min_sz = mn;
                }
                if (cnt == 0) {
                    ++ce;
                    std::cout << "!!! V1D COUNTEREXAMPLE n=" << n << " ori=" << oriented << " !!!\n";
                    for (int i = 0; i < n; ++i) std::cout << D.out[i] << (i + 1 == n ? "\n" : ",");
                    break;
                }
                for (int step = 0; step < steps; ++step) {
                    double T = 8.0 * std::pow(0.01, (double)step / steps);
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
                    auto [nmn, ncnt] = solver.solve(D, 0, max_k, cap);
                    if (ncnt == 0) {
                        best_cnt = 0; best_min_sz = max_k + 1; ++ce;
                        std::cout << "!!! V1D COUNTEREXAMPLE n=" << n << " ori=" << oriented << " !!!\n";
                        for (int i = 0; i < n; ++i) std::cout << D.out[i] << (i + 1 == n ? "\n" : ",");
                        break;
                    }
                    double nE = ncnt;
                    if (nE <= E || std::uniform_real_distribution<double>(0.0, 1.0)(rng) < std::exp((E - nE) / T)) {
                        E = nE; cnt = ncnt; mn = nmn;
                        if (cnt < best_cnt || (cnt == best_cnt && mn > best_min_sz)) {
                            best_cnt = cnt; best_min_sz = mn;
                        }
                    } else {
                        if (had) D.add_arc(u, v);
                        else D.rem_arc(u, v);
                    }
                }
                if (ce) break;
            }
            std::cout << "n=" << std::setw(2) << n << " (" << (oriented ? "oriented" : "digons  ")
                      << "): min_V1D_QKs=" << best_cnt
                      << ", best_min_sz=" << best_min_sz << "/" << max_k
                      << ", CE=" << ce << "\n";
        }
    }
    return 0;
}
