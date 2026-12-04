#include "sqk_common.hpp"
#include <iomanip>

// 3-colorable source-free digraphs:
// Test off-coloring / uncolored QK families:
//   F_fixed = U_{i=0..2} K(D - C_i) u U_{i=0..2} {K u (C_i \ N+(K)) : K in K(D - N+[C_i])}
//   F_allcol = U { K(D - I) : I indep, D - I bipartite }
//   F_maxbip = { K in K(D[U]) : U maximal bipartite } cap Q(D)
//   F_peel   = exists Q1 in Q_min(D), Q2 in K(D - Q1) (so Q2 in Q(D) disjoint from Q1)
//   F_full   = Q_min(D)

bool is_bipartite_sub(const Digraph& D, uint32_t sub) {
    int color[32];
    for (int i = 0; i < D.n; ++i) color[i] = -1;
    int q[32];
    for (int s = 0; s < D.n; ++s) {
        if (!((sub >> s) & 1u) || color[s] != -1) continue;
        int head = 0, tail = 0;
        color[s] = 0;
        q[tail++] = s;
        while (head < tail) {
            int u = q[head++];
            uint32_t nbrs = (D.out[u] | D.in[u]) & sub;
            while (nbrs) {
                int v = __builtin_ctz(nbrs);
                nbrs &= nbrs - 1;
                if (color[v] == -1) {
                    color[v] = color[u] ^ 1;
                    q[tail++] = v;
                } else if (color[v] == color[u]) {
                    return false;
                }
            }
        }
    }
    return true;
}

std::vector<uint32_t> get_fixed_F12(const Digraph& D, const uint32_t C[3]) {
    uint32_t full = (1u << D.n) - 1u;
    std::vector<uint32_t> res;
    for (int i = 0; i < 3; ++i) {
        // F1: K(D - C_i)
        auto ks = enumerate_kernels_on(D, full ^ C[i]);
        for (uint32_t K : ks) res.push_back(K);
        // F2: K in K(D - N+[C_i]), lift K u (C_i \ N+(K))
        uint32_t sub = full & ~D.closed_out(C[i]);
        auto ks2 = enumerate_kernels_on(D, sub);
        for (uint32_t K : ks2) {
            uint32_t Q = K | (C[i] & ~D.closed_out(K));
            if (D.is_qk(Q)) res.push_back(Q);
        }
    }
    return filter_minimal(std::move(res));
}

// Enumerate all maximal bipartite induced subdigraphs (for n <= 14)
std::vector<uint32_t> get_maxbip_qks(const Digraph& D, std::vector<uint32_t>& out_allcol) {
    int n = D.n;
    uint32_t full = (1u << n) - 1u;
    std::vector<uint32_t> max_bips;
    std::vector<uint32_t> allcol_res;

    // Enumerate independent sets I (candidate V \ U) for allcol, and maximal bipartite subsets U via branch-and-bound
    // Actually, for n <= 13, we can find all maximal bipartite sets by enumerating all pairs of disjoint indep sets (A, B)
    // or simply: if D[U] is bipartite, U = A u B with A, B independent!
    // Better: find all maximal bipartite sets U directly:
    //   Maintain current bipartite set U (with a valid 2-coloring? Careful: a disconnected bipartite graph has multiple 2-colorings,
    //   so test is_bipartite_sub directly on maximal subsets via Bron-Kerbosch-like DFS).
    auto dfs = [&](auto&& self, int idx, uint32_t U) -> void {
        if (idx == n) {
            // Check maximality
            for (int v = 0; v < n; ++v) {
                if (!((U >> v) & 1u) && is_bipartite_sub(D, U | (1u << v))) return;
            }
            max_bips.push_back(U);
            return;
        }
        if (is_bipartite_sub(D, U | (1u << idx))) {
            self(self, idx + 1, U | (1u << idx));
        }
        self(self, idx + 1, U);
    };
    dfs(dfs, 0, 0);

    std::vector<uint32_t> maxbip_qks;
    for (uint32_t U : max_bips) {
        auto ks = enumerate_kernels_on(D, U);
        bool comp_indep = D.is_indep(full ^ U);
        for (uint32_t K : ks) {
            if (D.is_qk(K)) maxbip_qks.push_back(K);
            if (comp_indep) allcol_res.push_back(K);
        }
    }
    // Also for allcol, check any indep I where D-I is bipartite (might not be maximal bipartite if adding a vertex of I keeps it bipartite,
    // though if adding v in I keeps D-I bipartite then v's removal wasn't needed; still check all indep I)
    auto dfs_ind = [&](auto&& self, int idx, uint32_t I, uint32_t forb) -> void {
        if (idx == n) {
            uint32_t U = full ^ I;
            if (is_bipartite_sub(D, U)) {
                auto ks = enumerate_kernels_on(D, U);
                for (uint32_t K : ks) allcol_res.push_back(K);
            }
            return;
        }
        if (!((forb >> idx) & 1u)) {
            self(self, idx + 1, I | (1u << idx), forb | D.out[idx] | D.in[idx] | (1u << idx));
        }
        self(self, idx + 1, I, forb);
    };
    dfs_ind(dfs_ind, 0, 0, 0);

    out_allcol = filter_minimal(std::move(allcol_res));
    return filter_minimal(std::move(maxbip_qks));
}

bool has_peel_pair(const Digraph& D, const std::vector<uint32_t>& minQ) {
    uint32_t full = (1u << D.n) - 1u;
    for (uint32_t Q1 : minQ) {
        auto ks = enumerate_kernels_on(D, full ^ Q1);
        if (!ks.empty()) return true;
    }
    return false;
}

Digraph random_3col(int n, bool allow_digons, uint32_t C[3], std::mt19937& rng) {
    std::uniform_real_distribution<double> U(0.0, 1.0);
    C[0] = C[1] = C[2] = 0;
    for (int i = 0; i < n; ++i) C[i % 3] |= (1u << i);
    while (true) {
        Digraph D(n);
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                if ((i % 3) == (j % 3)) continue;
                double r = U(rng);
                if (r < 0.30) D.add_arc(i, j);
                else if (r < 0.60) D.add_arc(j, i);
                else if (allow_digons && r < 0.70) { D.add_arc(i, j); D.add_arc(j, i); }
            }
        }
        if (D.is_source_free()) return D;
    }
}

bool mutate_3col(Digraph& D, bool allow_digons, std::mt19937& rng) {
    int n = D.n;
    Digraph old = D;
    int i = rng() % n, j = rng() % n;
    if ((i % 3) == (j % 3)) return false;
    if (i > j) std::swap(i, j);
    int mode = allow_digons ? (rng() % 4) : (rng() % 3);
    D.remove_arc(i, j); D.remove_arc(j, i);
    if (mode == 1) D.add_arc(i, j);
    else if (mode == 2) D.add_arc(j, i);
    else if (mode == 3) { D.add_arc(i, j); D.add_arc(j, i); }
    if (!D.is_source_free()) { D = old; return false; }
    return true;
}

int main() {
    std::mt19937 rng(123);
    std::cout << std::fixed << std::setprecision(4);

    for (bool allow_digons : {false, true}) {
        std::cout << "=== 3-Colorable Source-Free Digraphs (allow_digons=" << allow_digons << ") ===\n";
        for (int n : {7, 8, 9, 10, 11}) {
            uint32_t C[3];
            int fail_fixed = 0, fail_allcol = 0, fail_maxbip = 0, fail_peel = 0, fail_full = 0;
            double max_val_fixed = 0, max_val_allcol = 0, max_val_maxbip = 0, max_val_full = 0;
            Digraph w_fixed, w_allcol, w_maxbip, w_peel;
            bool got_fixed = false, got_allcol = false, got_maxbip = false, got_peel = false;

            int trials = (n <= 9) ? 20 : 12;
            int steps = (n <= 9) ? 180 : 100;
            for (int t = 0; t < trials; ++t) {
                Digraph D = random_3col(n, allow_digons, C, rng);
                int target = t % 4; // 0: fixed, 1: allcol, 2: maxbip, 3: peel/full
                auto eval = [&](const Digraph& G) {
                    auto minQ = enumerate_minimal_qks(G);
                    auto Ffix = get_fixed_F12(G, C);
                    std::vector<uint32_t> Fall;
                    auto Fmb = get_maxbip_qks(G, Fall);
                    bool d_fix = has_disjoint_pair(Ffix);
                    bool d_all = has_disjoint_pair(Fall);
                    bool d_mb = has_disjoint_pair(Fmb);
                    bool d_peel = has_peel_pair(G, minQ);
                    bool d_full = has_disjoint_pair(minQ);

                    if (!d_fix) { ++fail_fixed; if (!got_fixed) { got_fixed = true; w_fixed = G; } }
                    if (!d_all) { ++fail_allcol; if (!got_allcol) { got_allcol = true; w_allcol = G; } }
                    if (!d_mb)  { ++fail_maxbip; if (!got_maxbip) { got_maxbip = true; w_maxbip = G; } }
                    if (!d_peel){ ++fail_peel; if (!got_peel) { got_peel = true; w_peel = G; } }
                    if (!d_full) ++fail_full;

                    double vf = compute_val_fsqk(n, minQ);
                    double vfix = compute_val_fsqk(n, Ffix);
                    double vall = compute_val_fsqk(n, Fall);
                    double vmb = compute_val_fsqk(n, Fmb);
                    max_val_full = std::max(max_val_full, vf);
                    max_val_fixed = std::max(max_val_fixed, vfix);
                    max_val_allcol = std::max(max_val_allcol, vall);
                    max_val_maxbip = std::max(max_val_maxbip, vmb);

                    if (target == 0) return vfix + (d_fix ? 0.0 : 0.5);
                    if (target == 1) return vall + (d_all ? 0.0 : 0.5);
                    if (target == 2) return vmb + (d_mb ? 0.0 : 0.5);
                    return vf + (d_peel ? 0.0 : 0.3) + (d_full ? 0.0 : 1.0);
                };
                double cur = eval(D);
                for (int s = 0; s < steps; ++s) {
                    Digraph cand = D;
                    if (!mutate_3col(cand, allow_digons, rng)) continue;
                    double nxt = eval(cand);
                    double temp = 0.06 * (1.0 - s / (double)steps) + 0.005;
                    if (nxt >= cur || std::uniform_real_distribution<double>(0,1)(rng) < std::exp((nxt - cur)/temp)) {
                        D = cand; cur = nxt;
                    }
                }
            }
            std::cout << "n=" << n
                      << " | val(fix/all/mb/full)=" << max_val_fixed << "/" << max_val_allcol
                      << "/" << max_val_maxbip << "/" << max_val_full
                      << " | no_disj(fix/all/mb/peel/full)=" << fail_fixed << "/" << fail_allcol
                      << "/" << fail_maxbip << "/" << fail_peel << "/" << fail_full << "\n";
            if (got_fixed && n == 9 && !allow_digons) {
                std::cout << "  [n=9 fixed F12 fail] "; print_digraph(w_fixed);
            }
            if (got_allcol && n <= 10) {
                std::cout << "  [allcol fail n=" << n << "] "; print_digraph(w_allcol);
            }
            if (got_maxbip && n <= 10) {
                std::cout << "  [maxbip fail n=" << n << "] "; print_digraph(w_maxbip);
            }
            if (got_peel && n <= 10) {
                std::cout << "  [peel fail n=" << n << "] "; print_digraph(w_peel);
            }
        }
    }
    return 0;
}
