#include "sqk_common.hpp"
#include <iomanip>

// Deep SA on 3-colorable source-free digraphs specifically targeting:
//   1) F_fixed (to inspect the n=9 obstruction and its disjoint pairs!)
//   2) F_allcol = U { K(D - I) : I indep, D - I bipartite }
//   3) F_peel = exists Q1 in Q_min(D), Q2 in K(D - Q1)
//   4) F_full = Q_min(D)

bool is_bipartite_sub(const Digraph& D, uint32_t sub) {
    int color[32];
    for (int i = 0; i < D.n; ++i) color[i] = -1;
    int q[32];
    for (int s = 0; s < D.n; ++s) {
        if (!((sub >> s) & 1u) || color[s] != -1) continue;
        int head = 0, tail = 0;
        color[s] = 0; q[tail++] = s;
        while (head < tail) {
            int u = q[head++];
            uint32_t nbrs = (D.out[u] | D.in[u]) & sub;
            while (nbrs) {
                int v = __builtin_ctz(nbrs); nbrs &= nbrs - 1;
                if (color[v] == -1) { color[v] = color[u] ^ 1; q[tail++] = v; }
                else if (color[v] == color[u]) return false;
            }
        }
    }
    return true;
}

std::vector<uint32_t> get_fixed_F12(const Digraph& D, const uint32_t C[3]) {
    uint32_t full = (1u << D.n) - 1u;
    std::vector<uint32_t> res;
    for (int i = 0; i < 3; ++i) {
        for (uint32_t K : enumerate_kernels_on(D, full ^ C[i])) res.push_back(K);
        uint32_t sub = full & ~D.closed_out(C[i]);
        for (uint32_t K : enumerate_kernels_on(D, sub)) {
            uint32_t Q = K | (C[i] & ~D.closed_out(K));
            if (D.is_qk(Q)) res.push_back(Q);
        }
    }
    return filter_minimal(std::move(res));
}

std::vector<uint32_t> get_allcol_qks(const Digraph& D) {
    int n = D.n;
    uint32_t full = (1u << n) - 1u;
    std::vector<uint32_t> res;
    auto dfs = [&](auto&& self, int idx, uint32_t I, uint32_t forb) -> void {
        if (idx == n) {
            uint32_t U = full ^ I;
            if (is_bipartite_sub(D, U)) {
                for (uint32_t K : enumerate_kernels_on(D, U)) res.push_back(K);
            }
            return;
        }
        if (!((forb >> idx) & 1u)) {
            self(self, idx + 1, I | (1u << idx), forb | D.out[idx] | D.in[idx] | (1u << idx));
        }
        self(self, idx + 1, I, forb);
    };
    dfs(dfs, 0, 0, 0);
    return filter_minimal(std::move(res));
}

int count_peel_pairs(const Digraph& D, const std::vector<uint32_t>& minQ) {
    uint32_t full = (1u << D.n) - 1u;
    int cnt = 0;
    for (uint32_t Q1 : minQ) {
        cnt += (int)enumerate_kernels_on(D, full ^ Q1).size();
    }
    return cnt;
}

Digraph random_3col(int n, bool allow_digons, uint32_t C[3], std::mt19937& rng) {
    std::uniform_real_distribution<double> U(0.0, 1.0);
    C[0] = C[1] = C[2] = 0;
    for (int i = 0; i < n; ++i) C[i % 3] |= (1u << i);
    while (true) {
        Digraph D(n);
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j) {
                if ((i % 3) == (j % 3)) continue;
                double r = U(rng);
                if (r < 0.35) D.add_arc(i, j);
                else if (r < 0.70) D.add_arc(j, i);
                else if (allow_digons && r < 0.80) { D.add_arc(i, j); D.add_arc(j, i); }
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
    int m = allow_digons ? (rng() % 4) : (rng() % 3);
    D.remove_arc(i, j); D.remove_arc(j, i);
    if (m == 1) D.add_arc(i, j);
    else if (m == 2) D.add_arc(j, i);
    else if (m == 3) { D.add_arc(i, j); D.add_arc(j, i); }
    if (!D.is_source_free()) { D = old; return false; }
    return true;
}

int main() {
    std::mt19937 rng(999);
    std::cout << std::fixed << std::setprecision(4);

    for (int n : {9, 10, 11, 12}) {
        uint32_t C[3];
        int fail_fix = 0, fail_all = 0, fail_peel = 0, fail_full = 0;
        double max_vfix = 0, max_vall = 0;
        Digraph w_fix, w_all, w_peel;
        bool got_fix = false, got_all = false, got_peel = false;

        int trials = (n <= 10) ? 80 : 40;
        int steps = (n <= 10) ? 400 : 250;
        for (int t = 0; t < trials; ++t) {
            Digraph D = random_3col(n, false, C, rng);
            int target = t % 3;
            auto score = [&](const Digraph& G) -> double {
                if (target == 0) {
                    auto Ffix = get_fixed_F12(G, C);
                    int d = count_disjoint_pairs(Ffix);
                    if (d == 0) {
                        ++fail_fix;
                        double v = compute_val_fsqk(n, Ffix);
                        if (v > max_vfix) { max_vfix = v; w_fix = G; got_fix = true; }
                    }
                    return -d - 0.01 * Ffix.size();
                } else if (target == 1) {
                    auto Fall = get_allcol_qks(G);
                    int d = count_disjoint_pairs(Fall);
                    if (d == 0) {
                        ++fail_all;
                        double v = compute_val_fsqk(n, Fall);
                        if (v > max_vall) { max_vall = v; w_all = G; got_all = true; }
                    }
                    return -d - 0.01 * Fall.size();
                } else {
                    auto minQ = enumerate_minimal_qks(G);
                    int p = count_peel_pairs(G, minQ);
                    int df = count_disjoint_pairs(minQ);
                    if (p == 0) { ++fail_peel; if (!got_peel) { got_peel = true; w_peel = G; } }
                    if (df == 0) ++fail_full;
                    return -p - 0.1 * df;
                }
            };
            double cur = score(D);
            for (int s = 0; s < steps; ++s) {
                Digraph cand = D;
                if (!mutate_3col(cand, false, rng)) continue;
                double nxt = score(cand);
                double temp = 2.0 * (1.0 - s / (double)steps) + 0.1;
                if (nxt >= cur || std::uniform_real_distribution<double>(0,1)(rng) < std::exp((nxt - cur)/temp)) {
                    D = cand; cur = nxt;
                }
            }
        }
        std::cout << "n=" << n
                  << " | fail_fix=" << fail_fix << " (max_v=" << max_vfix << ")"
                  << " | fail_allcol=" << fail_all << " (max_v=" << max_vall << ")"
                  << " | fail_peel=" << fail_peel
                  << " | fail_full=" << fail_full << "\n";
        if (got_fix && n == 9) {
            std::cout << "  [FIXED FAIL n=9] "; print_digraph(w_fix);
            auto minQ = enumerate_minimal_qks(w_fix);
            auto Fall = get_allcol_qks(w_fix);
            std::cout << "    |minQ|=" << minQ.size() << " disj(minQ)=" << count_disjoint_pairs(minQ)
                      << " |Fall|=" << Fall.size() << " disj(Fall)=" << count_disjoint_pairs(Fall)
                      << " peel_pairs=" << count_peel_pairs(w_fix, minQ) << "\n";
        }
        if (got_all) {
            std::cout << "  [ALLCOL FAIL n=" << n << "] "; print_digraph(w_all);
        }
        if (got_peel) {
            std::cout << "  [PEEL FAIL n=" << n << "] "; print_digraph(w_peel);
        }
    }
    return 0;
}
