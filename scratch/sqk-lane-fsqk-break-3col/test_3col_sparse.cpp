#include "sqk_common.hpp"
#include <iomanip>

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

std::vector<uint32_t> get_allcol_F12(const Digraph& D) {
    int n = D.n;
    uint32_t full = (1u << n) - 1u;
    std::vector<uint32_t> res;
    auto dfs = [&](auto&& self, int idx, uint32_t I, uint32_t forb) -> void {
        if (idx == n) {
            uint32_t U = full ^ I;
            if (I != 0 && is_bipartite_sub(D, U)) {
                for (uint32_t K : enumerate_kernels_on(D, U)) res.push_back(K);
                uint32_t sub = full & ~D.closed_out(I);
                for (uint32_t K : enumerate_kernels_on(D, sub)) {
                    uint32_t Q = K | (I & ~D.closed_out(K));
                    if (D.is_qk(Q)) res.push_back(Q);
                }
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

int main() {
    std::mt19937 rng(1337);
    std::cout << std::fixed << std::setprecision(4);

    for (int n : {9, 10}) {
        int fail_fix = 0, fail_all = 0;
        Digraph w_fix, w_all;
        bool got_fix = false, got_all = false;
        for (int t = 0; t < 300; ++t) {
            uint32_t C[3] = {0, 0, 0};
            int col[32];
            for (int i = 0; i < n; ++i) { col[i] = i % 3; C[col[i]] |= (1u << i); }
            // Random sparse 3-col
            Digraph D(n);
            double p = 0.25 + 0.35 * ((t % 5) / 4.0);
            while (true) {
                D = Digraph(n);
                for (int i = 0; i < n; ++i)
                    for (int j = i + 1; j < n; ++j) {
                        if (col[i] == col[j]) continue;
                        double r = std::uniform_real_distribution<double>(0,1)(rng);
                        if (r < p * 0.5) D.add_arc(i, j);
                        else if (r < p) D.add_arc(j, i);
                    }
                if (D.is_source_free()) break;
            }
            bool target_all = (t % 2 == 1);
            auto score = [&](const Digraph& G) -> double {
                if (!target_all) {
                    auto F = get_fixed_F12(G, C);
                    int d = count_disjoint_pairs(F);
                    if (d == 0) {
                        ++fail_fix;
                        if (!got_fix) { got_fix = true; w_fix = G; }
                    }
                    return -d - 0.05 * F.size();
                } else {
                    auto F = get_allcol_F12(G);
                    int d = count_disjoint_pairs(F);
                    if (d == 0) {
                        ++fail_all;
                        if (!got_all) { got_all = true; w_all = G; }
                    }
                    return -d - 0.05 * F.size();
                }
            };
            double cur = score(D);
            for (int s = 0; s < 300; ++s) {
                Digraph cand = D;
                int i = rng() % n, j = rng() % n;
                if (col[i] == col[j]) continue;
                if (i > j) std::swap(i, j);
                int m = rng() % 3;
                cand.remove_arc(i, j); cand.remove_arc(j, i);
                if (m == 1) cand.add_arc(i, j);
                else if (m == 2) cand.add_arc(j, i);
                if (!cand.is_source_free()) continue;
                double nxt = score(cand);
                double temp = 1.0 * (1.0 - s / 300.0) + 0.05;
                if (nxt >= cur || std::uniform_real_distribution<double>(0,1)(rng) < std::exp((nxt - cur)/temp)) {
                    D = cand; cur = nxt;
                }
            }
        }
        std::cout << "n=" << n << " fail_fix=" << fail_fix << " fail_all=" << fail_all << "\n";
        if (got_fix) {
            uint32_t C[3] = {0, 0, 0};
            for (int i = 0; i < n; ++i) C[i % 3] |= (1u << i);
            auto Ffix = get_fixed_F12(w_fix, C);
            auto Fall = get_allcol_F12(w_fix);
            auto minQ = enumerate_minimal_qks(w_fix);
            std::cout << "  [FIX FAIL n=" << n << "] |Ffix|=" << Ffix.size()
                      << " disj(Ffix)=" << count_disjoint_pairs(Ffix)
                      << " val(Ffix)=" << compute_val_fsqk(n, Ffix)
                      << " | |Fall|=" << Fall.size()
                      << " disj(Fall)=" << count_disjoint_pairs(Fall)
                      << " val(Fall)=" << compute_val_fsqk(n, Fall)
                      << " | |minQ|=" << minQ.size()
                      << " disj(minQ)=" << count_disjoint_pairs(minQ)
                      << " val(minQ)=" << compute_val_fsqk(n, minQ) << "\n  ";
            print_digraph(w_fix);
        }
        if (got_all) {
            auto Fall = get_allcol_F12(w_all);
            auto minQ = enumerate_minimal_qks(w_all);
            std::cout << "  [ALLCOL F12 FAIL n=" << n << "] |Fall|=" << Fall.size()
                      << " val(Fall)=" << compute_val_fsqk(n, Fall)
                      << " | disj(minQ)=" << count_disjoint_pairs(minQ)
                      << " val(minQ)=" << compute_val_fsqk(n, minQ) << "\n  ";
            print_digraph(w_all);
        }
    }
    return 0;
}
