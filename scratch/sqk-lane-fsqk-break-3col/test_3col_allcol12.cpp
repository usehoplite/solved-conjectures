#include "sqk_common.hpp"
#include <iomanip>

// Test F12_allcol = U_{I indep, D-I bip} ( K(D-I) u {K u (I \ N+(K)) : K in K(D - N+[I])} )
// on 3-colorable source-free digraphs, plus deep SA for no_disj in full Q(D) and H+.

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

std::vector<uint32_t> get_allcol_F12(const Digraph& D) {
    int n = D.n;
    uint32_t full = (1u << n) - 1u;
    std::vector<uint32_t> res;
    auto dfs = [&](auto&& self, int idx, uint32_t I, uint32_t forb) -> void {
        if (idx == n) {
            uint32_t U = full ^ I;
            if (is_bipartite_sub(D, U)) {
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

Digraph random_3col(int n, bool allow_digons, std::mt19937& rng) {
    std::uniform_real_distribution<double> U(0.0, 1.0);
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
    std::mt19937 rng(202612);
    std::cout << std::fixed << std::setprecision(4);

    // First verify on the n=10 allcol F1 fail witness from earlier!
    {
        Digraph D(10);
        std::vector<std::pair<int,int>> arcs = {
            {0,1},{0,8},{1,6},{2,0},{2,4},{2,9},{3,1},{4,5},{4,9},{5,0},
            {6,8},{7,0},{7,2},{7,6},{8,1},{8,3},{8,4},{8,9},{9,5},{9,7}
        };
        for (auto [u,v] : arcs) D.add_arc(u,v);
        auto F12 = get_allcol_F12(D);
        std::cout << "n=10 allcol-F1 fail witness: |F12_allcol|=" << F12.size()
                  << " disj=" << count_disjoint_pairs(F12)
                  << " val=" << compute_val_fsqk(10, F12) << "\n";
    }

    for (int n : {9, 10, 11, 12}) {
        int fail_f12 = 0, fail_full = 0;
        double max_vf12 = 0;
        Digraph w_f12;
        bool got_f12 = false;
        int trials = (n <= 10) ? 100 : 50;
        int steps = (n <= 10) ? 400 : 250;
        for (int t = 0; t < trials; ++t) {
            Digraph D = random_3col(n, false, rng);
            auto score = [&](const Digraph& G) -> double {
                auto F12 = get_allcol_F12(G);
                int d = count_disjoint_pairs(F12);
                if (d == 0) {
                    ++fail_f12;
                    double v = compute_val_fsqk(n, F12);
                    if (v > max_vf12) { max_vf12 = v; w_f12 = G; got_f12 = true; }
                }
                return -d - 0.02 * F12.size();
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
            if (!has_disjoint_pair(enumerate_minimal_qks(D))) ++fail_full;
        }
        std::cout << "n=" << n << " | fail_F12_allcol=" << fail_f12
                  << " (max_v=" << max_vf12 << ") | fail_full=" << fail_full << "\n";
        if (got_f12) {
            std::cout << "  [F12_ALLCOL FAIL n=" << n << "] "; print_digraph(w_f12);
        }
    }
    return 0;
}
