#include "sqk_common.hpp"
#include <iomanip>

// Test F12_allcol on DENSE (near-complete 3-partite, uniquely 3-colorable) source-free digraphs!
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

std::vector<uint32_t> get_allcol_F12(const Digraph& D, int& num_3cols) {
    int n = D.n;
    uint32_t full = (1u << n) - 1u;
    std::vector<uint32_t> res;
    num_3cols = 0;
    auto dfs = [&](auto&& self, int idx, uint32_t I, uint32_t forb) -> void {
        if (idx == n) {
            uint32_t U = full ^ I;
            if (I != 0 && is_bipartite_sub(D, U)) {
                ++num_3cols;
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

Digraph random_dense_3col(int n, std::mt19937& rng) {
    std::uniform_real_distribution<double> U(0.0, 1.0);
    while (true) {
        Digraph D(n);
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j) {
                if ((i % 3) == (j % 3)) continue;
                double r = U(rng);
                if (r < 0.45) D.add_arc(i, j);
                else if (r < 0.90) D.add_arc(j, i);
            }
        if (D.is_source_free()) return D;
    }
}

bool mutate_dense_3col(Digraph& D, std::mt19937& rng) {
    int n = D.n;
    Digraph old = D;
    int i = rng() % n, j = rng() % n;
    if ((i % 3) == (j % 3)) return false;
    if (i > j) std::swap(i, j);
    // Keep high density: 40% i->j, 40% j->i, 20% none
    int r = rng() % 5;
    D.remove_arc(i, j); D.remove_arc(j, i);
    if (r < 2) D.add_arc(i, j);
    else if (r < 4) D.add_arc(j, i);
    if (!D.is_source_free()) { D = old; return false; }
    return true;
}

int main() {
    std::mt19937 rng(424242);
    std::cout << std::fixed << std::setprecision(4);
    for (int n : {8, 9, 10, 11}) {
        int fail = 0, unique_hits = 0, fail_full = 0;
        double max_v = 0;
        Digraph bestW;
        bool got = false;
        for (int t = 0; t < 100; ++t) {
            Digraph D = random_dense_3col(n, rng);
            auto score = [&](const Digraph& G) -> double {
                int nc = 0;
                auto F12 = get_allcol_F12(G, nc);
                if (nc == 3) ++unique_hits;
                int d = count_disjoint_pairs(F12);
                if (d == 0) {
                    ++fail;
                    double v = compute_val_fsqk(n, F12);
                    if (v > max_v) { max_v = v; bestW = G; got = true; }
                }
                return -d - 0.1 * nc;
            };
            double cur = score(D);
            for (int s = 0; s < 350; ++s) {
                Digraph cand = D;
                if (!mutate_dense_3col(cand, rng)) continue;
                double nxt = score(cand);
                double temp = 1.5 * (1.0 - s / 350.0) + 0.05;
                if (nxt >= cur || std::uniform_real_distribution<double>(0,1)(rng) < std::exp((nxt - cur)/temp)) {
                    D = cand; cur = nxt;
                }
            }
            if (!has_disjoint_pair(enumerate_minimal_qks(D))) ++fail_full;
        }
        std::cout << "n=" << n << " unique_3col_hits=" << unique_hits
                  << " fail_F12_allcol=" << fail << " (max_v=" << max_v
                  << ") fail_full=" << fail_full << "\n";
        if (got) {
            int nc = 0;
            auto F12 = get_allcol_F12(bestW, nc);
            auto minQ = enumerate_minimal_qks(bestW);
            std::cout << "  [F12_ALLCOL FAIL n=" << n << " nc=" << nc
                      << " |F12|=" << F12.size() << " |minQ|=" << minQ.size()
                      << " disj(minQ)=" << count_disjoint_pairs(minQ)
                      << " val(minQ)=" << compute_val_fsqk(n, minQ) << "] ";
            print_digraph(bestW);
        }
    }
    return 0;
}
