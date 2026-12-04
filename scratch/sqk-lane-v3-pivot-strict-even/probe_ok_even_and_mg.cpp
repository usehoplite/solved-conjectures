#include <algorithm>
#include <cstdint>
#include <iostream>
#include <random>
#include <string>
#include <vector>

using u64 = uint64_t;
static inline int popc(u64 x) { return __builtin_popcountll(x); }
static inline int ctz(u64 x) { return __builtin_ctzll(x); }

struct Digraph {
    int n = 0;
    std::vector<u64> out, inn;
    Digraph() = default;
    Digraph(int n_) : n(n_), out(n_, 0), inn(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        inn[v] |= (1ULL << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        inn[v] &= ~(1ULL << u);
    }
    bool source_free() const {
        for (int i = 0; i < n; ++i) if (inn[i] == 0) return false;
        return true;
    }
    u64 all_mask() const { return (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL); }
};

int min_qk_size(const Digraph& D, u64* best_qk_out = nullptr) {
    int n = D.n;
    u64 all = D.all_mask();
    std::vector<u64> r2(n, 0), adj(n, 0);
    for (int i = 0; i < n; ++i) {
        u64 r = (1ULL << i) | D.out[i];
        u64 o = D.out[i];
        while (o) { int j = ctz(o); o &= o - 1; r |= D.out[j]; }
        r2[i] = r;
        adj[i] = (1ULL << i) | D.out[i] | D.inn[i];
    }
    std::vector<int> ord(n);
    for (int i = 0; i < n; ++i) ord[i] = i;
    std::sort(ord.begin(), ord.end(), [&](int a, int b) {
        return popc(r2[a]) > popc(r2[b]);
    });
    std::vector<u64> r2o(n), adjo(n);
    for (int i = 0; i < n; ++i) { r2o[i] = r2[ord[i]]; adjo[i] = adj[ord[i]]; }
    std::vector<u64> suf(n + 1, 0);
    for (int i = n - 1; i >= 0; --i) suf[i] = suf[i + 1] | r2o[i];

    int best = n + 1;
    u64 best_q = 0;
    auto dfs = [&](auto&& self, int idx, int sz, u64 cur, u64 cov, u64 avail) -> void {
        if (sz >= best) return;
        if (cov == all) {
            best = sz;
            best_q = cur;
            return;
        }
        if (idx >= n) return;
        if ((cov | suf[idx]) != all) return;
        u64 mc = cov;
        for (int j = idx; j < n; ++j) if (avail & (1ULL << ord[j])) mc |= r2o[j];
        if (mc != all) return;
        int u = ord[idx];
        if (avail & (1ULL << u)) {
            self(self, idx + 1, sz + 1, cur | (1ULL << u), cov | r2o[idx], avail & ~adjo[idx]);
        }
        self(self, idx + 1, sz, cur, cov, avail & ~(1ULL << u));
    };
    dfs(dfs, 0, 0, 0, 0, all);
    if (best_qk_out) *best_qk_out = best_q;
    return best;
}

int min_qk_1dom(const Digraph& D, int t) {
    int n = D.n;
    u64 all = D.all_mask();
    u64 hit_t = (1ULL << t) | D.inn[t];
    std::vector<u64> r2(n, 0), adj(n, 0);
    for (int i = 0; i < n; ++i) {
        u64 r = (1ULL << i) | D.out[i];
        u64 o = D.out[i];
        while (o) { int j = ctz(o); o &= o - 1; r |= D.out[j]; }
        r2[i] = r;
        adj[i] = (1ULL << i) | D.out[i] | D.inn[i];
    }
    std::vector<int> ord(n);
    for (int i = 0; i < n; ++i) ord[i] = i;
    std::sort(ord.begin(), ord.end(), [&](int a, int b) {
        bool ha = (hit_t >> a) & 1ULL, hb = (hit_t >> b) & 1ULL;
        if (ha != hb) return ha > hb;
        return popc(r2[a]) > popc(r2[b]);
    });
    std::vector<u64> r2o(n), adjo(n);
    for (int i = 0; i < n; ++i) { r2o[i] = r2[ord[i]]; adjo[i] = adj[ord[i]]; }

    int best = n + 1;
    auto dfs = [&](auto&& self, int idx, int sz, u64 cur, u64 cov, u64 avail) -> void {
        if (sz >= best) return;
        if (cov == all) {
            if (cur & hit_t) best = sz;
            return;
        }
        if (idx >= n) return;
        if ((cur & hit_t) == 0 && (avail & hit_t) == 0) return;
        u64 mc = cov;
        for (int j = idx; j < n; ++j) if (avail & (1ULL << ord[j])) mc |= r2o[j];
        if (mc != all) return;
        int u = ord[idx];
        if (avail & (1ULL << u)) {
            self(self, idx + 1, sz + 1, cur | (1ULL << u), cov | r2o[idx], avail & ~adjo[idx]);
        }
        self(self, idx + 1, sz, cur, cov, avail & ~(1ULL << u));
    };
    dfs(dfs, 0, 0, 0, 0, all);
    return best;
}

int main() {
    std::mt19937_64 rng(998244353);

    std::cout << "=== PART A: Reduced Out-Kernel Even-Order SQK (K={0..k-1}, B={k..2k-1}, x_i->b_i, D[B] nonempty) ===\n";
    for (int k : {2, 3, 4, 5, 6, 7}) {
        int n = 2 * k;
        int total = 0, fails = 0;
        int trials = (k <= 4) ? 5000 : (k <= 6 ? 2000 : 500);
        for (int tr = 0; tr < trials; ++tr) {
            Digraph D(n);
            for (int i = 0; i < k; ++i) D.add_arc(i, k + i);
            double pB = 0.05 + 0.25 * ((tr % 4) / 3.0);
            int b_arcs = 0;
            for (int i = 0; i < k; ++i) {
                for (int j = 0; j < k; ++j) {
                    if (i == j) continue;
                    if (std::uniform_real_distribution<double>(0, 1)(rng) < pB) {
                        D.add_arc(k + i, k + j);
                        b_arcs++;
                    }
                }
            }
            if (b_arcs == 0) {
                int i = rng() % k, j = (i + 1 + rng() % (k - 1)) % k;
                D.add_arc(k + i, k + j);
            }
            double pBK = 0.05 + 0.25 * (((tr / 4) % 4) / 3.0);
            for (int i = 0; i < k; ++i) {
                for (int j = 0; j < k; ++j) {
                    if (std::uniform_real_distribution<double>(0, 1)(rng) < pBK) {
                        D.add_arc(k + i, j);
                    }
                }
            }
            for (int i = 0; i < k; ++i) {
                if (D.inn[i] == 0) {
                    int b = rng() % k;
                    D.add_arc(k + b, i);
                }
            }
            total++;
            u64 best_q = 0;
            int g = min_qk_size(D, &best_q);
            if (g >= k) {
                fails++;
                if (fails <= 5) {
                    std::cout << "  FAIL k=" << k << " g=" << g << " masks=[";
                    for (int i = 0; i < n; ++i) { if (i) std::cout << ","; std::cout << D.out[i]; }
                    std::cout << "]\n";
                }
            }
        }
        std::cout << "k=" << k << " (n=" << n << "): tested=" << total << " fails(g>=k)=" << fails << "\n";
    }

    std::cout << "\n=== PART B: SA optimizing M + gamma - m for V1D-SQK (H, t) ===\n";
    for (int m : {10, 12, 14, 16, 18, 20}) {
        int best_val = -1000;
        int best_M = 0, best_g = 0, best_t = 0;
        Digraph best_H(m);

        for (int restart = 0; restart < 25; ++restart) {
            bool ori = (restart % 2 == 0);
            Digraph H(m);
            double p = 0.15 + 0.10 * (restart % 3);
            std::uniform_real_distribution<double> U(0, 1);
            for (int i = 0; i < m; ++i) {
                for (int j = i + 1; j < m; ++j) {
                    if (ori) {
                        if (U(rng) < p) {
                            if (rng() & 1) H.add_arc(i, j); else H.add_arc(j, i);
                        }
                    } else {
                        if (U(rng) < p) H.add_arc(i, j);
                        if (U(rng) < p) H.add_arc(j, i);
                    }
                }
            }
            for (int i = 0; i < m; ++i) {
                if (H.inn[i] == 0) {
                    int j = (i + 1 + rng() % (m - 1)) % m;
                    if (ori && ((H.out[i] >> j) & 1ULL)) H.del_arc(i, j);
                    H.add_arc(j, i);
                }
            }

            auto eval_H = [&](const Digraph& G) -> std::tuple<int, int, int, int> {
                int g = min_qk_size(G);
                int bM = 0, bt = 0;
                for (int t = 0; t < m; ++t) {
                    int M = min_qk_1dom(G, t);
                    if (M > bM) { bM = M; bt = t; }
                }
                int score = (bM + g - m) * 10 + (bM > m / 2 ? 100 : 0);
                return {score, bM, g, bt};
            };

            auto [sc, cM, cg, ct] = eval_H(H);
            for (int it = 0; it < 120; ++it) {
                int val = cM + cg - m;
                if (cM > m / 2 && val > best_val) {
                    best_val = val; best_M = cM; best_g = cg; best_t = ct; best_H = H;
                }
                Digraph H2 = H;
                int u = rng() % m, v = rng() % m;
                if (u == v) continue;
                if ((H2.out[u] >> v) & 1ULL) {
                    H2.del_arc(u, v);
                    if (H2.inn[v] == 0) continue;
                } else {
                    if (ori && ((H2.out[v] >> u) & 1ULL)) H2.del_arc(v, u);
                    if (H2.inn[u] == 0) continue;
                    H2.add_arc(u, v);
                }
                auto [sc2, m2, g2, t2] = eval_H(H2);
                if (sc2 >= sc || (rng() % 15 == 0)) {
                    H = std::move(H2);
                    sc = sc2; cM = m2; cg = g2; ct = t2;
                }
            }
        }
        std::cout << "m=" << m << ": best(M>m/2) M+g-m=" << best_val
                  << " (M=" << best_M << ", g=" << best_g << ", t=" << best_t << ")\n";
    }
    return 0;
}
