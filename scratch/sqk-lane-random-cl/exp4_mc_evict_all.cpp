#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

using u32 = uint32_t;

struct Digraph {
    int n;
    std::vector<u32> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    u32 n_plus_closed(u32 S, u32 sub) const {
        u32 r = S & sub, t = S & sub;
        while (t) {
            int v = __builtin_ctz(t);
            t &= t - 1;
            r |= (out[v] & sub);
        }
        return r;
    }
    u32 n_pp_closed(u32 S, u32 sub) const {
        return n_plus_closed(n_plus_closed(S, sub), sub);
    }
    u32 n_minus(u32 S) const {
        u32 r = 0, t = S;
        while (t) {
            int v = __builtin_ctz(t);
            t &= t - 1;
            r |= in[v];
        }
        return r;
    }
};

Digraph make_H_plus(const Digraph& H) {
    int m = H.n;
    Digraph D(2 * m);
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < m; ++j)
            if (H.out[i] & (1u << j)) D.add_arc(i, j);
        D.add_arc(i, m + i);
    }
    return D;
}

Digraph make_Paley7() {
    Digraph H(7);
    int qr[3] = {1, 2, 4};
    for (int i = 0; i < 7; ++i)
        for (int r : qr) H.add_arc(i, (i + r) % 7);
    return H;
}

Digraph make_K22221_star() {
    Digraph H(9);
    int part[9] = {0,0,1,1,2,2,3,3,4};
    for (int i = 0; i < 9; ++i)
        for (int j = 0; j < 9; ++j)
            if (part[i] != part[j]) H.add_arc(i, j);
    return H;
}

Digraph make_Tk(int k) {
    Digraph D(k + 2);
    D.add_arc(0, 1);
    for (int i = 0; i < k; ++i) {
        D.add_arc(1, 2 + i);
        D.add_arc(2 + i, 0);
        for (int d = 1; d <= k / 2; ++d) D.add_arc(2 + i, 2 + (i + d) % k);
    }
    return D;
}

u32 run_cl_perm(const Digraph& D, const int* perm, u32 sub) {
    if (sub == 0) return 0;
    int v = -1;
    for (int i = 0; i < D.n; ++i) {
        if (sub & (1u << perm[i])) { v = perm[i]; break; }
    }
    u32 next_sub = sub & ~(((1u << v) | D.out[v]) & sub);
    u32 Qp = run_cl_perm(D, perm, next_sub);
    if (D.in[v] & Qp) return Qp;
    return Qp | (1u << v);
}

// Prune redundant vertices from F_new, trying old_F vertices first!
u32 end_prune_prefer(const Digraph& D, u32 F_new, u32 avoid_mask, const int* perm) {
    u32 all = (1u << D.n) - 1;
    u32 res = F_new;
    for (int pass = 0; pass < 2; ++pass) {
        for (int i = D.n - 1; i >= 0; --i) {
            int u = perm[i];
            if (!(res & (1u << u))) continue;
            bool in_avoid = (avoid_mask & (1u << u)) != 0;
            if (pass == 0 && !in_avoid) continue;
            if (pass == 1 && in_avoid) continue;
            u32 cand = res & ~(1u << u);
            if ((D.n_pp_closed(cand, all) & all) == all) res = cand;
        }
    }
    return res;
}

// Modes:
// 0 (M1): N^-(F) first (shuffled), rest (shuffled), F last (shuffled) + EndPrune(avoid=F)
// 1 (M2): N^-(F) first (sorted by decreasing |N^+(u) cap F|, ties shuffled), rest, F last + EndPrune(avoid=F)
// 2 (M3): V\F first (shuffled), F last (shuffled) + EndPrune(avoid=F)
// 3 (M4): N^-(F) first (weight = |N^+(u) cap F|), rest, F last + EndPrune(avoid=F) -- wait: sample perm with N^-(F) first
double eval_mc_evict(const Digraph& D, int mode, int burnin, int steps, std::mt19937& rng) {
    int n = D.n;
    u32 all = (1u << n) - 1;
    std::vector<int> perm(n);
    std::iota(perm.begin(), perm.end(), 0);
    std::shuffle(perm.begin(), perm.end(), rng);
    u32 F = run_cl_perm(D, perm.data(), all);
    F = end_prune_prefer(D, F, 0, perm.data());

    std::vector<int> cnt(n, 0);
    std::vector<int> g1, g2, g3;
    g1.reserve(n); g2.reserve(n); g3.reserve(n);

    for (int st = 0; st < burnin + steps; ++st) {
        u32 nmF = D.n_minus(F) & ~F;
        g1.clear(); g2.clear(); g3.clear();
        for (int i = 0; i < n; ++i) {
            if (F & (1u << i)) g3.push_back(i);
            else if (mode != 2 && (nmF & (1u << i))) g1.push_back(i);
            else g2.push_back(i);
        }
        std::shuffle(g1.begin(), g1.end(), rng);
        if (mode == 1) {
            std::stable_sort(g1.begin(), g1.end(), [&](int a, int b) {
                return __builtin_popcount(D.out[a] & F) > __builtin_popcount(D.out[b] & F);
            });
        }
        std::shuffle(g2.begin(), g2.end(), rng);
        std::shuffle(g3.begin(), g3.end(), rng);
        int k = 0;
        for (int x : g1) perm[k++] = x;
        for (int x : g2) perm[k++] = x;
        for (int x : g3) perm[k++] = x;

        u32 F_new = run_cl_perm(D, perm.data(), all);
        F = end_prune_prefer(D, F_new, F, perm.data());
        if (st >= burnin) {
            for (int i = 0; i < n; ++i) if (F & (1u << i)) cnt[i]++;
        }
    }
    double mx = 0.0;
    for (int i = 0; i < n; ++i) mx = std::max(mx, (double)cnt[i] / steps);
    return mx;
}

Digraph random_sf_digraph(int n, double p, bool oriented, std::mt19937& rng) {
    std::uniform_real_distribution<double> U(0.0, 1.0);
    while (true) {
        Digraph D(n);
        if (oriented) {
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (U(rng) < p) {
                        if (U(rng) < 0.5) D.add_arc(i, j);
                        else D.add_arc(j, i);
                    }
        } else {
            for (int i = 0; i < n; ++i)
                for (int j = 0; j < n; ++j)
                    if (i != j && U(rng) < p) D.add_arc(i, j);
        }
        if (D.is_source_free()) return D;
    }
}

void print_arcs(const Digraph& D) {
    std::cout << "n=" << D.n << " arcs=[";
    bool first = true;
    for (int i = 0; i < D.n; ++i)
        for (int j = 0; j < D.n; ++j)
            if (D.out[i] & (1u << j)) {
                if (!first) std::cout << ",";
                std::cout << "(" << i << "," << j << ")";
                first = false;
            }
    std::cout << "]";
}

int main() {
    std::mt19937 rng(999);

    Digraph W5(5);
    W5.add_arc(0,2); W5.add_arc(2,1); W5.add_arc(1,4); W5.add_arc(4,0);
    W5.add_arc(2,4); W5.add_arc(1,3);

    std::vector<std::pair<std::string, Digraph>> benches = {
        {"W5 (n=5)", W5},
        {"T_7 (n=9)", make_Tk(7)},
        {"T_5^+ (n=14)", make_H_plus(make_Tk(5))},
        {"Paley_7^+ (n=14)", make_H_plus(make_Paley7())},
        {"(K22221*)^+ (n=18)", make_H_plus(make_K22221_star())}
    };
    const char* mnames[3] = {
        "M1: N^-(F) first + EndPrune",
        "M2: MaxHit N^-(F) first + EndPrune",
        "M3: V\\F first, F last + EndPrune"
    };
    std::cout << "=== Benchmark Tests ===\n";
    for (auto& [name, D] : benches) {
        std::cout << name << ":\n";
        for (int m = 0; m < 3; ++m) {
            std::cout << "  " << std::setw(35) << mnames[m] << ": max P(v in F) = "
                      << std::fixed << std::setprecision(5) << eval_mc_evict(D, m, 500, 10000, rng) << "\n";
        }
    }

    std::cout << "\n=== SA Attack (oriented & digons, n=5..12) ===\n";
    for (int oriented = 1; oriented >= 0; --oriented) {
        std::cout << (oriented ? "--- ORIENTED ---\n" : "--- WITH DIGONS ---\n");
        for (int m = 0; m < 3; ++m) {
            double gbest = 0.0;
            Digraph gD;
            for (int n : {5, 7, 9, 12}) {
                for (int r = 0; r < 6; ++r) {
                    Digraph D = random_sf_digraph(n, 0.45, oriented, rng);
                    double cur = eval_mc_evict(D, m, 80, 400, rng);
                    for (int step = 0; step < 300; ++step) {
                        Digraph cand = D;
                        int a = rng() % n, b = rng() % n;
                        if (a == b) continue;
                        if (oriented) {
                            int act = rng() % 3;
                            cand.out[a] &= ~(1u << b); cand.in[b] &= ~(1u << a);
                            cand.out[b] &= ~(1u << a); cand.in[a] &= ~(1u << b);
                            if (act == 1) cand.add_arc(a, b);
                            else if (act == 2) cand.add_arc(b, a);
                        } else {
                            if (cand.out[a] & (1u << b)) {
                                cand.out[a] &= ~(1u << b); cand.in[b] &= ~(1u << a);
                            } else {
                                cand.add_arc(a, b);
                            }
                        }
                        if (!cand.is_source_free()) continue;
                        double val = eval_mc_evict(cand, m, 80, 400, rng);
                        double temp = 0.04 * (1.0 - (double)step / 300.0) + 0.002;
                        if (val >= cur || std::uniform_real_distribution<double>(0,1)(rng) < std::exp((val - cur) / temp)) {
                            D = cand; cur = val;
                        }
                        if (cur > gbest) { gbest = cur; gD = D; }
                    }
                }
            }
            double ver = eval_mc_evict(gD, m, 500, 20000, rng);
            std::cout << "  " << std::setw(35) << mnames[m] << " => verified(20k) = "
                      << std::fixed << std::setprecision(5) << ver << " (n=" << gD.n << ")\n";
            if (ver > 0.51) {
                std::cout << "    WITNESS: "; print_arcs(gD); std::cout << "\n";
            }
        }
    }
    return 0;
}
