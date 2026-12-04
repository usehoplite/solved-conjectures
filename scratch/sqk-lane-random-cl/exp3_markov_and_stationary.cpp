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
using u64 = uint64_t;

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
    // k odd: 0 -> 1, 1 -> R_k (2..k+1), R_k -> 0, R_k regular circulant tournament
    Digraph D(k + 2);
    D.add_arc(0, 1);
    for (int i = 0; i < k; ++i) {
        D.add_arc(1, 2 + i);
        D.add_arc(2 + i, 0);
        for (int d = 1; d <= k / 2; ++d) {
            D.add_arc(2 + i, 2 + (i + d) % k);
        }
    }
    return D;
}

u32 end_prune(const Digraph& D, u32 F, const int* perm) {
    u32 all = (1u << D.n) - 1;
    u32 res = F;
    // prune in reverse perm order (so earlier pivots are preferred to stay)
    for (int i = D.n - 1; i >= 0; --i) {
        int u = perm[i];
        if (!(res & (1u << u))) continue;
        u32 cand = res & ~(1u << u);
        if ((D.n_pp_closed(cand, all) & all) == all) res = cand;
    }
    return res;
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

// Compute damped in-neighbor random walk stationary distribution (power iteration)
std::vector<double> in_walk_stationary(const Digraph& D, double alpha = 0.99) {
    int n = D.n;
    std::vector<double> pi(n, 1.0 / n), nxt(n, 0.0);
    for (int it = 0; it < 200; ++it) {
        std::fill(nxt.begin(), nxt.end(), (1.0 - alpha) / n);
        for (int v = 0; v < n; ++v) {
            int deg = __builtin_popcount(D.in[v]);
            double share = alpha * pi[v] / deg;
            u32 t = D.in[v];
            while (t) {
                int u = __builtin_ctz(t);
                t &= t - 1;
                nxt[u] += share;
            }
        }
        pi.swap(nxt);
    }
    return pi;
}

// Sample permutation via exponential clocks with rates lambda[v]
void sample_exp_perm(const std::vector<double>& lam, std::vector<int>& perm, std::mt19937& rng) {
    int n = (int)lam.size();
    std::uniform_real_distribution<double> U(1e-12, 1.0);
    std::vector<std::pair<double, int>> key(n);
    for (int i = 0; i < n; ++i) {
        double t = -std::log(U(rng)) / std::max(1e-9, lam[i]);
        key[i] = {t, i};
    }
    std::sort(key.begin(), key.end());
    perm.resize(n);
    for (int i = 0; i < n; ++i) perm[i] = key[i].second;
}

// Evaluate StatIn-CL (with EndPrune)
double eval_statin_cl(const Digraph& D, bool do_prune, int samples, std::mt19937& rng) {
    auto pi = in_walk_stationary(D, 0.99);
    std::vector<int> perm(D.n), cnt(D.n, 0);
    u32 all = (1u << D.n) - 1;
    for (int s = 0; s < samples; ++s) {
        sample_exp_perm(pi, perm, rng);
        u32 F = run_cl_perm(D, perm.data(), all);
        if (do_prune) F = end_prune(D, F, perm.data());
        for (int i = 0; i < D.n; ++i) if (F & (1u << i)) cnt[i]++;
    }
    double mx = 0.0;
    for (int i = 0; i < D.n; ++i) mx = std::max(mx, (double)cnt[i] / samples);
    return mx;
}

// Evaluate MC-InNbr-First-CL:
// Start at F_0 = CL(D, unif). At each step:
// pick v uniformly from F, pick u uniformly from N^-(v),
// put u FIRST in random perm (rest uniform), F <- CL(D, perm) (+ optional end_prune).
double eval_mc_innbr_cl(const Digraph& D, bool do_prune, bool use_statin_rest, int burnin, int steps, std::mt19937& rng) {
    int n = D.n;
    u32 all = (1u << n) - 1;
    std::vector<int> perm(n);
    std::iota(perm.begin(), perm.end(), 0);
    std::shuffle(perm.begin(), perm.end(), rng);
    u32 F = run_cl_perm(D, perm.data(), all);
    if (do_prune) F = end_prune(D, F, perm.data());

    std::vector<double> pi;
    if (use_statin_rest) pi = in_walk_stationary(D, 0.99);

    std::vector<int> cnt(n, 0);
    int verts[32], in_nbrs[32];
    for (int st = 0; st < burnin + steps; ++st) {
        int nf = 0;
        u32 t = F;
        while (t) { verts[nf++] = __builtin_ctz(t); t &= t - 1; }
        int v = verts[rng() % nf];
        int ni = 0;
        t = D.in[v];
        while (t) { in_nbrs[ni++] = __builtin_ctz(t); t &= t - 1; }
        int u = in_nbrs[rng() % ni];

        if (use_statin_rest) {
            sample_exp_perm(pi, perm, rng);
            // move u to front
            int pos = 0;
            while (perm[pos] != u) pos++;
            for (int j = pos; j > 0; --j) perm[j] = perm[j - 1];
            perm[0] = u;
        } else {
            int k = 0;
            perm[k++] = u;
            for (int i = 0; i < n; ++i) if (i != u) perm[k++] = i;
            std::shuffle(perm.begin() + 1, perm.end(), rng);
        }
        F = run_cl_perm(D, perm.data(), all);
        if (do_prune) F = end_prune(D, F, perm.data());

        if (st >= burnin) {
            for (int i = 0; i < n; ++i) if (F & (1u << i)) cnt[i]++;
        }
    }
    double mx = 0.0;
    for (int i = 0; i < n; ++i) mx = std::max(mx, (double)cnt[i] / steps);
    return mx;
}

// Variant MC-InNbr-2: Pick v in F uniformly, pick u in N^-(v) uniformly,
// keep F's vertices as LATE as possible? Let's test "F-Last" too:
// perm = [u, (V \ (F u {u})) shuffled, (F \ {u}) shuffled]
double eval_mc_innbr_flast(const Digraph& D, bool do_prune, int burnin, int steps, std::mt19937& rng) {
    int n = D.n;
    u32 all = (1u << n) - 1;
    std::vector<int> perm(n);
    std::iota(perm.begin(), perm.end(), 0);
    std::shuffle(perm.begin(), perm.end(), rng);
    u32 F = run_cl_perm(D, perm.data(), all);
    if (do_prune) F = end_prune(D, F, perm.data());

    std::vector<int> cnt(n, 0);
    int verts[32], in_nbrs[32];
    for (int st = 0; st < burnin + steps; ++st) {
        int nf = 0;
        u32 t = F;
        while (t) { verts[nf++] = __builtin_ctz(t); t &= t - 1; }
        int v = verts[rng() % nf];
        int ni = 0;
        t = D.in[v];
        while (t) { in_nbrs[ni++] = __builtin_ctz(t); t &= t - 1; }
        int u = in_nbrs[rng() % ni];

        std::vector<int> mid, tail;
        for (int i = 0; i < n; ++i) {
            if (i == u) continue;
            if (F & (1u << i)) tail.push_back(i);
            else mid.push_back(i);
        }
        std::shuffle(mid.begin(), mid.end(), rng);
        std::shuffle(tail.begin(), tail.end(), rng);
        int k = 0;
        perm[k++] = u;
        for (int x : mid) perm[k++] = x;
        for (int x : tail) perm[k++] = x;

        F = run_cl_perm(D, perm.data(), all);
        if (do_prune) F = end_prune(D, F, perm.data());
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
    std::mt19937 rng(777);

    std::cout << "=== Benchmark Tests (T_7, Paley_7^+, (K_{2,2,2,2,1}^*)^+) ===\n";
    std::vector<std::pair<std::string, Digraph>> benches = {
        {"T_7 (n=9)", make_Tk(7)},
        {"T_3^+ (n=10)", make_H_plus(make_Tk(3))},
        {"Paley_7^+ (n=14)", make_H_plus(make_Paley7())},
        {"(K22221*)^+ (n=18)", make_H_plus(make_K22221_star())}
    };
    for (auto& [name, D] : benches) {
        std::cout << name << ":\n";
        std::cout << "  StatIn-CL (EndPrune):       max P(v in F) = " << std::fixed << std::setprecision(5)
                  << eval_statin_cl(D, true, 5000, rng) << "\n";
        std::cout << "  MC-InNbr-First (EndPrune):  max P(v in F) = "
                  << eval_mc_innbr_cl(D, true, false, 500, 10000, rng) << "\n";
        std::cout << "  MC-InNbr-StatIn (EndPrune): max P(v in F) = "
                  << eval_mc_innbr_cl(D, true, true, 500, 10000, rng) << "\n";
        std::cout << "  MC-InNbr-FLast (EndPrune):  max P(v in F) = "
                  << eval_mc_innbr_flast(D, true, 500, 10000, rng) << "\n";
    }

    // SA Attack on all 4 methods!
    std::cout << "\n=== SA Attack (oriented sf n=6..12) ===\n";
    for (int m = 0; m < 4; ++m) {
        const char* mnames[4] = {
            "StatIn-CL (EndPrune)",
            "MC-InNbr-First (EndPrune)",
            "MC-InNbr-StatIn (EndPrune)",
            "MC-InNbr-FLast (EndPrune)"
        };
        auto eval_m = [&](const Digraph& D, int s) {
            if (m == 0) return eval_statin_cl(D, true, s, rng);
            if (m == 1) return eval_mc_innbr_cl(D, true, false, 100, s, rng);
            if (m == 2) return eval_mc_innbr_cl(D, true, true, 100, s, rng);
            return eval_mc_innbr_flast(D, true, 100, s, rng);
        };
        double gbest = 0.0;
        Digraph gD;
        for (int n : {6, 8, 10, 12}) {
            for (int r = 0; r < 5; ++r) {
                Digraph D = random_sf_digraph(n, 0.45, true, rng);
                double cur = eval_m(D, 400);
                for (int step = 0; step < 250; ++step) {
                    Digraph cand = D;
                    int a = rng() % n, b = rng() % n;
                    if (a == b) continue;
                    int act = rng() % 3;
                    cand.out[a] &= ~(1u << b); cand.in[b] &= ~(1u << a);
                    cand.out[b] &= ~(1u << a); cand.in[a] &= ~(1u << b);
                    if (act == 1) cand.add_arc(a, b);
                    else if (act == 2) cand.add_arc(b, a);
                    if (!cand.is_source_free()) continue;
                    double val = eval_m(cand, 400);
                    double temp = 0.04 * (1.0 - (double)step / 250.0) + 0.002;
                    if (val >= cur || std::uniform_real_distribution<double>(0,1)(rng) < std::exp((val - cur) / temp)) {
                        D = cand; cur = val;
                    }
                    if (cur > gbest) { gbest = cur; gD = D; }
                }
            }
        }
        double ver = eval_m(gD, 20000);
        std::cout << "  " << std::setw(28) << mnames[m] << " => verified(20k) = "
                  << std::fixed << std::setprecision(5) << ver << " (n=" << gD.n << ")\n";
        if (ver > 0.51) {
            std::cout << "    WITNESS: "; print_arcs(gD); std::cout << "\n";
        }
    }
    return 0;
}
