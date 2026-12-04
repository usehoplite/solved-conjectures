#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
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
        while (t) { int v = __builtin_ctz(t); t &= t - 1; r |= (out[v] & sub); }
        return r;
    }
    u32 n_pp_closed(u32 S, u32 sub) const {
        return n_plus_closed(n_plus_closed(S, sub), sub);
    }
};

u32 run_cl_perm(const Digraph& D, const int* perm, u32 sub, int var) {
    if (sub == 0) return 0;
    int v = -1;
    for (int i = 0; i < D.n; ++i) if (sub & (1u << perm[i])) { v = perm[i]; break; }
    u32 closed_out_v = ((1u << v) | D.out[v]) & sub;
    u32 Qp = run_cl_perm(D, perm, sub & ~closed_out_v, var);
    bool add_v = (var == 0 || var == 2) ? ((D.in[v] & Qp) == 0)
                                        : ((closed_out_v & ~D.n_pp_closed(Qp, sub)) != 0);
    if (!add_v) return Qp;
    u32 res = Qp | (1u << v);
    if (var == 2) {
        // end-prune style inside unwind
        for (int i = D.n - 1; i >= 0; --i) {
            int u = perm[i];
            if (u == v || !(res & (1u << u))) continue;
            u32 cand = res & ~(1u << u);
            if ((D.n_pp_closed(cand, sub) & sub) == sub) res = cand;
        }
    }
    return res;
}

u32 end_prune(const Digraph& D, u32 F, const int* perm) {
    u32 all = (1u << D.n) - 1, res = F;
    for (int i = D.n - 1; i >= 0; --i) {
        int u = perm[i];
        if (!(res & (1u << u))) continue;
        u32 cand = res & ~(1u << u);
        if ((D.n_pp_closed(cand, all) & all) == all) res = cand;
    }
    return res;
}

// Compute exact stationary distribution of MC-InNbr-First-CL on a tournament T
// (using power iteration on exact transition matrix P[v][w] for n<=11)
double eval_tournament_mc_wlqk(const Digraph& T, int mc_per_u, std::mt19937& rng) {
    int n = T.n;
    u32 all = (1u << n) - 1;
    // First estimate Q[u][w] = Pr[CL(T, perm with u first) == {w}]
    std::vector<std::vector<double>> Q(n, std::vector<double>(n, 0.0));
    std::vector<int> perm(n);
    for (int u = 0; u < n; ++u) {
        int k = 0;
        perm[k++] = u;
        for (int i = 0; i < n; ++i) if (i != u) perm[k++] = i;
        for (int s = 0; s < mc_per_u; ++s) {
            std::shuffle(perm.begin() + 1, perm.end(), rng);
            u32 F = run_cl_perm(T, perm.data(), all, 0);
            int w = __builtin_ctz(F);
            Q[u][w] += 1.0 / mc_per_u;
        }
    }
    // Transition P[v][w] = (1/d^-(v)) sum_{u in N^-(v)} Q[u][w]
    std::vector<std::vector<double>> P(n, std::vector<double>(n, 0.0));
    for (int v = 0; v < n; ++v) {
        int deg = __builtin_popcount(T.in[v]);
        u32 t = T.in[v];
        while (t) {
            int u = __builtin_ctz(t); t &= t - 1;
            for (int w = 0; w < n; ++w) P[v][w] += Q[u][w] / deg;
        }
    }
    // Power iteration for stationary pi (with lazy 0.5*I + 0.5*P to ensure aperiodicity)
    std::vector<double> pi(n, 1.0 / n), nxt(n, 0.0);
    for (int it = 0; it < 300; ++it) {
        std::fill(nxt.begin(), nxt.end(), 0.0);
        for (int v = 0; v < n; ++v) {
            nxt[v] += 0.5 * pi[v];
            for (int w = 0; w < n; ++w) nxt[w] += 0.5 * pi[v] * P[v][w];
        }
        pi.swap(nxt);
    }
    double min_cov = 1.0;
    for (int u = 0; u < n; ++u) {
        double cov = pi[u];
        u32 t = T.in[u];
        while (t) { int w = __builtin_ctz(t); t &= t - 1; cov += pi[w]; }
        min_cov = std::min(min_cov, cov);
    }
    return min_cov;
}

int main() {
    // 1. Exhaustive n=4 source-free scan (oriented: 3^6 = 729; general: 2^12 = 4096)
    std::cout << "=== Exhaustive n=4 source-free scan (exact 4! = 24 perms) ===\n";
    const char* vnames[4] = {"CL-Classical", "CL-2Dom", "CL-MinPrune", "CL-EndPrune"};
    for (int oriented = 1; oriented >= 0; --oriented) {
        double worst_pf[4] = {0,0,0,0}, worst_pn[4] = {1,1,1,1};
        int sf_cnt = 0;
        int total_g = oriented ? 729 : 4096;
        for (int mask = 0; mask < total_g; ++mask) {
            Digraph D(4);
            if (oriented) {
                int t = mask;
                for (int i = 0; i < 4; ++i)
                    for (int j = i + 1; j < 4; ++j) {
                        int c = t % 3; t /= 3;
                        if (c == 1) D.add_arc(i, j);
                        else if (c == 2) D.add_arc(j, i);
                    }
            } else {
                int bit = 0;
                for (int i = 0; i < 4; ++i)
                    for (int j = 0; j < 4; ++j)
                        if (i != j) {
                            if (mask & (1 << bit)) D.add_arc(i, j);
                            bit++;
                        }
            }
            if (!D.is_source_free()) continue;
            sf_cnt++;
            u32 all = 15;
            for (int var = 0; var < 4; ++var) {
                int perm[4] = {0,1,2,3};
                int cntF[4] = {0,0,0,0}, cntN[4] = {0,0,0,0};
                do {
                    u32 F = (var < 3) ? run_cl_perm(D, perm, all, var)
                                      : end_prune(D, run_cl_perm(D, perm, all, 0), perm);
                    u32 NF = D.n_plus_closed(F, all);
                    for (int i = 0; i < 4; ++i) {
                        if (F & (1u << i)) cntF[i]++;
                        if (NF & (1u << i)) cntN[i]++;
                    }
                } while (std::next_permutation(perm, perm + 4));
                for (int i = 0; i < 4; ++i) {
                    worst_pf[var] = std::max(worst_pf[var], cntF[i] / 24.0);
                    worst_pn[var] = std::min(worst_pn[var], cntN[i] / 24.0);
                }
            }
        }
        std::cout << (oriented ? "Oriented" : "Digons") << " n=4 (" << sf_cnt << " sf digraphs):\n";
        for (int var = 0; var < 4; ++var) {
            std::cout << "  " << std::setw(13) << vnames[var]
                      << ": max P(v in F)=" << std::fixed << std::setprecision(5) << worst_pf[var]
                      << " | min P(u in N+[F])=" << worst_pn[var] << "\n";
        }
    }

    // 2. Test MC-InNbr-First-CL WLQK on source-free tournaments (n=5..11, random + SA)
    std::cout << "\n=== Tournament WLQK test for MC-InNbr-First-CL (n=5..11) ===\n";
    std::mt19937 rng(2026);
    double min_wlqk = 1.0;
    Digraph worst_T;
    for (int n : {5, 7, 9, 11}) {
        for (int r = 0; r < 10; ++r) {
            Digraph T(n);
            while (true) {
                T = Digraph(n);
                for (int i = 0; i < n; ++i)
                    for (int j = i + 1; j < n; ++j)
                        if (rng() & 1) T.add_arc(i, j); else T.add_arc(j, i);
                if (T.is_source_free()) break;
            }
            double cur = eval_tournament_mc_wlqk(T, 200, rng);
            for (int step = 0; step < 150; ++step) {
                Digraph cand = T;
                int a = rng() % n, b = rng() % n;
                if (a == b) continue;
                if (cand.out[a] & (1u << b)) {
                    cand.out[a] &= ~(1u << b); cand.in[b] &= ~(1u << a);
                    cand.add_arc(b, a);
                } else {
                    cand.out[b] &= ~(1u << a); cand.in[a] &= ~(1u << b);
                    cand.add_arc(a, b);
                }
                if (!cand.is_source_free()) continue;
                double val = eval_tournament_mc_wlqk(cand, 200, rng);
                if (val <= cur || std::uniform_real_distribution<double>(0,1)(rng) < std::exp((cur - val) / 0.02)) {
                    T = cand; cur = val;
                }
                if (cur < min_wlqk) { min_wlqk = cur; worst_T = T; }
            }
        }
    }
    double ver = eval_tournament_mc_wlqk(worst_T, 3000, rng);
    std::cout << "  Worst tournament WLQK min P(u in N+[k]) verified(3000/u) = "
              << std::fixed << std::setprecision(5) << ver << " (n=" << worst_T.n << ")\n";
    if (ver < 0.495) {
        std::cout << "  WITNESS T (n=" << worst_T.n << ") arcs=[";
        bool f = true;
        for (int i = 0; i < worst_T.n; ++i)
            for (int j = 0; j < worst_T.n; ++j)
                if (worst_T.out[i] & (1u << j)) {
                    if (!f) std::cout << ",";
                    std::cout << "(" << i << "," << j << ")";
                    f = false;
                }
        std::cout << "]\n";
    }
    return 0;
}
