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
    bool is_indep(u32 S) const {
        u32 t = S;
        while (t) {
            int v = __builtin_ctz(t);
            t &= t - 1;
            if (out[v] & S) return false;
        }
        return true;
    }
    bool is_qk(u32 S, u32 sub) const {
        if (S & ~sub) return false;
        if (!is_indep(S)) return false;
        return (n_pp_closed(S, sub) & sub) == sub;
    }
};

// Build H^+ (2*m vertices: 0..m-1 is H, m..2m-1 is Q with i -> m+i)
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

// K_{2,2,2,2,1}^* : 9 vertices, parts {0,1},{2,3},{4,5},{6,7},{8}, complete bidirectional between parts
Digraph make_K22221_star() {
    Digraph H(9);
    int part[9] = {0,0,1,1,2,2,3,3,4};
    for (int i = 0; i < 9; ++i)
        for (int j = 0; j < 9; ++j)
            if (part[i] != part[j]) H.add_arc(i, j);
    return H;
}

// Variant 2A: Q-Last CL (V\Q first uniform, Q last uniform)
// Variant 2B: Q-Last + Unwind-Prune on Q (prune redundant q in Q' cap Q when v in V\Q is added)
u32 run_cl_qlast(const Digraph& D, u32 Qmask, const int* perm, u32 sub, bool prune_Q, bool prune_all) {
    if (sub == 0) return 0;
    int v = -1;
    for (int i = 0; i < D.n; ++i) {
        if (sub & (1u << perm[i])) { v = perm[i]; break; }
    }
    u32 next_sub = sub & ~(((1u << v) | D.out[v]) & sub);
    u32 Qp = run_cl_qlast(D, Qmask, perm, next_sub, prune_Q, prune_all);
    if (D.in[v] & Qp) return Qp; // v in N^+(Qp)
    u32 res = Qp | (1u << v);
    if (prune_Q || prune_all) {
        // Prune redundant vertices (prioritizing Q first!)
        for (int pass = 0; pass < 2; ++pass) {
            if (pass == 1 && !prune_all) break;
            for (int i = D.n - 1; i >= 0; --i) {
                int u = perm[i];
                if (u == v || !(res & (1u << u))) continue;
                bool inQ = (Qmask & (1u << u)) != 0;
                if (pass == 0 && !inQ) continue;
                if (pass == 1 && inQ) continue;
                u32 cand = res & ~(1u << u);
                if ((D.n_pp_closed(cand, sub) & sub) == sub) {
                    res = cand;
                }
            }
        }
    }
    return res;
}

// Weighted / Dynamic CL:
// mode 0: static Exp(in_deg) + MinPrune
// mode 1: static Exp(out_deg) + MinPrune
// mode 2: dynamic in_deg(sub) (sources first!) + MinPrune
// mode 3: dynamic out_deg(sub)+1 (sources first!) + MinPrune
// mode 4: uniform (sources first!) + MinPrune
// mode 5: dynamic in_deg(sub)+1 (NO sources first) + MinPrune
// mode 6: dynamic out_deg(sub)+1 (NO sources first) + MinPrune
u32 run_weighted_cl(const Digraph& D, u32 sub, int mode, bool do_prune, std::mt19937& rng) {
    if (sub == 0) return 0;
    int verts[32], nv = 0;
    int srcs[32], ns = 0;
    double w[32], wsum = 0.0;
    u32 t = sub;
    while (t) {
        int u = __builtin_ctz(t);
        t &= t - 1;
        int ind = __builtin_popcount(D.in[u] & sub);
        int outd = __builtin_popcount(D.out[u] & sub);
        if (ind == 0) srcs[ns++] = u;
        verts[nv] = u;
        double wu = 1.0;
        if (mode == 0) wu = (double)__builtin_popcount(D.in[u]);
        else if (mode == 1) wu = (double)std::max(1, __builtin_popcount(D.out[u]));
        else if (mode == 2) wu = (double)std::max(1, ind);
        else if (mode == 3) wu = (double)(outd + 1);
        else if (mode == 4) wu = 1.0;
        else if (mode == 5) wu = (double)(ind + 1);
        else if (mode == 6) wu = (double)(outd + 1);
        w[nv] = wu;
        wsum += wu;
        nv++;
    }
    int v = -1;
    bool sources_first = (mode == 2 || mode == 3 || mode == 4);
    if (sources_first && ns > 0) {
        v = srcs[rng() % ns];
    } else {
        double r = std::uniform_real_distribution<double>(0.0, wsum)(rng);
        double acc = 0.0;
        v = verts[nv - 1];
        for (int i = 0; i < nv; ++i) {
            acc += w[i];
            if (r <= acc) { v = verts[i]; break; }
        }
    }
    u32 next_sub = sub & ~(((1u << v) | D.out[v]) & sub);
    u32 Qp = run_weighted_cl(D, next_sub, mode, do_prune, rng);
    if (D.in[v] & Qp) return Qp;
    u32 res = Qp | (1u << v);
    if (do_prune) {
        // Prune redundant vertices in Qp in random/fixed order
        u32 cand_bits = Qp;
        while (cand_bits) {
            int u = __builtin_ctz(cand_bits);
            cand_bits &= cand_bits - 1;
            u32 cand = res & ~(1u << u);
            if ((D.n_pp_closed(cand, sub) & sub) == sub) res = cand;
        }
    }
    return res;
}

double eval_qlast_mc(const Digraph& D, u32 Qmask, bool prune_Q, bool prune_all, int samples, std::mt19937& rng) {
    std::vector<int> nonQ, Qv;
    for (int i = 0; i < D.n; ++i) {
        if (Qmask & (1u << i)) Qv.push_back(i);
        else nonQ.push_back(i);
    }
    std::vector<int> perm(D.n);
    std::vector<int> cnt(D.n, 0);
    u32 all = (1u << D.n) - 1;
    for (int s = 0; s < samples; ++s) {
        std::shuffle(nonQ.begin(), nonQ.end(), rng);
        std::shuffle(Qv.begin(), Qv.end(), rng);
        int k = 0;
        for (int x : nonQ) perm[k++] = x;
        for (int x : Qv) perm[k++] = x;
        u32 F = run_cl_qlast(D, Qmask, perm.data(), all, prune_Q, prune_all);
        for (int q : Qv) if (F & (1u << q)) cnt[q]++;
    }
    double mx = 0.0;
    for (int q : Qv) mx = std::max(mx, (double)cnt[q] / samples);
    return mx;
}

double eval_weighted_mc(const Digraph& D, int mode, bool do_prune, int samples, std::mt19937& rng) {
    std::vector<int> cnt(D.n, 0);
    u32 all = (1u << D.n) - 1;
    for (int s = 0; s < samples; ++s) {
        u32 F = run_weighted_cl(D, all, mode, do_prune, rng);
        for (int i = 0; i < D.n; ++i) if (F & (1u << i)) cnt[i]++;
    }
    double mx = 0.0;
    for (int i = 0; i < D.n; ++i) mx = std::max(mx, (double)cnt[i] / samples);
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
    std::mt19937 rng(123);

    // 1. Test Paley_7^+ and (K_{2,2,2,2,1}^*)^+
    std::cout << "=== Benchmark H^+ tests (MC=10000) ===\n";
    {
        Digraph P7p = make_H_plus(make_Paley7());
        u32 Qp7 = ((1u << 7) - 1) << 7;
        std::cout << "Paley_7^+ (n=14):\n";
        std::cout << "  2A Q-Last:            max P(q in F) = " << std::fixed << std::setprecision(5)
                  << eval_qlast_mc(P7p, Qp7, false, false, 10000, rng) << "\n";
        std::cout << "  2B Q-Last + PruneQ:   max P(q in F) = "
                  << eval_qlast_mc(P7p, Qp7, true, false, 10000, rng) << "\n";
        std::cout << "  2B Q-Last + PruneAll: max P(q in F) = "
                  << eval_qlast_mc(P7p, Qp7, true, true, 10000, rng) << "\n";
    }
    {
        Digraph K9p = make_H_plus(make_K22221_star());
        u32 Qk9 = ((1u << 9) - 1) << 9;
        std::cout << "(K_{2,2,2,2,1}^*)^+ (n=18):\n";
        std::cout << "  2A Q-Last:            max P(q in F) = "
                  << eval_qlast_mc(K9p, Qk9, false, false, 10000, rng) << "\n";
        std::cout << "  2B Q-Last + PruneQ:   max P(q in F) = "
                  << eval_qlast_mc(K9p, Qk9, true, false, 10000, rng) << "\n";
        std::cout << "  2B Q-Last + PruneAll: max P(q in F) = "
                  << eval_qlast_mc(K9p, Qk9, true, true, 10000, rng) << "\n";
    }

    // 2. Test all 7 weighted/dynamic CL modes on SA (oriented sf, n=6..12)
    std::cout << "\n=== SA Attack on Weighted / Dynamic CL (max P(v in F), oriented sf n=6..12) ===\n";
    const char* mnames[7] = {
        "W0: Static InDeg + MinPrune",
        "W1: Static OutDeg + MinPrune",
        "W2: Dyn InDeg (SrcFirst) + MinPrune",
        "W3: Dyn OutDeg+1 (SrcFirst) + MinPrune",
        "W4: Uniform (SrcFirst) + MinPrune",
        "W5: Dyn InDeg+1 (NoSrcFirst) + MinPrune",
        "W6: Dyn OutDeg+1 (NoSrcFirst) + MinPrune"
    };
    for (int mode = 0; mode < 7; ++mode) {
        double gbest = 0.0;
        Digraph gD;
        for (int n : {6, 8, 10, 12}) {
            for (int r = 0; r < 5; ++r) {
                Digraph D = random_sf_digraph(n, 0.45, true, rng);
                double cur = eval_weighted_mc(D, mode, true, 300, rng);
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
                    double val = eval_weighted_mc(cand, mode, true, 300, rng);
                    double temp = 0.04 * (1.0 - (double)step / 250.0) + 0.002;
                    if (val >= cur || std::uniform_real_distribution<double>(0,1)(rng) < std::exp((val - cur) / temp)) {
                        D = cand; cur = val;
                    }
                    if (cur > gbest) { gbest = cur; gD = D; }
                }
            }
        }
        double ver = eval_weighted_mc(gD, mode, true, 10000, rng);
        std::cout << "  " << std::setw(40) << mnames[mode] << " => verified(10k) = "
                  << std::fixed << std::setprecision(5) << ver << " (n=" << gD.n << ")\n";
        if (ver > 0.51) {
            std::cout << "    WITNESS: "; print_arcs(gD); std::cout << "\n";
        }
    }

    // 3. Test convex combination of Static InDeg + Static OutDeg (50/50) on SA!
    std::cout << "\n=== SA Attack on 50/50 Mixture (Dyn InDeg + Dyn OutDeg, SrcFirst, MinPrune) ===\n";
    {
        double gbest = 0.0;
        Digraph gD;
        auto eval_mix = [&](const Digraph& D, int samples) {
            std::vector<int> cnt(D.n, 0);
            u32 all = (1u << D.n) - 1;
            for (int s = 0; s < samples; ++s) {
                u32 F = run_weighted_cl(D, all, (s & 1) ? 2 : 3, true, rng);
                for (int i = 0; i < D.n; ++i) if (F & (1u << i)) cnt[i]++;
            }
            double mx = 0.0;
            for (int i = 0; i < D.n; ++i) mx = std::max(mx, (double)cnt[i] / samples);
            return mx;
        };
        for (int n : {6, 8, 10, 12}) {
            for (int r = 0; r < 5; ++r) {
                Digraph D = random_sf_digraph(n, 0.45, true, rng);
                double cur = eval_mix(D, 300);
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
                    double val = eval_mix(cand, 300);
                    double temp = 0.04 * (1.0 - (double)step / 250.0) + 0.002;
                    if (val >= cur || std::uniform_real_distribution<double>(0,1)(rng) < std::exp((val - cur) / temp)) {
                        D = cand; cur = val;
                    }
                    if (cur > gbest) { gbest = cur; gD = D; }
                }
            }
        }
        double ver = eval_mix(gD, 10000);
        std::cout << "  50/50 Mix (DynIn + DynOut) => verified(10k) = " << std::fixed << std::setprecision(5) << ver
                  << " (n=" << gD.n << ")\n";
        if (ver > 0.51) {
            std::cout << "    WITNESS: "; print_arcs(gD); std::cout << "\n";
        }
    }

    return 0;
}
