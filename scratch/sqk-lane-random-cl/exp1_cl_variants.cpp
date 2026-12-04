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
    u32 n_plus_closed(u32 S) const {
        u32 r = S;
        u32 t = S;
        while (t) {
            int v = __builtin_ctz(t);
            t &= t - 1;
            r |= out[v];
        }
        return r;
    }
};

// Variant 0: CL-Classical (add v iff v not in N^+(Q'))
// Variant 1: CL-2Dom (add v iff N^+[v] cap sub not subset N^{++}_{sub}[Q'])
// Variant 2: CL-MinPrune (CL-Classical + unwind prune redundant vertices in Q' in pi order)
// Variant 3: CL-2Dom-MinPrune (CL-2Dom + unwind prune redundant vertices in Q' in pi order)
u32 run_cl_rec(const Digraph& D, const int* perm, u32 sub, int variant) {
    if (sub == 0) return 0;
    int v = -1;
    for (int i = 0; i < D.n; ++i) {
        if (sub & (1u << perm[i])) {
            v = perm[i];
            break;
        }
    }
    u32 closed_out_v = ((1u << v) | D.out[v]) & sub;
    u32 next_sub = sub & ~closed_out_v;
    u32 Qp = run_cl_rec(D, perm, next_sub, variant);

    bool add_v = false;
    if (variant == 0 || variant == 2) {
        add_v = ((D.in[v] & Qp) == 0);
    } else {
        u32 r1 = Qp;
        u32 t = Qp;
        while (t) {
            int u = __builtin_ctz(t);
            t &= t - 1;
            r1 |= (D.out[u] & sub);
        }
        u32 r2 = r1;
        t = r1;
        while (t) {
            int u = __builtin_ctz(t);
            t &= t - 1;
            r2 |= (D.out[u] & sub);
        }
        add_v = ((closed_out_v & ~r2) != 0);
    }

    if (!add_v) return Qp;
    u32 res = Qp | (1u << v);
    if (variant == 2 || variant == 3) {
        for (int i = 0; i < D.n; ++i) {
            int u = perm[i];
            if (u == v || !(res & (1u << u))) continue;
            u32 cand = res & ~(1u << u);
            u32 r1 = cand;
            u32 t = cand;
            while (t) {
                int x = __builtin_ctz(t);
                t &= t - 1;
                r1 |= (D.out[x] & sub);
            }
            u32 r2 = r1;
            t = r1;
            while (t) {
                int x = __builtin_ctz(t);
                t &= t - 1;
                r2 |= (D.out[x] & sub);
            }
            if ((r2 & sub) == sub) {
                res = cand;
            }
        }
    }
    return res;
}

struct Stats {
    double max_p_in_F;
    int argmax_v;
    double min_p_in_NplusF;
    int argmin_u;
};

Stats eval_exact(const Digraph& D, int variant) {
    std::vector<int> perm(D.n);
    std::iota(perm.begin(), perm.end(), 0);
    std::vector<u64> cntF(D.n, 0), cntN(D.n, 0);
    u64 total = 0;
    u32 all = (1u << D.n) - 1;
    do {
        u32 F = run_cl_rec(D, perm.data(), all, variant);
        u32 NF = D.n_plus_closed(F);
        for (int i = 0; i < D.n; ++i) {
            if (F & (1u << i)) cntF[i]++;
            if (NF & (1u << i)) cntN[i]++;
        }
        total++;
    } while (std::next_permutation(perm.begin(), perm.end()));
    Stats s{0.0, 0, 1.0, 0};
    for (int i = 0; i < D.n; ++i) {
        double pf = (double)cntF[i] / total;
        double pn = (double)cntN[i] / total;
        if (pf > s.max_p_in_F) { s.max_p_in_F = pf; s.argmax_v = i; }
        if (pn < s.min_p_in_NplusF) { s.min_p_in_NplusF = pn; s.argmin_u = i; }
    }
    return s;
}

Stats eval_mc(const Digraph& D, int variant, int samples, std::mt19937& rng) {
    std::vector<int> perm(D.n);
    std::iota(perm.begin(), perm.end(), 0);
    std::vector<int> cntF(D.n, 0), cntN(D.n, 0);
    u32 all = (1u << D.n) - 1;
    for (int s = 0; s < samples; ++s) {
        std::shuffle(perm.begin(), perm.end(), rng);
        u32 F = run_cl_rec(D, perm.data(), all, variant);
        u32 NF = D.n_plus_closed(F);
        for (int i = 0; i < D.n; ++i) {
            if (F & (1u << i)) cntF[i]++;
            if (NF & (1u << i)) cntN[i]++;
        }
    }
    Stats st{0.0, 0, 1.0, 0};
    for (int i = 0; i < D.n; ++i) {
        double pf = (double)cntF[i] / samples;
        double pn = (double)cntN[i] / samples;
        if (pf > st.max_p_in_F) { st.max_p_in_F = pf; st.argmax_v = i; }
        if (pn < st.min_p_in_NplusF) { st.min_p_in_NplusF = pn; st.argmin_u = i; }
    }
    return st;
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
    std::mt19937 rng(42);
    const char* vnames[4] = {"CL-Classical", "CL-2Dom", "CL-MinPrune", "CL-2Dom-MinPrune"};

    // 1. Check C3 + sink (n=4 oriented)
    {
        Digraph D(4);
        D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
        D.add_arc(0, 3);
        std::cout << "=== C3 + sink (n=4 oriented) ===\n";
        for (int v = 0; v < 4; ++v) {
            auto st = eval_exact(D, v);
            std::cout << "  " << vnames[v] << ": max P(v in F)=" << std::fixed << std::setprecision(5)
                      << st.max_p_in_F << " (v=" << st.argmax_v << "), min P(u in N+[F])="
                      << st.min_p_in_NplusF << " (u=" << st.argmin_u << ")\n";
        }
    }

    // 2. Random source-free scan n=4..7 (exact!) for all 4 variants
    std::cout << "\n=== Random source-free exact scan (n=4..7, oriented & general) ===\n";
    for (int oriented = 1; oriented >= 0; --oriented) {
        std::cout << (oriented ? "--- ORIENTED ---\n" : "--- WITH DIGONS ---\n");
        for (int v = 0; v < 4; ++v) {
            double worst_pf = 0.0, worst_pn = 1.0;
            Digraph best_pf_D, best_pn_D;
            for (int n = 4; n <= 7; ++n) {
                int trials = (n <= 5 ? 300 : (n == 6 ? 120 : 30));
                for (int t = 0; t < trials; ++t) {
                    double p = (t % 3 == 0 ? 0.3 : (t % 3 == 1 ? 0.5 : 0.7));
                    Digraph D = random_sf_digraph(n, p, oriented, rng);
                    auto st = eval_exact(D, v);
                    if (st.max_p_in_F > worst_pf) { worst_pf = st.max_p_in_F; best_pf_D = D; }
                    if (st.min_p_in_NplusF < worst_pn) { worst_pn = st.min_p_in_NplusF; best_pn_D = D; }
                }
            }
            std::cout << "  " << std::setw(17) << vnames[v]
                      << " | max P(v in F)=" << std::fixed << std::setprecision(5) << worst_pf
                      << " (n=" << best_pf_D.n << ")"
                      << " | min P(u in N+[F])=" << worst_pn
                      << " (n=" << best_pn_D.n << ")\n";
            if (worst_pf > 0.500001) {
                std::cout << "    FAIL max_pf: "; print_arcs(best_pf_D); std::cout << "\n";
            }
            if (worst_pn < 0.499999) {
                std::cout << "    FAIL min_pn: "; print_arcs(best_pn_D); std::cout << "\n";
            }
        }
    }

    // 3. SA attack on CL-MinPrune and CL-2Dom-MinPrune (and CL-Classical min_pn) for n=6..12
    std::cout << "\n=== SA Attack (n=6..12, MC=400 then verify 10000) ===\n";
    for (int mode = 0; mode < 4; ++mode) {
        int var = (mode == 0 ? 2 : (mode == 1 ? 3 : (mode == 2 ? 0 : 2)));
        bool check_pf = (mode < 2);
        const char* mname[4] = {
            "CL-MinPrune max P(v in F) [sf oriented]",
            "CL-2Dom-MinPrune max P(v in F) [sf oriented]",
            "CL-Classical min P(u in N+[F]) [any oriented]",
            "CL-MinPrune min P(u in N+[F]) [any oriented]"
        };
        double global_best = check_pf ? 0.0 : 1.0;
        Digraph global_D;
        for (int n : {6, 8, 10, 12}) {
            for (int restart = 0; restart < 6; ++restart) {
                Digraph D = random_sf_digraph(n, 0.45, true, rng);
                auto cur_st = eval_mc(D, var, 400, rng);
                double cur = check_pf ? cur_st.max_p_in_F : cur_st.min_p_in_NplusF;
                for (int step = 0; step < 300; ++step) {
                    Digraph cand = D;
                    int a = rng() % n, b = rng() % n;
                    if (a == b) continue;
                    int action = rng() % 3;
                    cand.out[a] &= ~(1u << b); cand.in[b] &= ~(1u << a);
                    cand.out[b] &= ~(1u << a); cand.in[a] &= ~(1u << b);
                    if (action == 1) cand.add_arc(a, b);
                    else if (action == 2) cand.add_arc(b, a);
                    if (check_pf && !cand.is_source_free()) continue;
                    auto cst = eval_mc(cand, var, 400, rng);
                    double val = check_pf ? cst.max_p_in_F : cst.min_p_in_NplusF;
                    bool better = check_pf ? (val >= cur) : (val <= cur);
                    double temp = 0.05 * (1.0 - (double)step / 300.0) + 0.002;
                    double diff = check_pf ? (val - cur) : (cur - val);
                    if (better || std::uniform_real_distribution<double>(0,1)(rng) < std::exp(diff / temp)) {
                        D = cand; cur = val;
                    }
                    if ((check_pf && cur > global_best) || (!check_pf && cur < global_best)) {
                        global_best = cur; global_D = D;
                    }
                }
            }
        }
        auto ver = eval_mc(global_D, var, 10000, rng);
        double vval = check_pf ? ver.max_p_in_F : ver.min_p_in_NplusF;
        std::cout << "  " << mname[mode] << " => verified(10k)=" << std::fixed << std::setprecision(5) << vval
                  << " (n=" << global_D.n << ")\n";
        if ((check_pf && vval > 0.505) || (!check_pf && vval < 0.495)) {
            std::cout << "    WITNESS: "; print_arcs(global_D); std::cout << "\n";
        }
    }
    return 0;
}
