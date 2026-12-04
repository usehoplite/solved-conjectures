#include "sqk_common.hpp"
#include <iomanip>

// Test corrected Special QK family on Generalized Break Digraphs H = T u S:
//   M2(v) = S \ (N^{++}_H[v] u N^-_H(v))
//   Q_spec2(H) = {Q in Q(H) : Q <= S} u { {v} u A_v in Q(H) : v in T, A_v in K(H[M2(v)]) }
// Also test Q_spec2_plus(H): for H+, also allow A_v in K(H[M1(v)]) where M1(v) = S \ (N^+_H[v] u N^-_H(v))

std::vector<uint32_t> get_special_qks_M2(const Digraph& H, int nT, bool include_M1, bool allow_non_minimal_S) {
    int n = H.n;
    uint32_t maskS = ((1u << n) - 1u) ^ ((1u << nT) - 1u);
    std::vector<uint32_t> res;

    auto allQ = allow_non_minimal_S ? enumerate_all_qks(H) : enumerate_minimal_qks(H);
    for (uint32_t Q : allQ) {
        if ((Q & ~maskS) == 0) res.push_back(Q);
    }

    for (int v = 0; v < nT; ++v) {
        uint32_t dom2 = H.two_dom(1u << v);
        uint32_t M2 = maskS & ~dom2 & ~H.in[v];
        for (uint32_t Av : enumerate_kernels_on(H, M2)) {
            uint32_t Q = (1u << v) | Av;
            if (H.is_qk(Q)) res.push_back(Q);
        }
        if (include_M1) {
            uint32_t M1 = maskS & ~H.out[v] & ~H.in[v];
            for (uint32_t Av : enumerate_kernels_on(H, M1)) {
                uint32_t Q = (1u << v) | Av;
                if (H.is_qk(Q)) res.push_back(Q);
            }
        }
    }
    std::sort(res.begin(), res.end());
    res.erase(std::unique(res.begin(), res.end()), res.end());
    return res;
}

Digraph random_break(int nT, int nS, bool allow_digons, std::mt19937& rng) {
    int n = nT + nS;
    std::uniform_real_distribution<double> U(0.0, 1.0);
    while (true) {
        Digraph H(n);
        for (int i = 0; i < nT; ++i)
            for (int j = i + 1; j < nT; ++j) {
                if (allow_digons && U(rng) < 0.15) { H.add_arc(i, j); H.add_arc(j, i); }
                else if (U(rng) < 0.5) H.add_arc(i, j);
                else H.add_arc(j, i);
            }
        for (int i = nT; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                if (U(rng) < 0.35) H.add_arc(i, j);
        for (int t = 0; t < nT; ++t)
            for (int s = nT; s < n; ++s) {
                bool ts = U(rng) < 0.35, st = U(rng) < 0.25;
                if (!allow_digons && ts && st) { if (U(rng) < 0.5) st = false; else ts = false; }
                if (ts) H.add_arc(t, s);
                if (st) H.add_arc(s, t);
            }
        if (H.is_source_free()) return H;
    }
}

bool mutate_break(Digraph& H, int nT, bool allow_digons, std::mt19937& rng) {
    int n = H.n;
    Digraph old = H;
    int kind = rng() % 3;
    if (kind == 0 && nT >= 2) {
        int i = rng() % nT, j = rng() % nT;
        if (i == j) return false;
        if (i > j) std::swap(i, j);
        bool ij = H.has_arc(i, j);
        H.remove_arc(i, j); H.remove_arc(j, i);
        if (allow_digons) {
            int m = rng() % 3;
            if (m == 0) H.add_arc(i, j);
            else if (m == 1) H.add_arc(j, i);
            else { H.add_arc(i, j); H.add_arc(j, i); }
        } else {
            if (ij) H.add_arc(j, i); else H.add_arc(i, j);
        }
    } else if (kind == 1 && n - nT >= 2) {
        int nS = n - nT;
        int i = nT + (rng() % nS), j = nT + (rng() % nS);
        if (i == j) return false;
        if (i > j) std::swap(i, j);
        if (H.has_arc(i, j)) H.remove_arc(i, j); else H.add_arc(i, j);
    } else {
        int t = rng() % nT, s = nT + (rng() % (n - nT));
        int m = allow_digons ? (rng() % 4) : (rng() % 3);
        H.remove_arc(t, s); H.remove_arc(s, t);
        if (m == 1) H.add_arc(t, s);
        else if (m == 2) H.add_arc(s, t);
        else if (m == 3) { H.add_arc(t, s); H.add_arc(s, t); }
    }
    if (!H.is_source_free()) { H = old; return false; }
    return true;
}

int main() {
    std::mt19937 rng(2026);
    std::cout << std::fixed << std::setprecision(4);
    std::vector<std::pair<int,int>> splits = {{3,2}, {3,3}, {3,4}, {4,3}, {4,4}, {5,4}, {7,3}};

    for (bool allow_digons : {false, true}) {
        std::cout << "=== Corrected Special QK M2(v) on Generalized Break (digons=" << allow_digons << ") ===\n";
        for (auto [nT, nS] : splits) {
            int n = nT + nS;
            double max_m2 = 0, max_hp_m2 = 0, max_hp_m12 = 0;
            int fail_m2 = 0, fail_hp_m2 = 0, fail_hp_m12 = 0;
            Digraph w_m2, w_hp_m12;
            bool got_m2 = false, got_hp_m12 = false;

            for (int trial = 0; trial < 20; ++trial) {
                Digraph H = random_break(nT, nS, allow_digons, rng);
                int target = trial % 3;
                auto eval = [&](const Digraph& G) {
                    auto sm2 = get_special_qks_M2(G, nT, false, false);
                    auto sm2_all = get_special_qks_M2(G, nT, false, true);
                    auto sm12_all = get_special_qks_M2(G, nT, true, true);
                    double v1 = compute_val_fsqk(n, sm2);
                    double v2 = compute_val_fsqk_H_plus(G, sm2_all);
                    double v3 = compute_val_fsqk_H_plus(G, sm12_all);
                    if (v1 > max_m2) max_m2 = v1;
                    if (v2 > max_hp_m2) max_hp_m2 = v2;
                    if (v3 > max_hp_m12) max_hp_m12 = v3;
                    if (v1 > 0.5 + 1e-6) { ++fail_m2; if (!got_m2) { got_m2 = true; w_m2 = G; } }
                    if (v2 > 0.5 + 1e-6) ++fail_hp_m2;
                    if (v3 > 0.5 + 1e-6) { ++fail_hp_m12; if (!got_hp_m12) { got_hp_m12 = true; w_hp_m12 = G; } }
                    if (target == 0) return v1;
                    if (target == 1) return v2;
                    return v3;
                };
                double cur = eval(H);
                for (int step = 0; step < 300; ++step) {
                    Digraph cand = H;
                    if (!mutate_break(cand, nT, allow_digons, rng)) continue;
                    double nxt = eval(cand);
                    double temp = 0.06 * (1.0 - step / 300.0) + 0.005;
                    if (nxt >= cur || std::uniform_real_distribution<double>(0,1)(rng) < std::exp((nxt - cur)/temp)) {
                        H = cand; cur = nxt;
                    }
                }
            }
            std::cout << "(nT=" << nT << ",nS=" << nS << ") "
                      << "max_M2(H)=" << max_m2 << " (fail=" << fail_m2 << ") "
                      << "max_M2(H+)=" << max_hp_m2 << " (fail=" << fail_hp_m2 << ") "
                      << "max_M12(H+)=" << max_hp_m12 << " (fail=" << fail_hp_m12 << ")\n";
            if (got_m2 && n <= 8) {
                std::cout << "  [M2(H)>1/2 witness] "; print_digraph(w_m2);
            }
            if (got_hp_m12 && n <= 8) {
                std::cout << "  [M12(H+)>1/2 witness] "; print_digraph(w_hp_m12);
            }
        }
    }
    return 0;
}
