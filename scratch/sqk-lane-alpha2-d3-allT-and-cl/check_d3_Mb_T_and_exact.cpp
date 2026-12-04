#include "lp_common.hpp"
#include <iostream>
#include <iomanip>
#include <random>

using namespace std;

// Check how often our exact Theorem (B(u) <= S and M(b) cap T = empty) holds on random & seeded Delta(D_bar)<=3 |T|>=2 graphs,
// and check if M(b) cap T != empty EVER happens!
static bool is_valid_d3_alpha2(int n, const vector<uint32_t>& out) {
    uint32_t full = (1u << n) - 1u;
    vector<uint32_t> M(n, 0);
    for (int i = 0; i < n; ++i) {
        uint32_t adj = (1u << i) | out[i];
        for (int j = 0; j < n; ++j) if ((out[j] >> i) & 1u) adj |= (1u << j);
        M[i] = full ^ adj;
        if (__builtin_popcount(M[i]) > 3) return false;
    }
    for (int i = 0; i < n; ++i) {
        uint32_t mi = M[i];
        while (mi) {
            int j = __builtin_ctz(mi); mi &= mi - 1;
            if (j <= i) continue;
            if (M[i] & M[j]) return false;
        }
    }
    return true;
}

static vector<uint32_t> make_d7_bip() {
    vector<uint32_t> out(7, 0);
    out[1]|=(1u<<2); out[2]|=(1u<<3); out[3]|=(1u<<1);
    out[4]|=(1u<<5); out[5]|=(1u<<6); out[6]|=(1u<<4);
    for (int b = 4; b <= 6; ++b) out[b] |= (1u << 0);
    for (int i = 0; i < 3; ++i) {
        out[1 + (i+2)%3] |= (1u << (4+i));
        out[4+i] |= (1u << (1 + (i+1)%3));
    }
    return out;
}

int main() {
    mt19937 rng(31415);
    int total_Tge2 = 0, satisfies_thm = 0, has_B_in_T = 0, has_Mb_in_T = 0, has_B_inter_T = 0;
    double min_lp_thm_false = 1.0, min_lp_all = 1.0;

    // Start from D7_bip + 2..5 extra vertices and SA for |T|>=2, bcov=0
    auto d7 = make_d7_bip();
    for (int n : {8, 9, 10, 11, 12}) {
        for (int rep = 0; rep < 50; ++rep) {
            vector<uint32_t> g(n, 0);
            for (int i = 0; i < 7; ++i) g[i] = d7[i];
            for (int i = 7; i < n; ++i)
                for (int j = 0; j < i; ++j)
                    if (rng() & 1) g[i] |= (1u << j); else g[j] |= (1u << i);

            auto eval = [&](const vector<uint32_t>& gr) -> double {
                auto info = analyze_alpha2(n, gr);
                if (info.num_bcov > 0) return 5.0 + info.num_bcov;
                if (info.num_T >= 2) {
                    total_Tge2++;
                    uint32_t Tmask = 0;
                    for (int u = 0; u < n; ++u) if (!info.is_sok[u]) Tmask |= (1u << u);
                    // For each u in T, check if there exist 3 blockers b1,b2,b3 in B(u) cap S with M(b_i) cap T = empty
                    // Remember: for u in T, M(u)={m0,m1,m2} C3. For each m_j, we need b in B(u) with M(u) cap N^-[b] = {m_j}.
                    bool thm_ok = true;
                    bool b_inter_t = false, mb_inter_t = false;
                    for (int u = 0; u < n; ++u) if (!info.is_sok[u]) {
                        if ((info.B[u] & Tmask) == info.B[u]) has_B_in_T++;
                        if (info.B[u] & Tmask) b_inter_t = true;
                        uint32_t mu = info.M[u];
                        uint32_t m_list[3]; int mc = 0;
                        for (int m = 0; m < n; ++m) if ((mu >> m) & 1u) m_list[mc++] = m;
                        if (mc != 3) { thm_ok = false; continue; }
                        for (int idx = 0; idx < 3; ++idx) {
                            int target_m = m_list[idx];
                            bool found_good_b = false;
                            uint32_t bu = info.B[u];
                            while (bu) {
                                int b = __builtin_ctz(bu); bu &= bu - 1;
                                uint32_t nm = (1u << b) | info.in_mask[b];
                                if ((mu & nm) == (1u << target_m)) {
                                    if (info.is_sok[b] && (info.M[b] & Tmask) == 0) {
                                        found_good_b = true; break;
                                    }
                                    if (info.M[b] & Tmask) mb_inter_t = true;
                                }
                            }
                            if (!found_good_b) thm_ok = false;
                        }
                    }
                    if (b_inter_t) has_B_inter_T++;
                    if (mb_inter_t) has_Mb_in_T++;
                    auto lp = solve_vsok_lp(n, gr, info);
                    if (lp.val < min_lp_all) min_lp_all = lp.val;
                    if (thm_ok) satisfies_thm++;
                    else if (lp.val < min_lp_thm_false) {
                        min_lp_thm_false = lp.val;
                    }
                    return lp.val - 0.02 * info.num_T;
                }
                return 2.0 - 0.5 * info.num_T;
            };
            double cs = eval(g);
            for (int st = 0; st < 600; ++st) {
                int i = rng() % n, j = rng() % n;
                if (i == j) continue;
                if (i > j) swap(i, j);
                uint32_t oi = g[i], oj = g[j];
                int ns = rng() % 4;
                g[i] = (g[i] & ~(1u << j)) | (((ns >> 1) & 1u) << j);
                g[j] = (g[j] & ~(1u << i)) | ((ns & 1u) << i);
                if (ns == 0 && !is_valid_d3_alpha2(n, g)) { g[i] = oi; g[j] = oj; continue; }
                double nsv = eval(g);
                if (nsv <= cs || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cs - nsv) / 0.02)) {
                    cs = nsv;
                } else { g[i] = oi; g[j] = oj; }
            }
        }
    }
    cout << "total_Tge2=" << total_Tge2 << " satisfies_thm=" << satisfies_thm
         << " has_B_in_T=" << has_B_in_T << " has_B_inter_T=" << has_B_inter_T
         << " has_Mb_in_T=" << has_Mb_in_T << endl;
    cout << "min_lp_all=" << fixed << setprecision(6) << min_lp_all
         << " min_lp_thm_false=" << min_lp_thm_false << endl;
    return 0;
}
