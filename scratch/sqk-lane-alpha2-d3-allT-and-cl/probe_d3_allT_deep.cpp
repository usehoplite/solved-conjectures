#include "lp_common.hpp"
#include <iostream>
#include <iomanip>
#include <random>

using namespace std;

// Test ALL possible Delta(D_bar)<=3 |T|>=2 structures:
// Specifically check:
// 1. Can T have non-edges inside T (u1 in M(u2))?
// 2. Can B(u) <= T EVER happen?
// 3. What is the minimum V x S_ok LP across 50,000+ irreducible |T|>=2 graphs (n=8..14)?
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
    mt19937 rng(202699);
    auto d7 = make_d7_bip();
    int total_Tge2 = 0, max_T = 0, cnt_B_in_T = 0, cnt_T_nonedge = 0, cnt_thm11 = 0;
    double min_lp = 1.0;
    int best_n = 0, best_T = 0;
    vector<uint32_t> best_g;

    for (int n : {8, 9, 10, 11, 12, 13, 14}) {
        int restarts = (n <= 11) ? 80 : 40;
        for (int rep = 0; rep < restarts; ++rep) {
            vector<uint32_t> g(n, 0);
            if (rep % 2 == 0) {
                for (int i = 0; i < 7; ++i) g[i] = d7[i];
                for (int i = 7; i < n; ++i)
                    for (int j = 0; j < i; ++j) {
                        int r = rng() % 5;
                        if (r < 2) g[i] |= (1u << j);
                        else if (r < 4) g[j] |= (1u << i);
                        else { g[i] |= (1u << j); g[j] |= (1u << i); }
                    }
            } else if (n == 14) {
                // Two copies of D7_bip with random cross edges
                for (int i = 0; i < 7; ++i) {
                    g[i] = d7[i];
                    g[7 + i] = (d7[i] << 7);
                }
                for (int i = 0; i < 7; ++i)
                    for (int j = 7; j < 14; ++j)
                        if (rng() & 1) g[i] |= (1u << j); else g[j] |= (1u << i);
            } else {
                for (int i = 0; i < 7; ++i) g[i] = d7[i];
                for (int i = 7; i < n; ++i)
                    for (int j = 0; j < i; ++j)
                        if (rng() & 1) g[i] |= (1u << j); else g[j] |= (1u << i);
            }

            auto eval = [&](const vector<uint32_t>& gr) -> double {
                auto info = analyze_alpha2(n, gr);
                if (info.num_bcov > 0) return 5.0 + 0.3 * info.num_bcov - 0.1 * info.num_T;
                if (info.num_T < 2) return 2.0 - 0.5 * info.num_T;
                total_Tge2++;
                if (info.num_T > max_T) {
                    max_T = info.num_T;
                    cout << "[MAX |T|] n=" << n << " |T|=" << info.num_T << endl;
                }
                uint32_t Tmask = 0;
                for (int u = 0; u < n; ++u) if (!info.is_sok[u]) Tmask |= (1u << u);
                bool thm11 = true;
                for (int u = 0; u < n; ++u) if (!info.is_sok[u]) {
                    if ((info.B[u] & Tmask) == info.B[u]) cnt_B_in_T++;
                    if (info.M[u] & Tmask) cnt_T_nonedge++;
                    uint32_t mu = info.M[u];
                    for (int m = 0; m < n; ++m) if ((mu >> m) & 1u) {
                        bool ok_b = false;
                        uint32_t bu = info.B[u];
                        while (bu) {
                            int b = __builtin_ctz(bu); bu &= bu - 1;
                            if ((mu & ((1u << b) | info.in_mask[b])) == (1u << m)) {
                                if (info.is_sok[b] && (info.M[b] & Tmask) == 0) { ok_b = true; break; }
                            }
                        }
                        if (!ok_b) thm11 = false;
                    }
                }
                if (thm11) cnt_thm11++;
                auto lp = solve_vsok_lp(n, gr, info);
                if (lp.val < min_lp) {
                    min_lp = lp.val; best_n = n; best_T = info.num_T; best_g = gr;
                    cout << "[NEW MIN LP |T|>=2] n=" << n << " |T|=" << info.num_T
                         << " thm11=" << thm11 << " lp=" << fixed << setprecision(6) << lp.val << endl;
                }
                return lp.val - (rep % 3 == 0 ? 0.01 * info.num_T : 0.0);
            };

            double cs = eval(g);
            int steps = (n <= 11) ? 700 : 400;
            for (int st = 0; st < steps; ++st) {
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
    cout << "=== Deep Delta(D_bar)<=3 |T|>=2 Summary ===" << endl;
    cout << "total_Tge2=" << total_Tge2 << " max_T=" << max_T << " cnt_thm11=" << cnt_thm11 << endl;
    cout << "cnt_B_in_T=" << cnt_B_in_T << " cnt_T_nonedge=" << cnt_T_nonedge << endl;
    cout << "min_lp=" << fixed << setprecision(8) << min_lp << " (n=" << best_n << ", |T|=" << best_T << ")" << endl;
    return 0;
}
