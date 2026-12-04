#include "lp_common.hpp"
#include <iostream>
#include <iomanip>
#include <random>

using namespace std;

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
            int j = __builtin_ctz(mi);
            mi &= mi - 1;
            if (j <= i) continue;
            if (M[i] & M[j]) return false;
        }
    }
    return true;
}

// Build exact bcov=0 |T|=3 seed on n=9 (U,M,B) or n=12 (U,M,B,X) or n=10,11 (|X|=1,2)
static vector<uint32_t> make_umbx_seed(int xsize) {
    int n = 9 + xsize;
    vector<uint32_t> out(n, 0);
    // U={0,1,2} C3: 0->1->2->0
    out[0] |= (1u<<1); out[1] |= (1u<<2); out[2] |= (1u<<0);
    // M={3,4,5} C3: 3->4->5->3
    out[3] |= (1u<<4); out[4] |= (1u<<5); out[5] |= (1u<<3);
    // B={6,7,8} REVERSED C3: 7->6, 8->7, 6->8
    out[7] |= (1u<<6); out[8] |= (1u<<7); out[6] |= (1u<<8);
    // B -> U
    for (int b = 6; b < 9; ++b)
        for (int u = 0; u < 3; ++u) out[b] |= (1u << u);
    // M <-> B: m_{i-1} -> b_i, b_i -> m_i, m_{i+1}
    for (int i = 0; i < 3; ++i) {
        int m_prev = 3 + (i + 2) % 3;
        int m_cur  = 3 + i;
        int m_nxt  = 3 + (i + 1) % 3;
        int bi     = 6 + i;
        out[m_prev] |= (1u << bi);
        out[bi] |= (1u << m_cur) | (1u << m_nxt);
    }
    // X={9..9+xsize-1}: U -> X -> M, X non-adjacent to B (when xsize <= 3)
    for (int x = 9; x < n; ++x) {
        for (int u = 0; u < 3; ++u) out[u] |= (1u << x);
        for (int m = 3; m < 6; ++m) out[x] |= (1u << m);
    }
    // Orient X as a tournament (C3 if 3)
    for (int a = 0; a < xsize; ++a)
        for (int b = a + 1; b < xsize; ++b) {
            if (xsize == 3 && a == 0 && b == 2) out[9+b] |= (1u << (9+a));
            else out[9+a] |= (1u << (9+b));
        }
    return out;
}

// Build k copies of the 9-vertex UMB block (k=2 => n=18, |T| up to 6!)
static vector<uint32_t> make_multi_umb(int k, mt19937& rng) {
    int n = 9 * k;
    vector<uint32_t> out(n, 0);
    auto base = make_umbx_seed(0);
    for (int c = 0; c < k; ++c) {
        int off = 9 * c;
        for (int i = 0; i < 9; ++i) out[off + i] |= (base[i] << off);
    }
    // Orient cross-block edges: to keep U_c in T, for u in U_c and b in B_c:
    // NO vertex y in N^+(u) can beat b!
    // Simple safe rule: if block c1 < c2, orient ALL of block c2 -> block c1?
    // Wait: if block c2 -> block c1, then for u in U_{c1}, N^+(u) stays inside block c1!
    // What about u in U_{c2}? N^+(u) includes ALL of block c1! So to keep B_{c2} in B(U_{c2}),
    // we need B_{c2} -> block c1 (which is ALREADY true since c2 -> c1!!)!
    // WHOA!! THAT PRESERVES ALL 3k VERTICES IN T!!
    for (int c1 = 0; c1 < k; ++c1)
        for (int c2 = c1 + 1; c2 < k; ++c2) {
            for (int i = 0; i < 9; ++i)
                for (int j = 0; j < 9; ++j)
                    out[9*c2 + j] |= (1u << (9*c1 + i));
        }
    (void)rng;
    return out;
}

int main() {
    mt19937 rng(999);
    for (int xs = 0; xs <= 3; ++xs) {
        auto g = make_umbx_seed(xs);
        int n = (int)g.size();
        auto info = analyze_alpha2(n, g);
        auto lp = solve_vsok_lp(n, g, info);
        cout << "UMBX(xsize=" << xs << ", n=" << n << "): valid_d3=" << is_valid_d3_alpha2(n, g)
             << " bcov=" << info.num_bcov << " |T|=" << info.num_T
             << " vsok_lp=" << fixed << setprecision(6) << lp.val << endl;
    }
    {
        auto g = make_multi_umb(2, rng);
        int n = (int)g.size();
        auto info = analyze_alpha2(n, g);
        auto lp = solve_vsok_lp(n, g, info);
        cout << "2xUMB(n=18): valid_d3=" << is_valid_d3_alpha2(n, g)
             << " bcov=" << info.num_bcov << " |T|=" << info.num_T
             << " vsok_lp=" << fixed << setprecision(6) << lp.val << endl;
    }

    // Now run aggressive SA starting from UMBX(0..3) and 2xUMB(n=18) and n=10..18!
    double global_min_lp = 1.0;
    int global_max_T = 0;
    int total_irred_Tge2 = 0;
    int count_B_in_T = 0, count_B_inter_T = 0, count_T_nonedge = 0;
    int best_n = 0, best_T = 0;
    vector<uint32_t> best_out;
    vector<double> best_w;

    vector<vector<uint32_t>> seeds;
    for (int xs = 0; xs <= 3; ++xs) seeds.push_back(make_umbx_seed(xs));
    seeds.push_back(make_multi_umb(2, rng));
    // Also add UMBX(3) + 1, 2, 3 extra vertices (n=13,14,15)
    for (int extra = 1; extra <= 3; ++extra) {
        auto g = make_umbx_seed(3);
        int old_n = (int)g.size();
        int n = old_n + extra;
        g.resize(n, 0);
        for (int e = old_n; e < n; ++e) {
            // Make e beat U, M, B, X or vice versa
            for (int i = 0; i < old_n; ++i) {
                if (i < 3) g[i] |= (1u << e); // U -> e
                else g[e] |= (1u << i);       // e -> M, B, X? Wait: B must beat e!
            }
            for (int b = 6; b < 9; ++b) { g[e] &= ~(1u << b); g[b] |= (1u << e); }
        }
        for (int a = old_n; a < n; ++a)
            for (int b = a + 1; b < n; ++b) g[a] |= (1u << b);
        seeds.push_back(g);
    }

    for (size_t si = 0; si < seeds.size(); ++si) {
        int n = (int)seeds[si].size();
        int restarts = (n <= 12) ? 60 : 25;
        for (int rep = 0; rep < restarts; ++rep) {
            vector<uint32_t> out = seeds[si];
            // Small random perturbation on non-nonedges to diversify
            if (rep > 0) {
                for (int k = 0; k < 4; ++k) {
                    int i = rng() % n, j = rng() % n;
                    if (i == j) continue;
                    if (i > j) swap(i, j);
                    uint32_t oi = out[i], oj = out[j];
                    int ns = 1 + rng() % 3;
                    if (((out[i] >> j) & 1u) || ((out[j] >> i) & 1u)) {
                        out[i] = (out[i] & ~(1u << j)) | (((ns >> 1) & 1u) << j);
                        out[j] = (out[j] & ~(1u << i)) | ((ns & 1u) << i);
                    }
                    auto inf = analyze_alpha2(n, out);
                    if (inf.num_bcov > 0 || inf.num_T < 2) { out[i] = oi; out[j] = oj; }
                }
            }

            auto eval = [&](const vector<uint32_t>& g, Alpha2Info& info, double& lpval) -> double {
                info = analyze_alpha2(n, g);
                if (info.num_bcov > 0) { lpval = 1.0; return 10.0 + info.num_bcov; }
                if (info.num_T < 2) { lpval = 1.0; return 5.0 - info.num_T; }
                auto lp = solve_vsok_lp(n, g, info);
                lpval = lp.val;
                total_irred_Tge2++;
                if (info.num_T > global_max_T) {
                    global_max_T = info.num_T;
                    cout << "[MAX |T|] n=" << n << " |T|=" << info.num_T
                         << " lp=" << fixed << setprecision(6) << lpval << endl;
                }
                uint32_t Tmask = 0;
                for (int u = 0; u < n; ++u) if (!info.is_sok[u]) Tmask |= (1u << u);
                for (int u = 0; u < n; ++u) if (!info.is_sok[u]) {
                    if ((info.B[u] & Tmask) == info.B[u] && info.B[u] != 0) count_B_in_T++;
                    if (info.B[u] & Tmask) count_B_inter_T++;
                    if (info.M[u] & Tmask) count_T_nonedge++;
                }
                if (lpval < global_min_lp) {
                    global_min_lp = lpval;
                    best_n = n; best_T = info.num_T; best_out = g; best_w = lp.w;
                    cout << "[NEW MIN LP |T|>=2] n=" << n << " |T|=" << info.num_T
                         << " lp=" << fixed << setprecision(6) << lpval << endl;
                }
                return lpval;
            };

            Alpha2Info ci; double clp = 1.0;
            double cs = eval(out, ci, clp);
            int steps = (n <= 12) ? 800 : 400;
            for (int st = 0; st < steps; ++st) {
                int i = rng() % n, j = rng() % n;
                if (i == j) continue;
                if (i > j) swap(i, j);
                uint32_t oi = out[i], oj = out[j];
                int cur_state = (((out[i] >> j) & 1u) << 1) | ((out[j] >> i) & 1u);
                int ns = rng() % 4;
                if (ns == cur_state) continue;
                out[i] = (out[i] & ~(1u << j)) | (((ns >> 1) & 1u) << j);
                out[j] = (out[j] & ~(1u << i)) | ((ns & 1u) << i);
                if (ns == 0 && !is_valid_d3_alpha2(n, out)) {
                    out[i] = oi; out[j] = oj; continue;
                }
                Alpha2Info ni; double nlp = 1.0;
                double nsv = eval(out, ni, nlp);
                double temp = 0.03 * pow(0.02, (double)st / steps);
                if (nsv <= cs || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cs - nsv) / temp)) {
                    cs = nsv; ci = ni; clp = nlp;
                } else {
                    out[i] = oi; out[j] = oj;
                }
            }
        }
    }

    cout << "=== Seeded Multi-T Delta(D_bar)<=3 Summary ===" << endl;
    cout << "total_irred_Tge2=" << total_irred_Tge2 << " global_max_T=" << global_max_T << endl;
    cout << "count_B_in_T=" << count_B_in_T << " count_B_inter_T=" << count_B_inter_T
         << " count_T_nonedge=" << count_T_nonedge << endl;
    cout << "global_min_lp=" << fixed << setprecision(8) << global_min_lp << " (n=" << best_n << ", |T|=" << best_T << ")" << endl;
    if (!best_out.empty()) {
        auto info = analyze_alpha2(best_n, best_out);
        cout << "Best graph n=" << best_n << " |T|=" << info.num_T << " T={";
        for (int i = 0; i < best_n; ++i) if (!info.is_sok[i]) cout << i << " ";
        cout << "}:" << endl;
        for (int i = 0; i < best_n; ++i) {
            cout << "  " << i << " ->";
            for (int j = 0; j < best_n; ++j) if ((best_out[i] >> j) & 1u) cout << " " << j;
            cout << "  (w=" << setprecision(5) << (i < (int)best_w.size() ? best_w[i] : 0.0) << ")" << endl;
        }
    }
    return 0;
}
