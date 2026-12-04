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

// Build exact D7_bip-style gadget with u_cnt in {1,2}, x_cnt in {0,1,2}:
// U = [0..u_cnt-1], M = [u_cnt..u_cnt+2], B = [u_cnt+3..u_cnt+5], X = [u_cnt+6..n-1]
static vector<uint32_t> make_d7_gadget(int u_cnt, int x_cnt) {
    int n = u_cnt + 6 + x_cnt;
    vector<uint32_t> out(n, 0);
    int m0 = u_cnt, b0 = u_cnt + 3, x0 = u_cnt + 6;
    // Inside U: tournament
    for (int i = 0; i < u_cnt; ++i)
        for (int j = i + 1; j < u_cnt; ++j) out[i] |= (1u << j);
    // M: C3 (m0 -> m1 -> m2 -> m0)
    out[m0] |= (1u << (m0+1)); out[m0+1] |= (1u << (m0+2)); out[m0+2] |= (1u << m0);
    // B: C3 (b0 -> b1 -> b2 -> b0)
    out[b0] |= (1u << (b0+1)); out[b0+1] |= (1u << (b0+2)); out[b0+2] |= (1u << b0);
    // B -> U
    for (int i = 0; i < 3; ++i)
        for (int u = 0; u < u_cnt; ++u) out[b0+i] |= (1u << u);
    // M <-> B: m_{i-1} -> b_i, b_i -> m_{i+1}, m_i non-adjacent to b_i!
    for (int i = 0; i < 3; ++i) {
        int m_prev = m0 + (i + 2) % 3;
        int m_nxt  = m0 + (i + 1) % 3;
        out[m_prev] |= (1u << (b0+i));
        out[b0+i] |= (1u << m_nxt);
    }
    // X: U -> X -> M, X non-adjacent to B! (since deg_bar(b_i)=1+x_cnt <= 3)
    for (int x = x0; x < n; ++x) {
        for (int u = 0; u < u_cnt; ++u) out[u] |= (1u << x);
        for (int i = 0; i < 3; ++i) out[x] |= (1u << (m0+i));
    }
    for (int a = x0; a < n; ++a)
        for (int b = a + 1; b < n; ++b) out[a] |= (1u << b);
    return out;
}

// Compose k disjoint gadgets (e.g. k=2 of 7v or 8v -> n=14,16 with |T|=2,3,4!)
static vector<uint32_t> compose_gadgets(const vector<vector<uint32_t>>& gs, int cross_mode) {
    int n = 0;
    vector<int> off;
    for (auto& g : gs) { off.push_back(n); n += (int)g.size(); }
    vector<uint32_t> out(n, 0);
    for (size_t k = 0; k < gs.size(); ++k)
        for (size_t i = 0; i < gs[k].size(); ++i)
            out[off[k] + i] |= (gs[k][i] << off[k]);
    // Orient cross edges between gadget k1 < k2:
    for (size_t k1 = 0; k1 < gs.size(); ++k1) {
        for (size_t k2 = k1 + 1; k2 < gs.size(); ++k2) {
            for (size_t i = 0; i < gs[k1].size(); ++i) {
                for (size_t j = 0; j < gs[k2].size(); ++j) {
                    if (cross_mode == 0) {
                        // k2 -> k1 everywhere
                        out[off[k2] + j] |= (1u << (off[k1] + i));
                    } else {
                        // Cyclic if 3 gadgets: 0->1->2->0
                        bool fwd = ((k2 - k1) == 1) || (gs.size() == 3 && k1 == 0 && k2 == 2 && false);
                        if (gs.size() == 3 && k1 == 0 && k2 == 2) fwd = false;
                        if (fwd) out[off[k1] + i] |= (1u << (off[k2] + j));
                        else out[off[k2] + j] |= (1u << (off[k1] + i));
                    }
                }
            }
        }
    }
    return out;
}

int main() {
    vector<pair<string, vector<uint32_t>>> seeds;
    seeds.push_back({"D7(u=1,x=0)", make_d7_gadget(1, 0)});
    seeds.push_back({"D8(u=2,x=0)", make_d7_gadget(2, 0)});
    seeds.push_back({"D9(u=2,x=1)", make_d7_gadget(2, 1)});
    seeds.push_back({"D10(u=2,x=2)", make_d7_gadget(2, 2)});
    seeds.push_back({"D9(u=1,x=2)", make_d7_gadget(1, 2)});
    seeds.push_back({"2xD7(n=14)", compose_gadgets({make_d7_gadget(1,0), make_d7_gadget(1,0)}, 0)});
    seeds.push_back({"2xD8(n=16)", compose_gadgets({make_d7_gadget(2,0), make_d7_gadget(2,0)}, 0)});
    seeds.push_back({"3xD7_cyc(n=21)", compose_gadgets({make_d7_gadget(1,0), make_d7_gadget(1,0), make_d7_gadget(1,0)}, 1)});
    seeds.push_back({"D8+D10(n=18)", compose_gadgets({make_d7_gadget(2,0), make_d7_gadget(2,2)}, 0)});

    for (auto& [name, g] : seeds) {
        int n = (int)g.size();
        auto info = analyze_alpha2(n, g);
        auto lp = solve_vsok_lp(n, g, info);
        cout << name << " (n=" << n << "): valid_d3=" << is_valid_d3_alpha2(n, g)
             << " bcov=" << info.num_bcov << " |T|=" << info.num_T
             << " vsok_lp=" << fixed << setprecision(6) << lp.val << endl;
    }

    // Now run aggressive SA from these REAL bcov=0, |T|>=2 seeds!
    mt19937 rng(20261204);
    double global_min_lp = 1.0;
    int global_max_T = 0;
    int total_irred_Tge2 = 0;
    int count_B_in_T = 0, count_B_inter_T = 0, count_T_nonedge = 0;
    int best_n = 0, best_T = 0;
    vector<uint32_t> best_out;
    vector<double> best_w;

    vector<vector<uint32_t>> sa_seeds;
    for (auto& [name, g] : seeds) {
        if (g.size() <= 18) sa_seeds.push_back(g);
    }

    for (size_t si = 0; si < sa_seeds.size(); ++si) {
        int n = (int)sa_seeds[si].size();
        int restarts = (n <= 12) ? 60 : 25;
        for (int rep = 0; rep < restarts; ++rep) {
            vector<uint32_t> out = sa_seeds[si];
            auto eval = [&](const vector<uint32_t>& g, Alpha2Info& info, double& lpval) -> double {
                info = analyze_alpha2(n, g);
                if (info.num_bcov > 0) { lpval = 1.0; return 10.0 + info.num_bcov; }
                auto lp = solve_vsok_lp(n, g, info);
                lpval = lp.val;
                if (info.num_T >= 2) {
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
                }
                if (info.num_T < 2) return lpval + 0.25 * (2 - info.num_T);
                return lpval - (rep % 3 == 0 ? 0.005 * info.num_T : 0.0);
            };

            Alpha2Info ci; double clp = 1.0;
            double cs = eval(out, ci, clp);
            int steps = (n <= 12) ? 1000 : 500;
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
                double temp = 0.025 * pow(0.02, (double)st / steps);
                if (nsv <= cs || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cs - nsv) / temp)) {
                    cs = nsv; ci = ni; clp = nlp;
                } else {
                    out[i] = oi; out[j] = oj;
                }
            }
        }
    }

    cout << "=== Real Multi-T Delta(D_bar)<=3 Summary ===" << endl;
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
