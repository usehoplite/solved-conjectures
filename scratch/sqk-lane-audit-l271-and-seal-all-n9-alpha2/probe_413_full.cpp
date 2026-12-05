#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <cstdint>
#include <cmath>

// Get all QKs of n-vertex digraph (avoiding vertex 1 if avoid_a is true)
// Since alpha(D) <= 2, every QK has size 1 or 2!
static inline int get_qks_alpha2(int n, const int adj[10], bool avoid_a, int covs[64]) {
    int all_v = (1 << n) - 1;
    int cnt = 0;
    for (int u = 0; u < n; ++u) {
        if (avoid_a && u == 1) continue;
        int n1 = (1 << u) | adj[u];
        int n2 = n1;
        int tmp = n1;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            n2 |= adj[v];
            tmp &= tmp - 1;
        }
        if (n2 == all_v) covs[cnt++] = n1;
    }
    for (int u = 0; u < n; ++u) {
        if (avoid_a && u == 1) continue;
        for (int v = u + 1; v < n; ++v) {
            if (avoid_a && v == 1) continue;
            if (((adj[u] >> v) & 1) || ((adj[v] >> u) & 1)) continue;
            int n1 = (1 << u) | (1 << v) | adj[u] | adj[v];
            int n2 = n1;
            int tmp = n1;
            while (tmp) {
                int w = __builtin_ctz(tmp);
                n2 |= adj[w];
                tmp &= tmp - 1;
            }
            if (n2 == all_v) covs[cnt++] = n1;
        }
    }
    return cnt;
}

static inline bool has_strong_p(int n, const int covs[64], int cnt) {
    int all_v = (1 << n) - 1;
    for (int i = 0; i < cnt; ++i) {
        if (covs[i] == all_v) return true;
        for (int j = i + 1; j < cnt; ++j) {
            if ((covs[i] | covs[j]) == all_v) return true;
        }
    }
    return false;
}

static inline double approx_wlqk(int n, const int covs[64], int cnt, int iters = 150) {
    if (cnt == 0) return 0.0;
    double w[10];
    for (int i = 0; i < n; ++i) w[i] = 1.0 / n;
    double best_min = 0.0;
    double avg_cov[10] = {0};
    for (int it = 1; it <= iters; ++it) {
        int best_q = 0;
        double best_val = -1.0;
        for (int q = 0; q < cnt; ++q) {
            double val = 0.0;
            int cm = covs[q];
            while (cm) {
                int v = __builtin_ctz(cm);
                val += w[v];
                cm &= cm - 1;
            }
            if (val > best_val) { best_val = val; best_q = q; }
        }
        int cm = covs[best_q];
        double eta = 0.5 / std::sqrt((double)it);
        double sumw = 0.0;
        for (int v = 0; v < n; ++v) {
            if ((cm >> v) & 1) {
                avg_cov[v] += 1.0;
                w[v] *= std::exp(-eta);
            }
            sumw += w[v];
        }
        for (int v = 0; v < n; ++v) w[v] /= sumw;
        double cur_min = 1e9;
        for (int v = 0; v < n; ++v) cur_min = std::min(cur_min, avg_cov[v] / it);
        if (cur_min > best_min) best_min = cur_min;
        if (best_min >= 0.5 - 1e-9) return best_min;
    }
    return best_min;
}

// Check if D[mask] has an out-kernel (for alpha <= 2, size 1 or 2)
static inline bool has_ok_alpha2(int n, const int adj[10], int mask) {
    int m = mask;
    while (m) {
        int u = __builtin_ctz(m);
        if (((adj[u] | (1 << u)) & mask) == mask) return true;
        m &= m - 1;
    }
    m = mask;
    while (m) {
        int u = __builtin_ctz(m);
        int m2 = m & (m - 1);
        while (m2) {
            int v = __builtin_ctz(m2);
            if (!((adj[u] >> v) & 1) && !((adj[v] >> u) & 1)) {
                if (((adj[u] | adj[v] | (1 << u) | (1 << v)) & mask) == mask) return true;
            }
            m2 &= m2 - 1;
        }
        m &= m - 1;
    }
    return false;
}

void get_4tournaments(std::vector<std::array<int, 4>>& res) {
    res.push_back({(1<<1)|(1<<2)|(1<<3), (1<<2)|(1<<3), (1<<3), 0});
    res.push_back({(1<<1)|(1<<2)|(1<<3), (1<<2), (1<<3), (1<<1)});
    res.push_back({(1<<1)|(1<<3), (1<<2)|(1<<3), (1<<0)|(1<<3), 0});
    res.push_back({(1<<1)|(1<<3), (1<<2)|(1<<3), (1<<0), (1<<2)});
}

void get_3alpha2(std::vector<std::array<int, 3>>& res, std::vector<std::string>& names) {
    res.push_back({(1<<1)|(1<<2), (1<<2), 0}); names.push_back("T3");
    res.push_back({(1<<1), (1<<2), (1<<0)}); names.push_back("C3");
    res.push_back({(1<<1), (1<<2), 0}); names.push_back("P3");
    res.push_back({0, (1<<0)|(1<<2), 0}); names.push_back("OutStar");
    res.push_back({(1<<1), 0, (1<<1)}); names.push_back("InStar");
}

void test_H43_with_bdeg_and_full_D() {
    std::vector<std::array<int, 4>> T4s;
    get_4tournaments(T4s);
    const char* bnames[4] = {"T4", "s->C3", "C3->s", "ST4"};
    std::vector<std::array<int, 3>> M3s;
    std::vector<std::string> mnames;
    get_3alpha2(M3s, mnames);

    // In D of shape (4, 1, 3) with delta^-(D) >= 2 and delta^+(D) >= 1:
    // Every b in B has NO arc from u* (0), so b can get at most 1 in-neighbor from a (1).
    // Hence d^-_{B u M^-}(b) >= 1 ALWAYS!
    // Similarly, every m in M^- can get at most 1 in-neighbor from a (1),
    // so d^-_{B u M^-}(m) >= 1 ALWAYS, and if a -/-> m, then d^-_{B u M^-}(m) >= 2!
    // Let's test ALL 8 aM masks (or just filter by in_m + ((aM>>k)&1) >= 2)
    // AND check if H_tilde fails -> expand to ALL valid 9v realizations D (adding a<->B and a<->M^-)!
    long long h_total = 0, h_sp = 0, h_lp = 0, h_fail = 0;
    long long d_total = 0, d_sp = 0, d_lp = 0, d_fail = 0;

    // Precompute all 3^4 = 81 states for a <-> B (0: none, 1: a->b, 2: b->a)
    struct AState4 { int a_to_b; int b_to_a; int non_b; };
    std::vector<AState4> ab_states;
    for (int t0=0;t0<3;++t0) for (int t1=0;t1<3;++t1) for (int t2=0;t2<3;++t2) for (int t3=0;t3<3;++t3) {
        int ab = (t0==1?1:0)|(t1==1?2:0)|(t2==1?4:0)|(t3==1?8:0);
        int ba = (t0==2?1:0)|(t1==2?2:0)|(t2==2?4:0)|(t3==2?8:0);
        int nb = (t0==0?1:0)|(t1==0?2:0)|(t2==0?4:0)|(t3==0?8:0);
        ab_states.push_back({ab, ba, nb});
    }

    for (int bi = 0; bi < 4; ++bi) {
        int bin_in[4] = {0,0,0,0};
        for (int u = 0; u < 4; ++u)
            for (int v = 0; v < 4; ++v)
                if ((T4s[bi][u] >> v) & 1) bin_in[v]++;

        for (int mi = 0; mi < (int)M3s.size(); ++mi) {
            bool has_ne02 = (mi >= 2);
            struct BState { int b_to_m; int m_to_b; int non_m; };
            std::vector<BState> states;
            for (int t0 = 0; t0 < 3; ++t0)
            for (int t1 = 0; t1 < 3; ++t1)
            for (int t2 = 0; t2 < 3; ++t2) {
                if (has_ne02 && t0 == 0 && t2 == 0) continue;
                int bm = (t0==1 ? 1 : 0) | (t1==1 ? 2 : 0) | (t2==1 ? 4 : 0);
                int mb = (t0==2 ? 1 : 0) | (t1==2 ? 2 : 0) | (t2==2 ? 4 : 0);
                int nm = (t0==0 ? 1 : 0) | (t1==0 ? 2 : 0) | (t2==0 ? 4 : 0);
                states.push_back({bm, mb, nm});
            }
            int S = (int)states.size();
            int min_in[3] = {0,0,0};
            for (int u = 0; u < 3; ++u)
                for (int v = 0; v < 3; ++v)
                    if ((M3s[mi][u] >> v) & 1) min_in[v]++;

            long long loc_hfail = 0, loc_dfail = 0, loc_dtotal = 0;
            int adj[10];
            adj[0] = (1 << 1);

            for (int s0 = 0; s0 < S; ++s0) {
                if (bin_in[0] + __builtin_popcount(states[s0].m_to_b) < 1) continue;
                for (int s1 = 0; s1 < S; ++s1) {
                    if (bin_in[1] + __builtin_popcount(states[s1].m_to_b) < 1) continue;
                    for (int s2 = 0; s2 < S; ++s2) {
                        if (bin_in[2] + __builtin_popcount(states[s2].m_to_b) < 1) continue;
                        for (int s3 = 0; s3 < S; ++s3) {
                            if (bin_in[3] + __builtin_popcount(states[s3].m_to_b) < 1) continue;
                            int bm0 = states[s0].b_to_m, bm1 = states[s1].b_to_m, bm2 = states[s2].b_to_m, bm3 = states[s3].b_to_m;
                            int in0 = min_in[0] + (bm0&1) + (bm1&1) + (bm2&1) + (bm3&1);
                            int in1 = min_in[1] + ((bm0>>1)&1) + ((bm1>>1)&1) + ((bm2>>1)&1) + ((bm3>>1)&1);
                            int in2 = min_in[2] + ((bm0>>2)&1) + ((bm1>>2)&1) + ((bm2>>2)&1) + ((bm3>>2)&1);
                            if (in0 < 1 || in1 < 1 || in2 < 1) continue;

                            // Required aM bits: if in_k == 1, MUST have a -> m_k!
                            int req_aM = (in0==1?1:0) | (in1==1?2:0) | (in2==1?4:0);
                            // Required aB bits: if bin_in[j] + popcount(mb_j) == 1, MUST have a -> b_j!
                            int req_aB = 0;
                            int mb_arr[4] = {states[s0].m_to_b, states[s1].m_to_b, states[s2].m_to_b, states[s3].m_to_b};
                            int nm_arr[4] = {states[s0].non_m, states[s1].non_m, states[s2].non_m, states[s3].non_m};
                            for (int j = 0; j < 4; ++j)
                                if (bin_in[j] + __builtin_popcount(mb_arr[j]) == 1) req_aB |= (1 << j);

                            adj[2] = (T4s[bi][0] << 2) | (bm0 << 6);
                            adj[3] = (T4s[bi][1] << 2) | (bm1 << 6);
                            adj[4] = (T4s[bi][2] << 2) | (bm2 << 6);
                            adj[5] = (T4s[bi][3] << 2) | (bm3 << 6);
                            adj[6] = 1 | (M3s[mi][0] << 6) | ((mb_arr[0]&1)<<2) | ((mb_arr[1]&1)<<3) | ((mb_arr[2]&1)<<4) | ((mb_arr[3]&1)<<5);
                            adj[7] = 1 | (M3s[mi][1] << 6) | (((mb_arr[0]>>1)&1)<<2) | (((mb_arr[1]>>1)&1)<<3) | (((mb_arr[2]>>1)&1)<<4) | (((mb_arr[3]>>1)&1)<<5);
                            adj[8] = 1 | (M3s[mi][2] << 6) | (((mb_arr[0]>>2)&1)<<2) | (((mb_arr[1]>>2)&1)<<3) | (((mb_arr[2]>>2)&1)<<4) | (((mb_arr[3]>>2)&1)<<5);

                            // Check H_tilde with aM = req_aM (minimum possible a->M arcs!)
                            // Wait: adding more a->M arcs only GROWS Q_0, so if req_aM passes, ALL aM >= req_aM pass!
                            adj[1] = (req_aM << 6);
                            h_total++;
                            int covs[64];
                            int cnt = get_qks_alpha2(9, adj, true, covs);
                            if (has_strong_p(9, covs, cnt)) {
                                h_sp++;
                                continue;
                            }
                            if (approx_wlqk(9, covs, cnt, 150) >= 0.499) {
                                h_lp++;
                                continue;
                            }
                            h_fail++;
                            loc_hfail++;

                            // Expand to ALL valid 9v realizations D for this (B, M^-) configuration!
                            // Try all 27 states of a <-> M^- consistent with req_aM and alpha <= 2
                            for (int am_t0=0;am_t0<3;++am_t0)
                            for (int am_t1=0;am_t1<3;++am_t1)
                            for (int am_t2=0;am_t2<3;++am_t2) {
                                if (has_ne02 && am_t0 == 0 && am_t2 == 0) continue; // {a, m0, m2} indep
                                int a_to_m = (am_t0==1?1:0)|(am_t1==1?2:0)|(am_t2==1?4:0);
                                if ((a_to_m & req_aM) != req_aM) continue;
                                int m_to_a = (am_t0==2?1:0)|(am_t1==2?2:0)|(am_t2==2?4:0);
                                int non_m_a = (am_t0==0?1:0)|(am_t1==0?2:0)|(am_t2==0?4:0);

                                // Quick check: if H_tilde with this a_to_m ALREADY passes Strong-P, skip!
                                if (a_to_m != req_aM) {
                                    adj[1] = (a_to_m << 6);
                                    int cnt2 = get_qks_alpha2(9, adj, true, covs);
                                    if (has_strong_p(9, covs, cnt2)) continue;
                                }

                                // Now loop over all 81 states of a <-> B
                                for (const auto& ab : ab_states) {
                                    if ((ab.a_to_b & req_aB) != req_aB) continue;
                                    // alpha(D) <= 2:
                                    // 1. B is a tournament, so at most 1 non-edge from a to B?
                                    //    Wait: {a, b1, b2} is NOT indep because b1-b2 is an edge!
                                    //    The ONLY 3-indep set involving a and B is {a, b, m} where {a,b}, {a,m}, {b,m} are all non-edges!
                                    bool bad_alpha = false;
                                    if (ab.non_b && non_m_a) {
                                        int nb = ab.non_b;
                                        while (nb) {
                                            int j = __builtin_ctz(nb);
                                            if (nm_arr[j] & non_m_a) { bad_alpha = true; break; }
                                            nb &= nb - 1;
                                        }
                                    }
                                    if (bad_alpha) continue;
                                    // Check delta^-(a) >= 2 (u* -> a gives 1, so need >= 1 from B u M^-!)
                                    if (__builtin_popcount(ab.b_to_a) + __builtin_popcount(m_to_a) < 1) continue;
                                    // Check delta^+(a) >= 1
                                    if (ab.a_to_b == 0 && a_to_m == 0) continue;

                                    // Build full 9v adj
                                    int dadj[10];
                                    dadj[0] = (1 << 1);
                                    dadj[1] = (ab.a_to_b << 2) | (a_to_m << 6);
                                    for (int j = 0; j < 4; ++j)
                                        dadj[2+j] = adj[2+j] | (((ab.b_to_a >> j) & 1) << 1);
                                    for (int k = 0; k < 3; ++k)
                                        dadj[6+k] = adj[6+k] | (((m_to_a >> k) & 1) << 1);

                                    // Check delta^+(b) >= 1 and delta^+(m) >= 1 (m->u* already gives >=1)
                                    bool sink = false;
                                    for (int j = 0; j < 4; ++j) if (dadj[2+j] == 0) { sink = true; break; }
                                    if (sink) continue;

                                    d_total++;
                                    loc_dtotal++;
                                    int dcovs[64];
                                    int dcnt = get_qks_alpha2(9, dadj, false, dcovs);
                                    if (has_strong_p(9, dcovs, dcnt)) {
                                        d_sp++;
                                    } else {
                                        double v = approx_wlqk(9, dcovs, dcnt, 200);
                                        if (v >= 0.499) {
                                            d_lp++;
                                        } else {
                                            d_fail++;
                                            loc_dfail++;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            std::cout << "  (4,1,3) " << bnames[bi] << " x " << mnames[mi]
                      << ": h_fail=" << loc_hfail << " d_checked=" << loc_dtotal << " d_fail=" << loc_dfail << "\n";
        }
    }
    std::cout << "TOTAL (4,1,3): h_total=" << h_total << " h_sp=" << h_sp << " h_lp=" << h_lp << " h_fail=" << h_fail
              << " | D_checked=" << d_total << " D_sp=" << d_sp << " D_lp=" << d_lp << " D_fail=" << d_fail << "\n";
}

int main() {
    test_H43_with_bdeg_and_full_D();
    return 0;
}
