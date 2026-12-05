#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <set>
#include <cstdint>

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

// Generate all non-isomorphic oriented digraphs on 4 vertices with alpha <= 2
std::vector<std::array<int, 4>> get_all_4_alpha2() {
    std::set<std::array<int, 4>> seen;
    std::vector<std::array<int, 4>> res;
    int pairs[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    int p3[7] = {1, 3, 9, 27, 81, 243, 729};
    for (int code = 0; code < 729; ++code) {
        std::array<int, 4> adj = {0,0,0,0};
        int x = code;
        for (int e = 0; e < 6; ++e) {
            int t = x % 3; x /= 3;
            int u = pairs[e][0], v = pairs[e][1];
            if (t == 1) adj[u] |= (1 << v);
            else if (t == 2) adj[v] |= (1 << u);
        }
        // Check alpha <= 2 (no 3-indep set)
        bool bad = false;
        for (int i = 0; i < 4 && !bad; ++i)
        for (int j = i+1; j < 4 && !bad; ++j)
        for (int k = j+1; k < 4 && !bad; ++k) {
            int m = (1<<i)|(1<<j)|(1<<k);
            if (((adj[i]&m)==0) && ((adj[j]&m)==0) && ((adj[k]&m)==0)) bad = true;
        }
        if (bad) continue;
        // Canonical form over 24 permutations
        int perm[4] = {0,1,2,3};
        std::array<int, 4> best = {99,99,99,99};
        do {
            std::array<int, 4> g = {0,0,0,0};
            for (int u = 0; u < 4; ++u)
                for (int v = 0; v < 4; ++v)
                    if ((adj[perm[u]] >> perm[v]) & 1) g[u] |= (1 << v);
            if (g < best) best = g;
        } while (std::next_permutation(perm, perm + 4));
        if (seen.insert(best).second) res.push_back(best);
    }
    return res;
}

void test_314() {
    std::array<int, 3> B3s[2] = {
        {(1<<1)|(1<<2), (1<<2), 0},   // T3
        {(1<<1), (1<<2), (1<<0)}      // C3
    };
    const char* bnames[2] = {"T3", "C3"};
    auto M4s = get_all_4_alpha2();
    std::cout << "Non-isomorphic 4-vertex alpha<=2 oriented digraphs: " << M4s.size() << "\n";

    // Precompute all 3^3 = 27 states for a <-> B (0: none, 1: a->b, 2: b->a)
    struct AState3 { int a_to_b; int b_to_a; int non_b; };
    std::vector<AState3> ab_states;
    for (int t0=0;t0<3;++t0) for (int t1=0;t1<3;++t1) for (int t2=0;t2<3;++t2) {
        ab_states.push_back({
            (t0==1?1:0)|(t1==1?2:0)|(t2==1?4:0),
            (t0==2?1:0)|(t1==2?2:0)|(t2==2?4:0),
            (t0==0?1:0)|(t1==0?2:0)|(t2==0?4:0)
        });
    }

    long long h_total = 0, h_sp = 0, h_fail = 0;
    long long d_total = 0, d_sp = 0, d_fail = 0;

    for (int bi = 0; bi < 2; ++bi) {
        int bin_in[3] = {0,0,0};
        for (int u = 0; u < 3; ++u)
            for (int v = 0; v < 3; ++v)
                if ((B3s[bi][u] >> v) & 1) bin_in[v]++;

        for (int mi = 0; mi < (int)M4s.size(); ++mi) {
            // Collect non-edges of M^-
            std::vector<int> ne_masks;
            for (int u = 0; u < 4; ++u)
                for (int v = u+1; v < 4; ++v)
                    if (!((M4s[mi][u]>>v)&1) && !((M4s[mi][v]>>u)&1))
                        ne_masks.push_back((1<<u)|(1<<v));

            // Valid 4-trit states for one vertex (either b in B or a) <-> M^-
            struct MState { int to_m; int m_to; int non_m; };
            std::vector<MState> states;
            for (int t0=0;t0<3;++t0) for (int t1=0;t1<3;++t1)
            for (int t2=0;t2<3;++t2) for (int t3=0;t3<3;++t3) {
                int nm = (t0==0?1:0)|(t1==0?2:0)|(t2==0?4:0)|(t3==0?8:0);
                bool bad = false;
                for (int nem : ne_masks) if ((nm & nem) == nem) { bad = true; break; }
                if (bad) continue;
                int tm = (t0==1?1:0)|(t1==1?2:0)|(t2==1?4:0)|(t3==1?8:0);
                int mt = (t0==2?1:0)|(t1==2?2:0)|(t2==2?4:0)|(t3==2?8:0);
                states.push_back({tm, mt, nm});
            }
            int S = (int)states.size();
            int min_in[4] = {0,0,0,0};
            for (int u = 0; u < 4; ++u)
                for (int v = 0; v < 4; ++v)
                    if ((M4s[mi][u] >> v) & 1) min_in[v]++;

            long long loc_hfail = 0, loc_dtotal = 0, loc_dfail = 0;
            int adj[10];
            adj[0] = (1 << 1);

            // Vertices: 0=u*, 1=a, 2..4=B, 5..8=M^-
            for (int s0 = 0; s0 < S; ++s0) {
                if (bin_in[0] + __builtin_popcount(states[s0].m_to) < 1) continue;
                for (int s1 = 0; s1 < S; ++s1) {
                    if (bin_in[1] + __builtin_popcount(states[s1].m_to) < 1) continue;
                    for (int s2 = 0; s2 < S; ++s2) {
                        if (bin_in[2] + __builtin_popcount(states[s2].m_to) < 1) continue;
                        int bm0 = states[s0].to_m, bm1 = states[s1].to_m, bm2 = states[s2].to_m;
                        int req_aM = 0;
                        bool ok_m = true;
                        for (int k = 0; k < 4; ++k) {
                            int ink = min_in[k] + ((bm0>>k)&1) + ((bm1>>k)&1) + ((bm2>>k)&1);
                            if (ink < 1) { ok_m = false; break; }
                            if (ink == 1) req_aM |= (1 << k);
                        }
                        if (!ok_m) continue;

                        int mb_arr[3] = {states[s0].m_to, states[s1].m_to, states[s2].m_to};
                        int nm_arr[3] = {states[s0].non_m, states[s1].non_m, states[s2].non_m};
                        int req_aB = 0;
                        for (int j = 0; j < 3; ++j)
                            if (bin_in[j] + __builtin_popcount(mb_arr[j]) == 1) req_aB |= (1 << j);

                        adj[2] = (B3s[bi][0] << 2) | (bm0 << 5);
                        adj[3] = (B3s[bi][1] << 2) | (bm1 << 5);
                        adj[4] = (B3s[bi][2] << 2) | (bm2 << 5);
                        for (int k = 0; k < 4; ++k) {
                            adj[5+k] = 1 | (M4s[mi][k] << 5)
                                     | (((mb_arr[0]>>k)&1)<<2) | (((mb_arr[1]>>k)&1)<<3) | (((mb_arr[2]>>k)&1)<<4);
                        }
                        adj[1] = (req_aM << 5);
                        h_total++;
                        int covs[64];
                        int cnt = get_qks_alpha2(9, adj, true, covs);
                        if (has_strong_p(9, covs, cnt)) {
                            h_sp++;
                            continue;
                        }
                        h_fail++;
                        loc_hfail++;

                        // Expand to ALL valid 9v realizations D
                        for (const auto& am : states) {
                            if ((am.to_m & req_aM) != req_aM) continue;
                            if (am.to_m != req_aM) {
                                adj[1] = (am.to_m << 5);
                                int cnt2 = get_qks_alpha2(9, adj, true, covs);
                                if (has_strong_p(9, covs, cnt2)) continue;
                            }
                            for (const auto& ab : ab_states) {
                                if ((ab.a_to_b & req_aB) != req_aB) continue;
                                bool bad_alpha = false;
                                if (ab.non_b && am.non_m) {
                                    int nb = ab.non_b;
                                    while (nb) {
                                        int j = __builtin_ctz(nb);
                                        if (nm_arr[j] & am.non_m) { bad_alpha = true; break; }
                                        nb &= nb - 1;
                                    }
                                }
                                if (bad_alpha) continue;
                                if (__builtin_popcount(ab.b_to_a) + __builtin_popcount(am.m_to) < 1) continue;
                                if (ab.a_to_b == 0 && am.to_m == 0) continue;

                                int dadj[10];
                                dadj[0] = (1 << 1);
                                dadj[1] = (ab.a_to_b << 2) | (am.to_m << 5);
                                for (int j = 0; j < 3; ++j)
                                    dadj[2+j] = adj[2+j] | (((ab.b_to_a >> j) & 1) << 1);
                                for (int k = 0; k < 4; ++k)
                                    dadj[5+k] = adj[5+k] | (((am.m_to >> k) & 1) << 1);

                                bool sink = false;
                                for (int j = 0; j < 3; ++j) if (dadj[2+j] == 0) { sink = true; break; }
                                if (sink) continue;

                                d_total++;
                                loc_dtotal++;
                                int dcovs[64];
                                int dcnt = get_qks_alpha2(9, dadj, false, dcovs);
                                if (has_strong_p(9, dcovs, dcnt)) {
                                    d_sp++;
                                } else {
                                    d_fail++;
                                    loc_dfail++;
                                }
                            }
                        }
                    }
                }
            }
            if (loc_hfail > 0) {
                std::cout << "  (3,1,4) " << bnames[bi] << " x M4[" << mi << "]: h_fail=" << loc_hfail
                          << " d_checked=" << loc_dtotal << " d_fail=" << loc_dfail << "\n";
            }
        }
    }
    std::cout << "TOTAL (3,1,4): h_total=" << h_total << " h_sp=" << h_sp << " h_fail=" << h_fail
              << " | D_checked=" << d_total << " D_sp=" << d_sp << " D_fail=" << d_fail << "\n";
}

int main() {
    test_314();
    return 0;
}
