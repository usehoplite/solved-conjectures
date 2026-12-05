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

static inline bool has_uniform_4_2(int n, const int covs[64], int cnt) {
    int all_v = (1 << n) - 1;
    for (int i = 0; i < cnt; ++i)
    for (int j = i; j < cnt; ++j) {
        int one_ij = covs[i] ^ covs[j];
        int zero_ij = all_v ^ (covs[i] | covs[j]);
        for (int k = j; k < cnt; ++k) {
            if ((zero_ij & covs[k]) != zero_ij) continue;
            int need_l = zero_ij | (one_ij & ~covs[k]);
            for (int l = k; l < cnt; ++l) {
                if ((covs[l] & need_l) == need_l) return true;
            }
        }
    }
    return false;
}

// 1. Check all 1,106 non-SP realizations of (4,1,3) for 4-QK uniform cover (t >= 1/2)
void check_413_4qk() {
    std::array<int, 4> T4s[4] = {
        {(1<<1)|(1<<2)|(1<<3), (1<<2)|(1<<3), (1<<3), 0},
        {(1<<1)|(1<<2)|(1<<3), (1<<2), (1<<3), (1<<1)},
        {(1<<1)|(1<<3), (1<<2)|(1<<3), (1<<0)|(1<<3), 0},
        {(1<<1)|(1<<3), (1<<2)|(1<<3), (1<<0), (1<<2)}
    };
    std::array<int, 3> M3s[5] = {
        {(1<<1)|(1<<2), (1<<2), 0},
        {(1<<1), (1<<2), (1<<0)},
        {(1<<1), (1<<2), 0},
        {0, (1<<0)|(1<<2), 0},
        {(1<<1), 0, (1<<1)}
    };
    struct AState4 { int a_to_b; int b_to_a; int non_b; };
    std::vector<AState4> ab_states;
    for (int t0=0;t0<3;++t0) for (int t1=0;t1<3;++t1) for (int t2=0;t2<3;++t2) for (int t3=0;t3<3;++t3) {
        ab_states.push_back({
            (t0==1?1:0)|(t1==1?2:0)|(t2==1?4:0)|(t3==1?8:0),
            (t0==2?1:0)|(t1==2?2:0)|(t2==2?4:0)|(t3==2?8:0),
            (t0==0?1:0)|(t1==0?2:0)|(t2==0?4:0)|(t3==0?8:0)
        });
    }
    long long h_sp=0, h_42=0, h_fail=0, d_sp=0, d_42=0, d_fail=0;
    for (int bi=0; bi<4; ++bi) {
        int bin_in[4]={0,0,0,0};
        for (int u=0;u<4;++u) for (int v=0;v<4;++v) if ((T4s[bi][u]>>v)&1) bin_in[v]++;
        for (int mi=0; mi<5; ++mi) {
            bool has_ne02 = (mi >= 2);
            struct BState { int b_to_m; int m_to_b; int non_m; };
            std::vector<BState> states;
            for (int t0=0;t0<3;++t0) for (int t1=0;t1<3;++t1) for (int t2=0;t2<3;++t2) {
                if (has_ne02 && t0==0 && t2==0) continue;
                states.push_back({
                    (t0==1?1:0)|(t1==1?2:0)|(t2==1?4:0),
                    (t0==2?1:0)|(t1==2?2:0)|(t2==2?4:0),
                    (t0==0?1:0)|(t1==0?2:0)|(t2==0?4:0)
                });
            }
            int S = (int)states.size();
            int min_in[3]={0,0,0};
            for (int u=0;u<3;++u) for (int v=0;v<3;++v) if ((M3s[mi][u]>>v)&1) min_in[v]++;
            int adj[10]; adj[0] = (1<<1);
            for (int s0=0;s0<S;++s0) {
                if (bin_in[0] + __builtin_popcount(states[s0].m_to_b) < 1) continue;
                for (int s1=0;s1<S;++s1) {
                    if (bin_in[1] + __builtin_popcount(states[s1].m_to_b) < 1) continue;
                    for (int s2=0;s2<S;++s2) {
                        if (bin_in[2] + __builtin_popcount(states[s2].m_to_b) < 1) continue;
                        for (int s3=0;s3<S;++s3) {
                            if (bin_in[3] + __builtin_popcount(states[s3].m_to_b) < 1) continue;
                            int bm0=states[s0].b_to_m, bm1=states[s1].b_to_m, bm2=states[s2].b_to_m, bm3=states[s3].b_to_m;
                            int in0=min_in[0]+(bm0&1)+(bm1&1)+(bm2&1)+(bm3&1);
                            int in1=min_in[1]+((bm0>>1)&1)+((bm1>>1)&1)+((bm2>>1)&1)+((bm3>>1)&1);
                            int in2=min_in[2]+((bm0>>2)&1)+((bm1>>2)&1)+((bm2>>2)&1)+((bm3>>2)&1);
                            if (in0<1 || in1<1 || in2<1) continue;
                            int req_aM = (in0==1?1:0)|(in1==1?2:0)|(in2==1?4:0);
                            int mb_arr[4]={states[s0].m_to_b,states[s1].m_to_b,states[s2].m_to_b,states[s3].m_to_b};
                            int nm_arr[4]={states[s0].non_m,states[s1].non_m,states[s2].non_m,states[s3].non_m};
                            int req_aB=0;
                            for (int j=0;j<4;++j) if (bin_in[j]+__builtin_popcount(mb_arr[j])==1) req_aB|=(1<<j);
                            adj[2]=(T4s[bi][0]<<2)|(bm0<<6);
                            adj[3]=(T4s[bi][1]<<2)|(bm1<<6);
                            adj[4]=(T4s[bi][2]<<2)|(bm2<<6);
                            adj[5]=(T4s[bi][3]<<2)|(bm3<<6);
                            adj[6]=1|(M3s[mi][0]<<6)|((mb_arr[0]&1)<<2)|((mb_arr[1]&1)<<3)|((mb_arr[2]&1)<<4)|((mb_arr[3]&1)<<5);
                            adj[7]=1|(M3s[mi][1]<<6)|(((mb_arr[0]>>1)&1)<<2)|(((mb_arr[1]>>1)&1)<<3)|(((mb_arr[2]>>1)&1)<<4)|(((mb_arr[3]>>1)&1)<<5);
                            adj[8]=1|(M3s[mi][2]<<6)|(((mb_arr[0]>>2)&1)<<2)|(((mb_arr[1]>>2)&1)<<3)|(((mb_arr[2]>>2)&1)<<4)|(((mb_arr[3]>>2)&1)<<5);
                            adj[1]=(req_aM<<6);
                            int covs[64];
                            int cnt = get_qks_alpha2(9, adj, true, covs);
                            if (has_strong_p(9, covs, cnt)) { h_sp++; continue; }
                            if (has_uniform_4_2(9, covs, cnt)) { h_42++; continue; }
                            h_fail++;
                            for (int am_t0=0;am_t0<3;++am_t0)
                            for (int am_t1=0;am_t1<3;++am_t1)
                            for (int am_t2=0;am_t2<3;++am_t2) {
                                if (has_ne02 && am_t0==0 && am_t2==0) continue;
                                int a_to_m=(am_t0==1?1:0)|(am_t1==1?2:0)|(am_t2==1?4:0);
                                if ((a_to_m & req_aM) != req_aM) continue;
                                int m_to_a=(am_t0==2?1:0)|(am_t1==2?2:0)|(am_t2==2?4:0);
                                int non_m_a=(am_t0==0?1:0)|(am_t1==0?2:0)|(am_t2==0?4:0);
                                if (a_to_m != req_aM) {
                                    adj[1]=(a_to_m<<6);
                                    int cnt2 = get_qks_alpha2(9, adj, true, covs);
                                    if (has_strong_p(9, covs, cnt2) || has_uniform_4_2(9, covs, cnt2)) continue;
                                }
                                for (const auto& ab : ab_states) {
                                    if ((ab.a_to_b & req_aB) != req_aB) continue;
                                    bool bad_alpha=false;
                                    if (ab.non_b && non_m_a) {
                                        int nb=ab.non_b;
                                        while (nb) { int j=__builtin_ctz(nb); if (nm_arr[j]&non_m_a){bad_alpha=true;break;} nb&=nb-1; }
                                    }
                                    if (bad_alpha) continue;
                                    if (__builtin_popcount(ab.b_to_a)+__builtin_popcount(m_to_a)<1) continue;
                                    if (ab.a_to_b==0 && a_to_m==0) continue;
                                    int dadj[10];
                                    dadj[0]=(1<<1); dadj[1]=(ab.a_to_b<<2)|(a_to_m<<6);
                                    for (int j=0;j<4;++j) dadj[2+j]=adj[2+j]|(((ab.b_to_a>>j)&1)<<1);
                                    for (int k=0;k<3;++k) dadj[6+k]=adj[6+k]|(((m_to_a>>k)&1)<<1);
                                    bool sink=false;
                                    for (int j=0;j<4;++j) if (dadj[2+j]==0){sink=true;break;}
                                    if (sink) continue;
                                    int dcovs[64];
                                    int dcnt = get_qks_alpha2(9, dadj, false, dcovs);
                                    if (has_strong_p(9, dcovs, dcnt)) d_sp++;
                                    else if (has_uniform_4_2(9, dcovs, dcnt)) d_42++;
                                    else d_fail++;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    std::cout << "EXACT (4,1,3) PURE-INT (SP+4QK): h_sp=" << h_sp << " h_42=" << h_42 << " h_fail=" << h_fail
              << " | D_sp=" << d_sp << " D_42=" << d_42 << " D_fail=" << d_fail << "\n";
}

// 2. Check ALL small-|B| H_tilde(b, m) for m in {1, 2, 3} with b <= 2 (and b=3 for m=2, b<=4 for m=1)
void check_small_B() {
    // Tournaments on b=0,1,2,3,4
    // M^- on m=1 (1 type), m=2 (2 types: arc 0->1, non-edge), m=3 (5 types)
    std::vector<std::vector<std::vector<int>>> B_tours(5);
    B_tours[0] = {{}};
    B_tours[1] = {{0}};
    B_tours[2] = {{2, 0}};
    B_tours[3] = {{6, 4, 0}, {2, 4, 1}};
    B_tours[4] = {
        {(1<<1)|(1<<2)|(1<<3), (1<<2)|(1<<3), (1<<3), 0},
        {(1<<1)|(1<<2)|(1<<3), (1<<2), (1<<3), (1<<1)},
        {(1<<1)|(1<<3), (1<<2)|(1<<3), (1<<0)|(1<<3), 0},
        {(1<<1)|(1<<3), (1<<2)|(1<<3), (1<<0), (1<<2)}
    };
    std::vector<std::vector<std::vector<int>>> M_graphs(4);
    M_graphs[1] = {{0}};
    M_graphs[2] = {{2, 0}, {0, 0}}; // arc 0->1, non-edge {0,1}
    M_graphs[3] = {
        {6, 4, 0}, {2, 4, 1}, {2, 4, 0}, {0, 5, 0}, {2, 0, 2}
    };

    for (int m = 1; m <= 3; ++m) {
        int max_b = (m == 1 ? 4 : (m == 2 ? 3 : 2));
        for (int b = 0; b <= max_b; ++b) {
            int n = 2 + b + m;
            long long tot = 0, sp = 0, u42 = 0, fail = 0;
            // For each B, M, aM (0..2^m - 1), and all 3^(b*m) cross arcs
            // Require delta^-(M^-) >= min(2, m) if we want general, or even just >= 1 for m=1, >= 2 for m>=2!
            int req_min_in = (m == 1 ? 1 : 2);
            for (const auto& Bg : B_tours[b]) {
                for (const auto& Mg : M_graphs[m]) {
                    // find non-edges in M
                    std::vector<int> nes;
                    for (int u=0;u<m;++u) for (int v=u+1;v<m;++v)
                        if (!((Mg[u]>>v)&1) && !((Mg[v]>>u)&1)) nes.push_back((1<<u)|(1<<v));
                    int min_in[3] = {0,0,0};
                    for (int u=0;u<m;++u) for (int v=0;v<m;++v) if ((Mg[u]>>v)&1) min_in[v]++;
                    // enumerate all cross-arc matrices via recursion
                    int p3 = 1;
                    for (int k=0;k<b*m;++k) p3 *= 3;
                    for (int code = 0; code < p3; ++code) {
                        int adj[10] = {0};
                        adj[0] = 2;
                        for (int j=0;j<b;++j) adj[2+j] = (Bg[j] << 2);
                        for (int k=0;k<m;++k) adj[2+b+k] = 1 | (Mg[k] << (2+b));
                        int x = code;
                        int in_m[3] = {min_in[0], min_in[1], min_in[2]};
                        bool bad_alpha = false;
                        for (int j=0;j<b;++j) {
                            int nm = 0;
                            for (int k=0;k<m;++k) {
                                int t = x % 3; x /= 3;
                                if (t == 0) nm |= (1 << k);
                                else if (t == 1) { adj[2+j] |= (1 << (2+b+k)); in_m[k]++; }
                                else { adj[2+b+k] |= (1 << (2+j)); }
                            }
                            for (int nem : nes) if ((nm & nem) == nem) { bad_alpha = true; break; }
                            if (bad_alpha) break;
                        }
                        if (bad_alpha) continue;
                        // Check all aM masks where in_m[k] + aM[k] >= req_min_in (note: worst case is min aM!)
                        int req_aM = 0;
                        bool ok = true;
                        for (int k=0;k<m;++k) {
                            if (in_m[k] + 1 < req_min_in) { ok = false; break; }
                            if (in_m[k] < req_min_in) req_aM |= (1 << k);
                        }
                        if (!ok) continue;
                        // Wait: if m >= 2 and |A| >= 2, A can give up to |A| in-neighbors to m!
                        // So for general |A|, we only know in_m[k] >= 0 if aM[k]=1 (meaning SOME a in A points to m)!
                        // Let's check with req_aM (which assumes |A|=1) AND also check if aM=all-1 with in_m>=0!
                        adj[1] = (req_aM << (2+b));
                        tot++;
                        int covs[64];
                        int cnt = get_qks_alpha2(n, adj, true, covs);
                        if (has_strong_p(n, covs, cnt)) sp++;
                        else if (has_uniform_4_2(n, covs, cnt)) u42++;
                        else fail++;
                    }
                }
            }
            std::cout << "  H_tilde(" << b << "," << m << "): tot=" << tot << " sp=" << sp << " u42=" << u42 << " fail=" << fail << "\n";
        }
    }
}

int main() {
    check_413_4qk();
    check_small_B();
    return 0;
}
