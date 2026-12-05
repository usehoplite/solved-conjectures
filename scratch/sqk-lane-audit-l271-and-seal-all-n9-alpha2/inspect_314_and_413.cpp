#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <set>
#include <cstdint>
#include <fstream>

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

// Check if there exist 3 QKs where every vertex is covered >= 2 times (gives t >= 2/3),
// or 4 QKs covered >= 2 times (t >= 1/2), or 5 QKs covered >= 3 times (t >= 3/5), etc.
static inline bool has_uniform_4_2(int n, const int covs[64], int cnt) {
    // Check if there exist 4 QKs (possibly with repetition) covering each vertex >= 2 times
    for (int i = 0; i < cnt; ++i)
    for (int j = i; j < cnt; ++j) {
        int both_ij = covs[i] & covs[j];
        int one_ij = covs[i] ^ covs[j];
        int zero_ij = ((1 << n) - 1) ^ (covs[i] | covs[j]);
        for (int k = j; k < cnt; ++k) {
            // need l to cover all of zero_ij AND (one_ij & ~covs[k])... wait:
            // zero_ij must be covered by BOTH k and l!
            if ((zero_ij & covs[k]) != zero_ij) continue;
            int need_l = zero_ij | (one_ij & ~covs[k]);
            for (int l = k; l < cnt; ++l) {
                if ((covs[l] & need_l) == need_l) return true;
            }
        }
    }
    return false;
}

std::vector<std::array<int, 4>> get_all_4_alpha2() {
    std::set<std::array<int, 4>> seen;
    std::vector<std::array<int, 4>> res;
    int pairs[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    for (int code = 0; code < 729; ++code) {
        std::array<int, 4> adj = {0,0,0,0};
        int x = code;
        for (int e = 0; e < 6; ++e) {
            int t = x % 3; x /= 3;
            int u = pairs[e][0], v = pairs[e][1];
            if (t == 1) adj[u] |= (1 << v);
            else if (t == 2) adj[v] |= (1 << u);
        }
        bool bad = false;
        for (int i = 0; i < 4 && !bad; ++i)
        for (int j = i+1; j < 4 && !bad; ++j)
        for (int k = j+1; k < 4 && !bad; ++k) {
            int m = (1<<i)|(1<<j)|(1<<k);
            if (((adj[i]&m)==0) && ((adj[j]&m)==0) && ((adj[k]&m)==0)) bad = true;
        }
        if (bad) continue;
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

void check_413_exact_sp() {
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
    long long h_total=0, h_sp=0, h_fail=0, d_total=0, d_sp=0, d_fail=0;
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
                            h_total++;
                            int covs[64];
                            int cnt = get_qks_alpha2(9, adj, true, covs);
                            if (has_strong_p(9, covs, cnt)) { h_sp++; continue; }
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
                                    if (has_strong_p(9, covs, cnt2)) continue;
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
                                    d_total++;
                                    int dcovs[64];
                                    int dcnt = get_qks_alpha2(9, dadj, false, dcovs);
                                    if (has_strong_p(9, dcovs, dcnt)) d_sp++;
                                    else d_fail++;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    std::cout << "EXACT (4,1,3) PURE-INT SP: h_total=" << h_total << " h_sp=" << h_sp << " h_fail=" << h_fail
              << " | D_checked=" << d_total << " D_sp=" << d_sp << " D_fail=" << d_fail << "\n";
}

void check_314_non_sp() {
    std::array<int, 3> B3s[2] = {
        {(1<<1)|(1<<2), (1<<2), 0},
        {(1<<1), (1<<2), (1<<0)}
    };
    auto M4s = get_all_4_alpha2();
    struct AState3 { int a_to_b; int b_to_a; int non_b; };
    std::vector<AState3> ab_states;
    for (int t0=0;t0<3;++t0) for (int t1=0;t1<3;++t1) for (int t2=0;t2<3;++t2) {
        ab_states.push_back({
            (t0==1?1:0)|(t1==1?2:0)|(t2==1?4:0),
            (t0==2?1:0)|(t1==2?2:0)|(t2==2?4:0),
            (t0==0?1:0)|(t1==0?2:0)|(t2==0?4:0)
        });
    }
    long long non_sp=0, pass_4_2=0, fail_4_2=0, is_sc_fail=0;
    std::ofstream fout("scratch/sqk-lane-audit-l271-and-seal-all-n9-alpha2/non_sp_314.txt");

    for (int bi=0; bi<2; ++bi) {
        int bin_in[3]={0,0,0};
        for (int u=0;u<3;++u) for (int v=0;v<3;++v) if ((B3s[bi][u]>>v)&1) bin_in[v]++;
        for (int mi=0; mi<(int)M4s.size(); ++mi) {
            std::vector<int> ne_masks;
            for (int u=0;u<4;++u) for (int v=u+1;v<4;++v)
                if (!((M4s[mi][u]>>v)&1) && !((M4s[mi][v]>>u)&1)) ne_masks.push_back((1<<u)|(1<<v));
            struct MState { int to_m; int m_to; int non_m; };
            std::vector<MState> states;
            for (int t0=0;t0<3;++t0) for (int t1=0;t1<3;++t1)
            for (int t2=0;t2<3;++t2) for (int t3=0;t3<3;++t3) {
                int nm=(t0==0?1:0)|(t1==0?2:0)|(t2==0?4:0)|(t3==0?8:0);
                bool bad=false;
                for (int nem : ne_masks) if ((nm & nem) == nem) { bad=true; break; }
                if (bad) continue;
                states.push_back({
                    (t0==1?1:0)|(t1==1?2:0)|(t2==1?4:0)|(t3==1?8:0),
                    (t0==2?1:0)|(t1==2?2:0)|(t2==2?4:0)|(t3==2?8:0),
                    nm
                });
            }
            int S = (int)states.size();
            int min_in[4]={0,0,0,0};
            for (int u=0;u<4;++u) for (int v=0;v<4;++v) if ((M4s[mi][u]>>v)&1) min_in[v]++;
            int adj[10]; adj[0]=(1<<1);
            for (int s0=0;s0<S;++s0) {
                if (bin_in[0]+__builtin_popcount(states[s0].m_to)<1) continue;
                for (int s1=0;s1<S;++s1) {
                    if (bin_in[1]+__builtin_popcount(states[s1].m_to)<1) continue;
                    for (int s2=0;s2<S;++s2) {
                        if (bin_in[2]+__builtin_popcount(states[s2].m_to)<1) continue;
                        int bm0=states[s0].to_m, bm1=states[s1].to_m, bm2=states[s2].to_m;
                        int req_aM=0; bool ok_m=true;
                        for (int k=0;k<4;++k) {
                            int ink=min_in[k]+((bm0>>k)&1)+((bm1>>k)&1)+((bm2>>k)&1);
                            if (ink<1){ok_m=false;break;}
                            if (ink==1) req_aM|=(1<<k);
                        }
                        if (!ok_m) continue;
                        int mb_arr[3]={states[s0].m_to,states[s1].m_to,states[s2].m_to};
                        int nm_arr[3]={states[s0].non_m,states[s1].non_m,states[s2].non_m};
                        int req_aB=0;
                        for (int j=0;j<3;++j) if (bin_in[j]+__builtin_popcount(mb_arr[j])==1) req_aB|=(1<<j);
                        adj[2]=(B3s[bi][0]<<2)|(bm0<<5);
                        adj[3]=(B3s[bi][1]<<2)|(bm1<<5);
                        adj[4]=(B3s[bi][2]<<2)|(bm2<<5);
                        for (int k=0;k<4;++k)
                            adj[5+k]=1|(M4s[mi][k]<<5)|(((mb_arr[0]>>k)&1)<<2)|(((mb_arr[1]>>k)&1)<<3)|(((mb_arr[2]>>k)&1)<<4);
                        adj[1]=(req_aM<<5);
                        int covs[64];
                        int cnt = get_qks_alpha2(9, adj, true, covs);
                        if (has_strong_p(9, covs, cnt)) continue;
                        for (const auto& am : states) {
                            if ((am.to_m & req_aM) != req_aM) continue;
                            if (am.to_m != req_aM) {
                                adj[1]=(am.to_m<<5);
                                int cnt2 = get_qks_alpha2(9, adj, true, covs);
                                if (has_strong_p(9, covs, cnt2)) continue;
                            }
                            for (const auto& ab : ab_states) {
                                if ((ab.a_to_b & req_aB) != req_aB) continue;
                                bool bad_alpha=false;
                                if (ab.non_b && am.non_m) {
                                    int nb=ab.non_b;
                                    while (nb) { int j=__builtin_ctz(nb); if (nm_arr[j]&am.non_m){bad_alpha=true;break;} nb&=nb-1; }
                                }
                                if (bad_alpha) continue;
                                if (__builtin_popcount(ab.b_to_a)+__builtin_popcount(am.m_to)<1) continue;
                                if (ab.a_to_b==0 && am.to_m==0) continue;
                                int dadj[10];
                                dadj[0]=(1<<1); dadj[1]=(ab.a_to_b<<2)|(am.to_m<<5);
                                for (int j=0;j<3;++j) dadj[2+j]=adj[2+j]|(((ab.b_to_a>>j)&1)<<1);
                                for (int k=0;k<4;++k) dadj[5+k]=adj[5+k]|(((am.m_to>>k)&1)<<1);
                                bool sink=false;
                                for (int j=0;j<3;++j) if (dadj[2+j]==0){sink=true;break;}
                                if (sink) continue;
                                int dcovs[64];
                                int dcnt = get_qks_alpha2(9, dadj, false, dcovs);
                                if (!has_strong_p(9, dcovs, dcnt)) {
                                    non_sp++;
                                    if (has_uniform_4_2(9, dcovs, dcnt)) {
                                        pass_4_2++;
                                    } else {
                                        fail_4_2++;
                                    }
                                    for (int u=0;u<9;++u) fout << dadj[u] << (u==8?'\n':' ');
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    std::cout << "EXACT (3,1,4) NON-SP: total=" << non_sp << " pass_4_2(t>=1/2)=" << pass_4_2 << " fail_4_2=" << fail_4_2 << "\n";
}

int main() {
    check_413_exact_sp();
    check_314_non_sp();
    return 0;
}
