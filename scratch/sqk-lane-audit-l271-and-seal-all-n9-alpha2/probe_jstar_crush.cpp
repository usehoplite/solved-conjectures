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

// Sufficient check for t_WLQK >= 1/2 under w(heavy_mask) >= 1/2
static inline bool passes_heavy(int n, int heavy_mask, const int covs[64], int cnt) {
    int all_v = (1 << n) - 1;
    for (int i = 0; i < cnt; ++i)
        if ((covs[i] & heavy_mask) == heavy_mask) return true;
    for (int i = 0; i < cnt; ++i)
        for (int j = i + 1; j < cnt; ++j)
            if ((covs[i] | covs[j]) == all_v) return true;
    for (int i = 0; i < cnt; ++i)
    for (int j = i + 1; j < cnt; ++j) {
        int zero_ij = all_v ^ (covs[i] | covs[j]);
        if (zero_ij & heavy_mask) continue;
        int one_ij = covs[i] ^ covs[j];
        int need_k = zero_ij | (one_ij & heavy_mask);
        for (int k = j + 1; k < cnt; ++k)
            if ((covs[k] & need_k) == need_k) return true;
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

void test_314_jstar() {
    std::array<int, 3> C3 = {(1<<1), (1<<2), (1<<0)};
    auto M4s = get_all_4_alpha2();
    int ab_mask = (1<<1)|(1<<2)|(1<<3)|(1<<4);
    long long b1_tot=0, b1_fail=0, b2_tot=0, b2_fail=0;
    for (int mi = 0; mi < (int)M4s.size(); ++mi) {
        std::vector<int> ne_masks;
        for (int u=0;u<4;++u) for (int v=u+1;v<4;++v)
            if (!((M4s[mi][u]>>v)&1) && !((M4s[mi][v]>>u)&1)) ne_masks.push_back((1<<u)|(1<<v));
        struct MState { int tm, mt; };
        std::vector<MState> states, zero_states;
        for (int t0=0;t0<3;++t0) for (int t1=0;t1<3;++t1)
        for (int t2=0;t2<3;++t2) for (int t3=0;t3<3;++t3) {
            int nm=(t0==0?1:0)|(t1==0?2:0)|(t2==0?4:0)|(t3==0?8:0);
            bool bad=false;
            for (int nem : ne_masks) if ((nm & nem) == nem) { bad=true; break; }
            if (bad) continue;
            int tm=(t0==1?1:0)|(t1==1?2:0)|(t2==1?4:0)|(t3==1?8:0);
            int mt=(t0==2?1:0)|(t1==2?2:0)|(t2==2?4:0)|(t3==2?8:0);
            states.push_back({tm, mt});
            if (tm == 0) zero_states.push_back({tm, mt});
        }
        int S = (int)states.size(), Z = (int)zero_states.size();
        int min_in[4]={0,0,0,0};
        for (int u=0;u<4;++u) for (int v=0;v<4;++v) if ((M4s[mi][u]>>v)&1) min_in[v]++;
        int adj[10]; adj[0] = 2;

        // Branch 1: aM = 0000 => d^-_{B u M^-}(m) >= 2 for all m in M^-!
        for (int s0=0;s0<S;++s0)
        for (int s1=s0;s1<S;++s1)
        for (int s2=s0;s2<S;++s2) {
            int bm0=states[s0].tm, bm1=states[s1].tm, bm2=states[s2].tm;
            bool ok=true;
            for (int k=0;k<4;++k) {
                if (min_in[k] + ((bm0>>k)&1) + ((bm1>>k)&1) + ((bm2>>k)&1) < 2) { ok=false; break; }
            }
            if (!ok) continue;
            int mb0=states[s0].mt, mb1=states[s1].mt, mb2=states[s2].mt;
            adj[1]=0;
            adj[2]=(C3[0]<<2)|(bm0<<5);
            adj[3]=(C3[1]<<2)|(bm1<<5);
            adj[4]=(C3[2]<<2)|(bm2<<5);
            for (int k=0;k<4;++k)
                adj[5+k]=1|(M4s[mi][k]<<5)|(((mb0>>k)&1)<<2)|(((mb1>>k)&1)<<3)|(((mb2>>k)&1)<<4);
            b1_tot++;
            int covs[64];
            int cnt = get_qks_alpha2(9, adj, true, covs);
            if (!passes_heavy(9, ab_mask, covs, cnt)) b1_fail++;
        }

        // Branch 2: J* = {b0} (WLOG b0 = 0 by Aut(C3)!) => bm0 = 0, heavy = {a, b0, b1} = (1<<1)|(1<<2)|(1<<3)!
        // ALSO {u*, b0} MUST NOT be a QK of D => exists m0 in M^- with a -/-> m0 (so in[m0]>=2) AND b1 -/-> m0!
        int heavy_b0 = (1<<1)|(1<<2)|(1<<3);
        for (int z0=0;z0<Z;++z0)
        for (int s1=0;s1<S;++s1)
        for (int s2=0;s2<S;++s2) {
            int bm1=states[s1].tm, bm2=states[s2].tm;
            int req_aM=0; bool ok=true;
            bool has_m0 = false;
            for (int k=0;k<4;++k) {
                int ink = min_in[k] + ((bm1>>k)&1) + ((bm2>>k)&1);
                if (ink < 1) { ok=false; break; }
                if (ink == 1) req_aM |= (1<<k);
                else if (((bm1>>k)&1) == 0) has_m0 = true;
            }
            if (!ok || !has_m0) continue;
            int mb0=zero_states[z0].mt, mb1=states[s1].mt, mb2=states[s2].mt;
            adj[1]=(req_aM<<5);
            adj[2]=(C3[0]<<2);
            adj[3]=(C3[1]<<2)|(bm1<<5);
            adj[4]=(C3[2]<<2)|(bm2<<5);
            for (int k=0;k<4;++k)
                adj[5+k]=1|(M4s[mi][k]<<5)|(((mb0>>k)&1)<<2)|(((mb1>>k)&1)<<3)|(((mb2>>k)&1)<<4);
            b2_tot++;
            int covs[64];
            int cnt = get_qks_alpha2(9, adj, true, covs);
            if (!passes_heavy(9, heavy_b0, covs, cnt)) b2_fail++;
        }
    }
    std::cout << "(3,1,4) J*-BRANCHING:\n";
    std::cout << "  Branch 1 (aM=0000): tot=" << b1_tot << " fail=" << b1_fail << "\n";
    std::cout << "  Branch 2 (J*={b0}): tot=" << b2_tot << " fail=" << b2_fail << "\n";
}

void test_413_jstar() {
    std::array<int, 4> T4s[3] = {
        {(1<<1)|(1<<2)|(1<<3), (1<<2), (1<<3), (1<<1)}, // s->C3
        {(1<<1)|(1<<3), (1<<2)|(1<<3), (1<<0)|(1<<3), 0}, // C3->s
        {(1<<1)|(1<<3), (1<<2)|(1<<3), (1<<0), (1<<2)}  // ST4
    };
    std::array<int, 3> M3s[5] = {
        {(1<<1)|(1<<2), (1<<2), 0},
        {(1<<1), (1<<2), (1<<0)},
        {(1<<1), (1<<2), 0},
        {0, (1<<0)|(1<<2), 0},
        {(1<<1), 0, (1<<1)}
    };
    int ab_mask = (1<<1)|(1<<2)|(1<<3)|(1<<4)|(1<<5);
    long long b1_tot=0, b1_fail=0, b2_tot=0, b2_fail=0;
    for (int bi = 0; bi < 3; ++bi) {
        int bin_in[4]={0,0,0,0};
        for (int u=0;u<4;++u) for (int v=0;v<4;++v) if ((T4s[bi][u]>>v)&1) bin_in[v]++;
        for (int mi = 0; mi < 5; ++mi) {
            bool has_ne02 = (mi >= 2);
            struct BState { int bm, mb; };
            std::vector<BState> states, zero_states;
            for (int t0=0;t0<3;++t0) for (int t1=0;t1<3;++t1) for (int t2=0;t2<3;++t2) {
                if (has_ne02 && t0==0 && t2==0) continue;
                int bm=(t0==1?1:0)|(t1==1?2:0)|(t2==1?4:0);
                int mb=(t0==2?1:0)|(t1==2?2:0)|(t2==2?4:0);
                states.push_back({bm, mb});
                if (bm == 0) zero_states.push_back({bm, mb});
            }
            int S = (int)states.size(), Z = (int)zero_states.size();
            int min_in[3]={0,0,0};
            for (int u=0;u<3;++u) for (int v=0;v<3;++v) if ((M3s[mi][u]>>v)&1) min_in[v]++;
            int adj[10]; adj[0] = 2;

            // Branch 1: aM = 000 => d^-_{B u M^-}(m) >= 2
            for (int s0=0;s0<S;++s0) {
                if (bin_in[0]+__builtin_popcount(states[s0].mb)<1) continue;
                for (int s1=0;s1<S;++s1) {
                    if (bin_in[1]+__builtin_popcount(states[s1].mb)<1) continue;
                    if (bi==1 && s1<s0) continue;
                    for (int s2=0;s2<S;++s2) {
                        if (bin_in[2]+__builtin_popcount(states[s2].mb)<1) continue;
                        if (bi==1 && s2<s0) continue;
                        if (bi==0 && s2<s1) continue;
                        for (int s3=0;s3<S;++s3) {
                            if (bin_in[3]+__builtin_popcount(states[s3].mb)<1) continue;
                            if (bi==0 && s3<s1) continue;
                            int bm0=states[s0].bm, bm1=states[s1].bm, bm2=states[s2].bm, bm3=states[s3].bm;
                            int in0=min_in[0]+(bm0&1)+(bm1&1)+(bm2&1)+(bm3&1);
                            int in1=min_in[1]+((bm0>>1)&1)+((bm1>>1)&1)+((bm2>>1)&1)+((bm3>>1)&1);
                            int in2=min_in[2]+((bm0>>2)&1)+((bm1>>2)&1)+((bm2>>2)&1)+((bm3>>2)&1);
                            if (in0<2 || in1<2 || in2<2) continue;
                            int mb_arr[4]={states[s0].mb,states[s1].mb,states[s2].mb,states[s3].mb};
                            adj[1]=0;
                            adj[2]=(T4s[bi][0]<<2)|(bm0<<6);
                            adj[3]=(T4s[bi][1]<<2)|(bm1<<6);
                            adj[4]=(T4s[bi][2]<<2)|(bm2<<6);
                            adj[5]=(T4s[bi][3]<<2)|(bm3<<6);
                            adj[6]=1|(M3s[mi][0]<<6)|((mb_arr[0]&1)<<2)|((mb_arr[1]&1)<<3)|((mb_arr[2]&1)<<4)|((mb_arr[3]&1)<<5);
                            adj[7]=1|(M3s[mi][1]<<6)|(((mb_arr[0]>>1)&1)<<2)|(((mb_arr[1]>>1)&1)<<3)|(((mb_arr[2]>>1)&1)<<4)|(((mb_arr[3]>>1)&1)<<5);
                            adj[8]=1|(M3s[mi][2]<<6)|(((mb_arr[0]>>2)&1)<<2)|(((mb_arr[1]>>2)&1)<<3)|(((mb_arr[2]>>2)&1)<<4)|(((mb_arr[3]>>2)&1)<<5);
                            b1_tot++;
                            int covs[64];
                            int cnt = get_qks_alpha2(9, adj, true, covs);
                            if (!passes_heavy(9, ab_mask, covs, cnt)) b1_fail++;
                        }
                    }
                }
            }

            // Branch 2: J* = {b_idx} (up to Aut(B): for s->C3 b_idx in {0,1}; for C3->s b_idx in {0,3}; for ST4 b_idx in {0,1,2,3})
            std::vector<int> b_choices;
            if (bi == 0) b_choices = {0, 1};
            else if (bi == 1) b_choices = {0, 3};
            else b_choices = {0, 1, 2, 3};
            for (int b_idx : b_choices) {
                int heavy_b = (1<<1) | (1<<(2+b_idx)) | (T4s[bi][b_idx] << 2);
                int lo[4]={0,0,0,0}, hi[4]={S,S,S,S};
                hi[b_idx] = Z;
                for (int i0=0;i0<hi[0];++i0) {
                    BState st0 = (b_idx==0 ? zero_states[i0] : states[i0]);
                    if (bin_in[0]+__builtin_popcount(st0.mb)<1) continue;
                    for (int i1=0;i1<hi[1];++i1) {
                        BState st1 = (b_idx==1 ? zero_states[i1] : states[i1]);
                        if (bin_in[1]+__builtin_popcount(st1.mb)<1) continue;
                        for (int i2=0;i2<hi[2];++i2) {
                            BState st2 = (b_idx==2 ? zero_states[i2] : states[i2]);
                            if (bin_in[2]+__builtin_popcount(st2.mb)<1) continue;
                            for (int i3=0;i3<hi[3];++i3) {
                                BState st3 = (b_idx==3 ? zero_states[i3] : states[i3]);
                                if (bin_in[3]+__builtin_popcount(st3.mb)<1) continue;
                                int in0=min_in[0]+(st0.bm&1)+(st1.bm&1)+(st2.bm&1)+(st3.bm&1);
                                int in1=min_in[1]+((st0.bm>>1)&1)+((st1.bm>>1)&1)+((st2.bm>>1)&1)+((st3.bm>>1)&1);
                                int in2=min_in[2]+((st0.bm>>2)&1)+((st1.bm>>2)&1)+((st2.bm>>2)&1)+((st3.bm>>2)&1);
                                if (in0<1 || in1<1 || in2<1) continue;
                                int req_aM=(in0==1?1:0)|(in1==1?2:0)|(in2==1?4:0);
                                // {u*, b_idx} must NOT be a QK => exists m0 with req_aM[m0]==0 and no b' in N^+_B(b_idx) -> m0
                                int outB_bm = 0;
                                int bms[4] = {st0.bm, st1.bm, st2.bm, st3.bm};
                                for (int j=0;j<4;++j) if ((T4s[bi][b_idx]>>j)&1) outB_bm |= bms[j];
                                if (((req_aM | outB_bm) & 7) == 7) continue;
                                adj[1]=(req_aM<<6);
                                adj[2]=(T4s[bi][0]<<2)|(st0.bm<<6);
                                adj[3]=(T4s[bi][1]<<2)|(st1.bm<<6);
                                adj[4]=(T4s[bi][2]<<2)|(st2.bm<<6);
                                adj[5]=(T4s[bi][3]<<2)|(st3.bm<<6);
                                adj[6]=1|(M3s[mi][0]<<6)|((st0.mb&1)<<2)|((st1.mb&1)<<3)|((st2.mb&1)<<4)|((st3.mb&1)<<5);
                                adj[7]=1|(M3s[mi][1]<<6)|(((st0.mb>>1)&1)<<2)|(((st1.mb>>1)&1)<<3)|(((st2.mb>>1)&1)<<4)|(((st3.mb>>1)&1)<<5);
                                adj[8]=1|(M3s[mi][2]<<6)|(((st0.mb>>2)&1)<<2)|(((st1.mb>>2)&1)<<3)|(((st2.mb>>2)&1)<<4)|(((st3.mb>>2)&1)<<5);
                                b2_tot++;
                                int covs[64];
                                int cnt = get_qks_alpha2(9, adj, true, covs);
                                if (!passes_heavy(9, heavy_b, covs, cnt)) b2_fail++;
                            }
                        }
                    }
                }
            }
        }
    }
    std::cout << "(4,1,3) J*-BRANCHING:\n";
    std::cout << "  Branch 1 (aM=000): tot=" << b1_tot << " fail=" << b1_fail << "\n";
    std::cout << "  Branch 2 (J*={b0}): tot=" << b2_tot << " fail=" << b2_fail << "\n";
}

int main() {
    test_413_jstar();
    test_314_jstar();
    return 0;
}
