#include <bits/stdc++.h>
using namespace std;

inline uint64_t compute_kings(const uint64_t* adj, uint64_t M) {
    uint64_t kings = 0;
    uint64_t tmp = M;
    while (tmp) {
        int u = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        uint64_t out1 = adj[u] & M;
        uint64_t reach = (1ULL << u) | out1;
        uint64_t t = out1;
        while (t) {
            int y = __builtin_ctzll(t);
            t &= t - 1;
            reach |= (adj[y] & M);
        }
        if ((reach & M) == M) kings |= (1ULL << u);
    }
    return kings;
}

inline uint64_t compute_src_scc(const uint64_t* adj, uint64_t M) {
    if (M == 0) return 0;
    uint64_t src = 0;
    uint64_t tmp = M;
    while (tmp) {
        int u = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        uint64_t vis = (1ULL << u);
        uint64_t q = vis;
        while (q) {
            int x = __builtin_ctzll(q);
            q &= q - 1;
            uint64_t nxt = (adj[x] & M) & ~vis;
            vis |= nxt;
            q |= nxt;
        }
        if (vis == M) src |= (1ULL << u);
    }
    return src;
}

void set_paley(uint64_t* adj, int offset, int p) {
    vector<bool> qr(p, false);
    for (int i = 1; i < p; ++i) qr[(i * i) % p] = true;
    for (int i = 0; i < p; ++i)
        for (int j = 0; j < p; ++j)
            if (i != j && qr[(j - i + p) % p])
                adj[offset + i] |= (1ULL << (offset + j));
}

// Evaluate when G = [0..gs-1], B = [gs..n-1] with w(G)=1, w(B)=0 (or arbitrary w).
// Count:
// - succ_G: number of v in G succeeding
// - succ_B: number of v in B succeeding
// - succ_kingB: number of v in King(T[B]) succeeding
// - total_unkilled_pairs_B: sum over v in B of |King(Hv) cap G|
struct Res2 {
    int succ_G, succ_B, succ_srcB, succ_kingB;
    int srcB_sz, kingB_sz;
    int unkilled_G_in_B; // sum over v in B of |King(Hv) cap G|
    int unkilled_G_in_kingB;
    int bad_B_cnt; // number of b in B that actually have cov(b) >= W/2 (constraint violation)
    int bad_G_cnt; // number of g in G that have cov(g) < W/2
};

Res2 eval2(int n, int gs, const uint64_t* adj, const int64_t* w) {
    Res2 r{};
    int64_t W = 0;
    for (int i = 0; i < n; ++i) W += w[i];
    uint64_t G = 0, B = 0;
    for (int i = 0; i < n; ++i) {
        int64_t c = w[i];
        uint64_t m = adj[i];
        while (m) { int j = __builtin_ctzll(m); m &= m - 1; c += w[j]; }
        if (2 * c >= W) {
            G |= (1ULL << i);
            if (i >= gs) r.bad_B_cnt++;
        } else {
            B |= (1ULL << i);
            if (i < gs) r.bad_G_cnt++;
        }
    }
    uint64_t all_mask = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    uint64_t srcB = compute_src_scc(adj, B);
    uint64_t kingB = compute_kings(adj, B);
    r.srcB_sz = __builtin_popcountll(srcB);
    r.kingB_sz = __builtin_popcountll(kingB);

    for (int v = 0; v < n; ++v) {
        uint64_t Hv = all_mask & ~((1ULL << v) | adj[v]);
        int gk = 0;
        if (Hv == 0) {
            gk = ((G >> v) & 1ULL) ? 1 : 0;
        } else {
            uint64_t Kv = compute_kings(adj, Hv);
            gk = __builtin_popcountll(Kv & G);
        }
        bool ok = (gk > 0);
        if ((G >> v) & 1ULL) {
            if (ok) r.succ_G++;
        } else {
            if (ok) r.succ_B++;
            r.unkilled_G_in_B += gk;
            if ((srcB >> v) & 1ULL) {
                if (ok) r.succ_srcB++;
            }
            if ((kingB >> v) & 1ULL) {
                if (ok) r.succ_kingB++;
                r.unkilled_G_in_kingB += gk;
            }
        }
    }
    return r;
}

int main() {
    mt19937_64 rng(987654321ULL);

    // Fix B to be a FIXED regular/all-kings tournament (P_7, P_11, or C_3[C_3]=9, or C_3[P_7]=21)
    // and G to be P_7, P_11, C_3, or general tournament!
    // Since B is FIXED with all vertices in SrcSCC(B) and King(B), SA cannot cheat by making B transitive!
    vector<tuple<string, int, int, int>> configs = {
        {"G=C3, B=P7 (wB=0)", 3, 7, 0},
        {"G=P7, B=P7 (wB=0)", 7, 7, 0},
        {"G=P7, B=P11 (wB=0)", 7, 11, 0},
        {"G=P7, B=P19 (wB=0)", 7, 19, 0},
        {"G=P11, B=P7 (wB=0)", 11, 7, 0},
        {"G=P11, B=P11 (wB=0)", 11, 11, 0},
        {"G=P11, B=P19 (wB=0)", 11, 19, 0},
        {"G=P7, B=P7 (wB free)", 7, 7, 1},
        {"G=P7, B=P11 (wB free)", 7, 11, 1},
        {"G=P11, B=P11 (wB free)", 11, 11, 1},
    };

    for (auto& [name, gs, bs, wmode] : configs) {
        int n = gs + bs;
        int min_succ_B = n, min_succ_G = n, min_succ_all = n;
        int min_unk_B = 1e9;
        for (int r = 0; r < 25; ++r) {
            uint64_t adj[64] = {};
            int64_t w[64] = {};
            set_paley(adj, 0, gs);
            set_paley(adj, gs, bs);
            if (wmode == 0) {
                for (int i = 0; i < gs; ++i) w[i] = 1;
                for (int i = gs; i < n; ++i) w[i] = 0;
            } else {
                for (int i = 0; i < gs; ++i) w[i] = 10;
                for (int i = gs; i < n; ++i) w[i] = 1 + (rng() % 3);
            }
            // Cross-arcs: each b beats (gs-1)/2 random g's
            for (int b = gs; b < n; ++b) {
                vector<int> perm(gs);
                iota(perm.begin(), perm.end(), 0);
                shuffle(perm.begin(), perm.end(), rng);
                int k = (gs - 1) / 2;
                for (int idx = 0; idx < gs; ++idx) {
                    int g = perm[idx];
                    if (idx < k) adj[b] |= (1ULL << g);
                    else adj[g] |= (1ULL << b);
                }
            }
            Res2 cur = eval2(n, gs, adj, w);
            auto sc = [&](const Res2& e) -> double {
                return 50.0 * (e.bad_B_cnt + e.bad_G_cnt) + 2.0 * e.succ_B + 0.5 * e.unkilled_G_in_B + 0.2 * e.succ_G;
            };
            double cur_sc = sc(cur);

            for (int step = 0; step < 20000; ++step) {
                double T = 2.0 * pow(0.02 / 2.0, (double)step / 20000.0);
                int mv = rng() % 10;
                if (mv < 8 || wmode == 0) {
                    // Flip or swap cross-arc(s)
                    int b = gs + (rng() % bs);
                    if (wmode == 0) {
                        // Swap one out-G and one in-G of b (keeps d^+_G(b) = (gs-1)/2)
                        vector<int> og, ig;
                        for (int g = 0; g < gs; ++g) {
                            if ((adj[b] >> g) & 1ULL) og.push_back(g);
                            else ig.push_back(g);
                        }
                        if (og.empty() || ig.empty()) continue;
                        int g1 = og[rng() % og.size()];
                        int g2 = ig[rng() % ig.size()];
                        adj[b] ^= (1ULL << g1) | (1ULL << g2);
                        adj[g1] ^= (1ULL << b);
                        adj[g2] ^= (1ULL << b);
                        Res2 nxt = eval2(n, gs, adj, w);
                        double nxt_sc = sc(nxt);
                        if (nxt_sc <= cur_sc || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cur_sc - nxt_sc) / T)) {
                            cur = nxt; cur_sc = nxt_sc;
                        } else {
                            adj[b] ^= (1ULL << g1) | (1ULL << g2);
                            adj[g1] ^= (1ULL << b);
                            adj[g2] ^= (1ULL << b);
                        }
                    } else {
                        int g = rng() % gs;
                        adj[b] ^= (1ULL << g);
                        adj[g] ^= (1ULL << b);
                        Res2 nxt = eval2(n, gs, adj, w);
                        double nxt_sc = sc(nxt);
                        if (nxt_sc <= cur_sc || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cur_sc - nxt_sc) / T)) {
                            cur = nxt; cur_sc = nxt_sc;
                        } else {
                            adj[b] ^= (1ULL << g);
                            adj[g] ^= (1ULL << b);
                        }
                    }
                } else {
                    int u = rng() % n;
                    int64_t ow = w[u];
                    int64_t nw = max<int64_t>(0, ow + (int64_t)(rng() % 7) - 3);
                    w[u] = nw;
                    if (accumulate(w, w + n, 0LL) == 0) { w[u] = ow; continue; }
                    Res2 nxt = eval2(n, gs, adj, w);
                    double nxt_sc = sc(nxt);
                    if (nxt_sc <= cur_sc || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cur_sc - nxt_sc) / T)) {
                        cur = nxt; cur_sc = nxt_sc;
                    } else {
                        w[u] = ow;
                    }
                }
                if (cur.bad_B_cnt == 0 && cur.bad_G_cnt == 0) {
                    if (cur.succ_B < min_succ_B) min_succ_B = cur.succ_B;
                    if (cur.succ_G < min_succ_G) min_succ_G = cur.succ_G;
                    if (cur.succ_B + cur.succ_G < min_succ_all) min_succ_all = cur.succ_B + cur.succ_G;
                    if (cur.unkilled_G_in_B < min_unk_B) min_unk_B = cur.unkilled_G_in_B;
                    if (cur.succ_B == 0) {
                        cout << "!!! FOUND ZERO-SUCC-B WITNESS on " << name << " (succ_G=" << cur.succ_G << ") !!!\n";
                        cout << "w=["; for(int i=0;i<n;i++) cout<<w[i]<<(i+1<n?",":""); cout<<"]\n";
                        cout << "adj=["; for(int i=0;i<n;i++) cout<<adj[i]<<"ULL"<<(i+1<n?",":""); cout<<"]\n";
                        return 0;
                    }
                }
            }
        }
        cout << name << ": min_succ_B=" << min_succ_B << "/" << bs
             << " (min_unk_G_in_B=" << min_unk_B << "), min_succ_G=" << min_succ_G << "/" << gs
             << ", min_succ_all=" << min_succ_all << "/" << n << "\n" << flush;
    }
    return 0;
}
