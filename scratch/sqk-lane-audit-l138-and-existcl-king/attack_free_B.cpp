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

int main() {
    mt19937_64 rng(20261204999ULL);

    // Precompute the 28 valid 3-subsets of P_7
    uint64_t adjP7[7] = {};
    set_paley(adjP7, 0, 7);
    uint64_t all7 = (1ULL << 7) - 1ULL;
    vector<uint64_t> valid7;
    for (int a = 0; a < 7; ++a)
        for (int b = a + 1; b < 7; ++b)
            for (int c = b + 1; c < 7; ++c) {
                uint64_t S = (1ULL << a) | (1ULL << b) | (1ULL << c);
                uint64_t Gv = all7 ^ S;
                bool has_src = false;
                for (int u = 0; u < 7; ++u)
                    if (((Gv >> u) & 1ULL) && ((adjP7[u] & Gv) == (Gv ^ (1ULL << u))))
                        has_src = true;
                if (!has_src) valid7.push_back(S);
            }
    cout << "Valid 3-subsets of P_7: " << valid7.size() << "\n";

    // For free tournament B of size m in {7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 21}
    // Enforce that B is strongly connected (srcB_sz == m) and minimize succ_B (and succ_kingB)!
    for (int bs : {7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 21}) {
        int gs = 7;
        int n = gs + bs;
        uint64_t Bmask = ((1ULL << bs) - 1ULL) << gs;
        uint64_t all_mask = (1ULL << n) - 1ULL;

        int min_succ_srcB = bs, min_succ_kingB = bs, min_succ_all = n;
        int best_src_sz = 0;

        for (int r = 0; r < 30; ++r) {
            uint64_t adj[64] = {};
            set_paley(adj, 0, gs);
            // Random tournament on B
            for (int i = gs; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (rng() & 1) adj[i] |= (1ULL << j);
                    else adj[j] |= (1ULL << i);
            // Assign each b in B a random valid 3-subset of P_7
            vector<int> label(n, 0);
            for (int b = gs; b < n; ++b) {
                label[b] = rng() % valid7.size();
                uint64_t S = valid7[label[b]];
                for (int g = 0; g < gs; ++g) {
                    if ((S >> g) & 1ULL) adj[b] |= (1ULL << g);
                    else adj[g] |= (1ULL << b);
                }
            }

            auto eval_state = [&]() {
                uint64_t srcB = compute_src_scc(adj, Bmask);
                uint64_t kingB = compute_kings(adj, Bmask);
                int src_sz = __builtin_popcountll(srcB);
                int king_sz = __builtin_popcountll(kingB);
                int succ_srcB = 0, succ_kingB = 0, succ_all = 0;
                int unk_srcB = 0;
                for (int v = 0; v < n; ++v) {
                    uint64_t Hv = all_mask & ~((1ULL << v) | adj[v]);
                    uint64_t Kv = compute_kings(adj, Hv);
                    int gk = __builtin_popcountll(Kv & all7);
                    if (gk > 0) succ_all++;
                    if ((srcB >> v) & 1ULL) {
                        if (gk > 0) succ_srcB++;
                        unk_srcB += gk;
                    }
                    if ((kingB >> v) & 1ULL) {
                        if (gk > 0) succ_kingB++;
                    }
                }
                return make_tuple(src_sz, king_sz, succ_srcB, succ_kingB, succ_all, unk_srcB);
            };

            auto cur = eval_state();
            auto sc = [&](const auto& t) -> double {
                auto [src_sz, king_sz, succ_srcB, succ_kingB, succ_all, unk_srcB] = t;
                // Require src_sz >= 7 (strongly connected core of size >= 7)
                double pen = (src_sz < 7) ? (100.0 + (7 - src_sz) * 20.0) : 0.0;
                return pen + 3.0 * succ_kingB + 2.0 * succ_srcB + 0.5 * unk_srcB + 0.05 * succ_all;
            };
            double cur_sc = sc(cur);

            for (int step = 0; step < 25000; ++step) {
                double T = 2.0 * pow(0.01 / 2.0, (double)step / 25000.0);
                if ((rng() % 10) < 5) {
                    // Change label of b in B to another valid 3-subset
                    int b = gs + (rng() % bs);
                    int old_l = label[b];
                    int new_l = rng() % valid7.size();
                    if (new_l == old_l) continue;
                    uint64_t oldS = valid7[old_l], newS = valid7[new_l];
                    uint64_t diff = oldS ^ newS;
                    adj[b] ^= diff;
                    for (int g = 0; g < gs; ++g)
                        if ((diff >> g) & 1ULL) adj[g] ^= (1ULL << b);
                    label[b] = new_l;
                    auto nxt = eval_state();
                    double nxt_sc = sc(nxt);
                    if (nxt_sc <= cur_sc || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cur_sc - nxt_sc) / T)) {
                        cur = nxt; cur_sc = nxt_sc;
                    } else {
                        adj[b] ^= diff;
                        for (int g = 0; g < gs; ++g)
                            if ((diff >> g) & 1ULL) adj[g] ^= (1ULL << b);
                        label[b] = old_l;
                    }
                } else {
                    // Flip an arc inside B
                    int u = gs + (rng() % bs);
                    int v = gs + (rng() % (bs - 1));
                    if (v >= u) v++;
                    adj[u] ^= (1ULL << v);
                    adj[v] ^= (1ULL << u);
                    auto nxt = eval_state();
                    double nxt_sc = sc(nxt);
                    if (nxt_sc <= cur_sc || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cur_sc - nxt_sc) / T)) {
                        cur = nxt; cur_sc = nxt_sc;
                    } else {
                        adj[u] ^= (1ULL << v);
                        adj[v] ^= (1ULL << u);
                    }
                }
                auto [src_sz, king_sz, succ_srcB, succ_kingB, succ_all, unk_srcB] = cur;
                if (src_sz >= 7) {
                    if (succ_kingB < min_succ_kingB) { min_succ_kingB = succ_kingB; best_src_sz = src_sz; }
                    if (succ_srcB < min_succ_srcB) min_succ_srcB = succ_srcB;
                    if (succ_all < min_succ_all) min_succ_all = succ_all;
                    if (succ_kingB == 0) {
                        cout << "!!! BREAKTHROUGH: King(T[B]) FAIL at bs=" << bs
                             << " src_sz=" << src_sz << " king_sz=" << king_sz
                             << " succ_srcB=" << succ_srcB << " succ_all=" << succ_all << " !!!\n";
                        cout << "adj = [";
                        for (int i = 0; i < n; ++i) cout << adj[i] << "ULL" << (i + 1 < n ? "," : "");
                        cout << "]\n" << flush;
                        return 0;
                    }
                }
            }
        }
        cout << "G=P_7, free |B|=" << bs << " (srcB>=7): min_succ_kingB=" << min_succ_kingB
             << ", min_succ_srcB=" << min_succ_srcB << ", min_succ_all=" << min_succ_all << "\n" << flush;
    }
    return 0;
}
