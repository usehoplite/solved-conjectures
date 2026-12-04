#include <bits/stdc++.h>
using namespace std;

// Fast exact evaluation of Exist-CL, Source-SCC(T[B]), King(T[B]) on strict tournaments (n <= 64).
// adj[u] is uint64_t bitmask of N^+(u).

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

// Compute source SCC of tournament induced on mask M.
// In any tournament, the source SCC is the set of vertices reachable FROM NOTHING outside it,
// equivalently the set of vertices that can reach ALL of M (Wait: a vertex in the source SCC reaches all of M;
// and every vertex that reaches all of M is in the source SCC!).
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

struct Eval {
    int64_t W;
    int64_t best_exist;
    int64_t best_srcB;
    int64_t best_kingB;
    int G_sz, B_sz, srcB_sz, kingB_sz;
    int succ_exist, succ_srcB, succ_kingB;
    // Soft penalty for SA: sum over v in target of max(0, 2*best_lift(v) - W + 1)
    double energy_kingB;
    double energy_srcB;
    double energy_exist;
};

Eval evaluate(int n, const uint64_t* adj, const int64_t* w) {
    Eval res{};
    int64_t W = 0;
    for (int i = 0; i < n; ++i) W += w[i];
    res.W = W;
    int64_t cov[64];
    uint64_t G = 0, B = 0;
    for (int i = 0; i < n; ++i) {
        int64_t c = w[i];
        uint64_t m = adj[i];
        while (m) {
            int j = __builtin_ctzll(m);
            m &= m - 1;
            c += w[j];
        }
        cov[i] = c;
        if (2 * c >= W) G |= (1ULL << i);
        else B |= (1ULL << i);
    }
    res.G_sz = __builtin_popcountll(G);
    res.B_sz = __builtin_popcountll(B);
    uint64_t all_mask = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    uint64_t srcB = compute_src_scc(adj, B);
    uint64_t kingB = compute_kings(adj, B);
    res.srcB_sz = __builtin_popcountll(srcB);
    res.kingB_sz = __builtin_popcountll(kingB);

    res.best_exist = -1;
    res.best_srcB = -1;
    res.best_kingB = -1;
    res.succ_exist = res.succ_srcB = res.succ_kingB = 0;
    res.energy_exist = res.energy_srcB = res.energy_kingB = 0.0;

    for (int v = 0; v < n; ++v) {
        uint64_t Hv = all_mask & ~((1ULL << v) | adj[v]);
        int64_t bl = 0;
        if (Hv == 0) {
            bl = cov[v];
        } else {
            uint64_t Kv = compute_kings(adj, Hv);
            while (Kv) {
                int u = __builtin_ctzll(Kv);
                Kv &= Kv - 1;
                if (cov[u] > bl) bl = cov[u];
            }
        }
        bool ok = (2 * bl >= W);
        double ratio = (double)bl / (double)W;
        if (bl > res.best_exist) res.best_exist = bl;
        if (ok) res.succ_exist++;
        res.energy_exist += max(0.0, ratio - 0.499);

        if ((srcB >> v) & 1ULL) {
            if (bl > res.best_srcB) res.best_srcB = bl;
            if (ok) res.succ_srcB++;
            res.energy_srcB += max(0.0, ratio - 0.499);
        }
        if ((kingB >> v) & 1ULL) {
            if (bl > res.best_kingB) res.best_kingB = bl;
            if (ok) res.succ_kingB++;
            res.energy_kingB += max(0.0, ratio - 0.499);
        }
    }
    return res;
}

// Build Paley tournament P_p on vertices [offset, offset + p - 1]
void set_paley(uint64_t* adj, int offset, int p) {
    vector<bool> qr(p, false);
    for (int i = 1; i < p; ++i) qr[(i * i) % p] = true;
    for (int i = 0; i < p; ++i) {
        for (int j = 0; j < p; ++j) {
            if (i != j && qr[(j - i + p) % p]) {
                adj[offset + i] |= (1ULL << (offset + j));
            }
        }
    }
}

void print_witness(const string& tag, int n, const uint64_t* adj, const int64_t* w, const Eval& e) {
    cout << "=== FOUND WITNESS [" << tag << "] n=" << n << " W=" << e.W
         << " G=" << e.G_sz << " B=" << e.B_sz << " srcB=" << e.srcB_sz << " kingB=" << e.kingB_sz
         << " best_kingB=" << e.best_kingB << "/" << e.W
         << " best_srcB=" << e.best_srcB << "/" << e.W
         << " best_exist=" << e.best_exist << "/" << e.W << " ===\n";
    cout << "w = [";
    for (int i = 0; i < n; ++i) cout << w[i] << (i + 1 < n ? "," : "");
    cout << "]\nadj = [";
    for (int i = 0; i < n; ++i) cout << adj[i] << "ULL" << (i + 1 < n ? "," : "");
    cout << "]\n" << flush;
}

int main() {
    mt19937_64 rng(20261204142ULL);

    // Mode 1: Targeted SA trying to break King(T[B]) on general strict tournaments with arbitrary weights
    // Sizes: n = 10, 12, 14, 15, 16, 18, 20, 22, 24, 28
    vector<int> sizes = {10, 12, 14, 15, 16, 18, 20, 22, 24, 28};
    cout << "[Mode 1] General SA targeting King(T[B]) and Source-SCC(T[B])...\n";
    for (int n : sizes) {
        double global_best_kingB = 1.0;
        double global_best_srcB = 1.0;
        double global_best_exist = 1.0;
        int min_succ_kingB = n;
        int min_succ_srcB = n;
        int min_succ_exist = n;

        int restarts = (n <= 18 ? 25 : 12);
        int steps = (n <= 18 ? 12000 : 8000);

        for (int r = 0; r < restarts; ++r) {
            uint64_t adj[64] = {};
            int64_t w[64] = {};
            // Initialize: half of restarts use Paley/structured B + small G; half random
            if (r % 2 == 0 && n >= 10) {
                int g_sz = (r % 4 == 0) ? 3 : min(7, n - 7);
                int b_sz = n - g_sz;
                // Random tournament on G and B, biased G->B slightly? No, random
                for (int i = 0; i < n; ++i) {
                    for (int j = i + 1; j < n; ++j) {
                        if (rng() & 1) adj[i] |= (1ULL << j);
                        else adj[j] |= (1ULL << i);
                    }
                }
                if (b_sz >= 7) {
                    // Put P_7 on [g_sz, g_sz + 7)
                    for (int i = g_sz; i < g_sz + 7; ++i)
                        adj[i] &= ~(((1ULL << 7) - 1ULL) << g_sz);
                    set_paley(adj, g_sz, 7);
                }
                for (int i = 0; i < g_sz; ++i) w[i] = 10 + (rng() % 20);
                for (int i = g_sz; i < n; ++i) w[i] = (r % 3 == 0) ? 0 : (rng() % 5);
            } else {
                for (int i = 0; i < n; ++i) {
                    for (int j = i + 1; j < n; ++j) {
                        if (rng() & 1) adj[i] |= (1ULL << j);
                        else adj[j] |= (1ULL << i);
                    }
                    w[i] = (rng() % 3 == 0) ? 0 : (1 + (rng() % 20));
                }
            }
            if (accumulate(w, w + n, 0LL) == 0) w[0] = 1;

            Eval cur = evaluate(n, adj, w);
            auto score_fn = [&](const Eval& e) -> double {
                if (e.B_sz < 7 || e.srcB_sz < 7 || e.kingB_sz == 0) {
                    return 10.0 + (7 - min(7, e.srcB_sz)) * 2.0 + (e.B_sz == 0 ? 5.0 : 0.0);
                }
                // Minimize best_kingB/W and succ_kingB
                return (double)e.best_kingB / (double)e.W + 0.05 * e.succ_kingB + 0.01 * e.energy_kingB;
            };
            double cur_sc = score_fn(cur);

            for (int step = 0; step < steps; ++step) {
                double T = 0.15 * pow(0.002 / 0.15, (double)step / steps);
                int move_type = rng() % 10;
                if (move_type < 7) {
                    // Flip an arc
                    int u = rng() % n;
                    int v = rng() % (n - 1);
                    if (v >= u) v++;
                    adj[u] ^= (1ULL << v);
                    adj[v] ^= (1ULL << u);
                    Eval nxt = evaluate(n, adj, w);
                    double nxt_sc = score_fn(nxt);
                    if (nxt_sc < cur_sc || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cur_sc - nxt_sc) / T)) {
                        cur = nxt;
                        cur_sc = nxt_sc;
                    } else {
                        adj[u] ^= (1ULL << v);
                        adj[v] ^= (1ULL << u);
                    }
                } else {
                    // Modify a weight
                    int u = rng() % n;
                    int64_t old_w = w[u];
                    int64_t delta = (int64_t)(rng() % 11) - 5;
                    int64_t nw = max<int64_t>(0, old_w + delta);
                    if (rng() % 5 == 0) nw = 0;
                    w[u] = nw;
                    if (cur.W - old_w + nw == 0) { w[u] = old_w; continue; }
                    Eval nxt = evaluate(n, adj, w);
                    double nxt_sc = score_fn(nxt);
                    if (nxt_sc < cur_sc || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cur_sc - nxt_sc) / T)) {
                        cur = nxt;
                        cur_sc = nxt_sc;
                    } else {
                        w[u] = old_w;
                    }
                }

                if (cur.B_sz > 0 && cur.kingB_sz > 0) {
                    double rk = (double)cur.best_kingB / (double)cur.W;
                    double rs = (double)cur.best_srcB / (double)cur.W;
                    double re = (double)cur.best_exist / (double)cur.W;
                    if (rk < global_best_kingB) global_best_kingB = rk;
                    if (rs < global_best_srcB) global_best_srcB = rs;
                    if (re < global_best_exist) global_best_exist = re;
                    if (cur.succ_kingB < min_succ_kingB) min_succ_kingB = cur.succ_kingB;
                    if (cur.succ_srcB < min_succ_srcB) min_succ_srcB = cur.succ_srcB;
                    if (cur.succ_exist < min_succ_exist) min_succ_exist = cur.succ_exist;

                    if (2 * cur.best_kingB < cur.W) {
                        print_witness("King(T[B]) FAIL", n, adj, w, cur);
                        return 0;
                    }
                }
            }
        }
        cout << "n=" << n << ": best_kingB=" << fixed << setprecision(4) << global_best_kingB
             << " (min_succ=" << min_succ_kingB << "), best_srcB=" << global_best_srcB
             << " (min_succ=" << min_succ_srcB << "), best_exist=" << global_best_exist
             << " (min_succ=" << min_succ_exist << ")\n" << flush;
    }

    // Mode 2: Fixed G = P_7 or P_11 (w=1 on G, w=0 on B), B = P_7, P_11, or arbitrary (size 7..21)
    // Optimize ONLY the cross-arcs between G and B (and arcs inside B)!
    cout << "\n[Mode 2] Fixed w=1 on G, w=0 on B: G in {P_7, P_11}, B size 7..21...\n";
    vector<pair<int,int>> pairs = {{7,7}, {7,11}, {7,14}, {7,21}, {11,7}, {11,11}, {11,15}, {11,22}};
    for (auto [gs, bs] : pairs) {
        int n = gs + bs;
        int min_succ_kingB = n;
        int min_succ_srcB = n;
        int min_succ_exist = n;
        for (int r = 0; r < 20; ++r) {
            uint64_t adj[64] = {};
            int64_t w[64] = {};
            set_paley(adj, 0, gs);
            for (int i = 0; i < gs; ++i) w[i] = 1;
            // Inside B: either Paley or random
            if ((bs == 7 || bs == 11) && r % 2 == 0) {
                set_paley(adj, gs, bs);
            } else {
                for (int i = gs; i < n; ++i)
                    for (int j = i + 1; j < n; ++j)
                        if (rng() & 1) adj[i] |= (1ULL << j);
                        else adj[j] |= (1ULL << i);
            }
            // Cross-arcs: each b in B beats strictly < gs/2 vertices of G (say (gs-1)/2)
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

            Eval cur = evaluate(n, adj, w);
            auto sc_fn = [&](const Eval& e) -> double {
                if (e.B_sz < bs) return 100.0 + (bs - e.B_sz) * 10.0;
                return (double)e.succ_kingB + 0.1 * e.succ_srcB + 0.01 * e.succ_exist;
            };
            double cur_sc = sc_fn(cur);
            for (int step = 0; step < 15000; ++step) {
                double T = 1.5 * pow(0.02 / 1.5, (double)step / 15000.0);
                int move = rng() % 10;
                int u, v;
                if (move < 6) {
                    // Swap two cross-arcs of some b in B (preserves d^+_G(b) = (gs-1)/2 < gs/2!)
                    int b = gs + (rng() % bs);
                    uint64_t outG = adj[b] & ((1ULL << gs) - 1ULL);
                    uint64_t inG = ((1ULL << gs) - 1ULL) & ~outG;
                    if (!outG || !inG) continue;
                    // Pick random bit from outG and inG
                    vector<int> og, ig;
                    for (int g = 0; g < gs; ++g) {
                        if ((outG >> g) & 1ULL) og.push_back(g);
                        else ig.push_back(g);
                    }
                    int g1 = og[rng() % og.size()];
                    int g2 = ig[rng() % ig.size()];
                    adj[b] ^= (1ULL << g1) | (1ULL << g2);
                    adj[g1] ^= (1ULL << b);
                    adj[g2] ^= (1ULL << b);
                    Eval nxt = evaluate(n, adj, w);
                    double nxt_sc = sc_fn(nxt);
                    if (nxt_sc <= cur_sc || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cur_sc - nxt_sc) / T)) {
                        cur = nxt; cur_sc = nxt_sc;
                    } else {
                        adj[b] ^= (1ULL << g1) | (1ULL << g2);
                        adj[g1] ^= (1ULL << b);
                        adj[g2] ^= (1ULL << b);
                    }
                } else {
                    // Flip an arc inside B
                    u = gs + (rng() % bs);
                    v = gs + (rng() % (bs - 1));
                    if (v >= u) v++;
                    adj[u] ^= (1ULL << v);
                    adj[v] ^= (1ULL << u);
                    Eval nxt = evaluate(n, adj, w);
                    double nxt_sc = sc_fn(nxt);
                    if (nxt_sc <= cur_sc || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cur_sc - nxt_sc) / T)) {
                        cur = nxt; cur_sc = nxt_sc;
                    } else {
                        adj[u] ^= (1ULL << v);
                        adj[v] ^= (1ULL << u);
                    }
                }
                if (cur.B_sz == bs && cur.kingB_sz > 0) {
                    if (cur.succ_kingB < min_succ_kingB) min_succ_kingB = cur.succ_kingB;
                    if (cur.succ_srcB < min_succ_srcB) min_succ_srcB = cur.succ_srcB;
                    if (cur.succ_exist < min_succ_exist) min_succ_exist = cur.succ_exist;
                    if (cur.succ_kingB == 0) {
                        print_witness("Mode2 King(T[B]) FAIL", n, adj, w, cur);
                        return 0;
                    }
                }
            }
        }
        cout << "G=P_" << gs << ", |B|=" << bs << ": min_succ_kingB=" << min_succ_kingB
             << ", min_succ_srcB=" << min_succ_srcB << ", min_succ_exist=" << min_succ_exist << "\n" << flush;
    }
    return 0;
}
