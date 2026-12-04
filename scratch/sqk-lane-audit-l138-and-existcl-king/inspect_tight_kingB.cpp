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
        while (t) { int y = __builtin_ctzll(t); t &= t - 1; reach |= (adj[y] & M); }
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
        uint64_t vis = (1ULL << u), q = vis;
        while (q) {
            int x = __builtin_ctzll(q); q &= q - 1;
            uint64_t nxt = (adj[x] & M) & ~vis;
            vis |= nxt; q |= nxt;
        }
        if (vis == M) src |= (1ULL << u);
    }
    return src;
}

// Test whether ANY single vertex rule on S = SrcSCC(T[B]) or King(T[B]) survives:
// 1. max w(N^+[v]) over v in S
// 2. min w(N^+[v]) over v in S
// 3. max w(N^+[v]) over v in King(B)
// 4. min w(N^+[v]) over v in King(B)
// 5. max |N^+_S(v)| over v in S  (this is R_min_inB on S)
// 6. min |N^+_S(v)| over v in S
// 7. max |N^+_T(v)| over v in S
// 8. min |N^+_T(v)| over v in S
int main() {
    mt19937_64 rng(777142777ULL);
    int n = 14;
    // Try to break EACH of rules 1..8 individually with SA!
    vector<string> names = {
        "max_cov_S", "min_cov_S", "max_cov_KingB", "min_cov_KingB",
        "max_outS_S", "min_outS_S", "max_outT_S", "min_outT_S"
    };
    for (int rule = 0; rule < 8; ++rule) {
        bool broken = false;
        for (int r = 0; r < 30 && !broken; ++r) {
            uint64_t adj[64] = {};
            int64_t w[64] = {};
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (rng() & 1) adj[i] |= (1ULL << j);
                    else adj[j] |= (1ULL << i);
            for (int i = 0; i < 5; ++i) w[i] = 10 + (rng() % 15);
            for (int i = 5; i < n; ++i) w[i] = rng() % 5;

            auto eval_rule = [&]() -> pair<double, int> {
                int64_t W = 0; for (int i = 0; i < n; ++i) W += w[i];
                int64_t cov[64];
                uint64_t G = 0, B = 0;
                for (int i = 0; i < n; ++i) {
                    int64_t c = w[i]; uint64_t m = adj[i];
                    while (m) { int j = __builtin_ctzll(m); m &= m - 1; c += w[j]; }
                    cov[i] = c;
                    if (2 * c >= W) G |= (1ULL << i); else B |= (1ULL << i);
                }
                uint64_t srcB = compute_src_scc(adj, B);
                uint64_t kingB = compute_kings(adj, B);
                int src_sz = __builtin_popcountll(srcB);
                if (src_sz < 7) return {10.0 + (7 - src_sz), 1};
                uint64_t pool = (rule == 2 || rule == 3) ? kingB : srcB;
                // Find extremal vertex/vertices in pool
                int64_t best_val = (rule % 2 == 0) ? -1e18 : 1e18;
                uint64_t chosen = 0;
                uint64_t t = pool;
                while (t) {
                    int v = __builtin_ctzll(t); t &= t - 1;
                    int64_t val = 0;
                    if (rule == 0 || rule == 1 || rule == 2 || rule == 3) val = cov[v];
                    else if (rule == 4 || rule == 5) val = __builtin_popcountll(adj[v] & srcB);
                    else val = __builtin_popcountll(adj[v]);
                    bool better = (rule % 2 == 0) ? (val > best_val) : (val < best_val);
                    if (better) { best_val = val; chosen = (1ULL << v); }
                    else if (val == best_val) chosen |= (1ULL << v);
                }
                uint64_t all_mask = (1ULL << n) - 1ULL;
                int64_t best_lift = 0;
                int succ = 0;
                while (chosen) {
                    int v = __builtin_ctzll(chosen); chosen &= chosen - 1;
                    uint64_t Hv = all_mask & ~((1ULL << v) | adj[v]);
                    int64_t bl = 0;
                    if (Hv == 0) bl = cov[v];
                    else {
                        uint64_t Kv = compute_kings(adj, Hv);
                        while (Kv) { int u = __builtin_ctzll(Kv); Kv &= Kv - 1; bl = max(bl, cov[u]); }
                    }
                    if (bl > best_lift) best_lift = bl;
                    if (2 * bl >= W) succ++;
                }
                return {(double)best_lift / (double)W, succ};
            };

            auto [cur_sc, cur_succ] = eval_rule();
            for (int step = 0; step < 12000; ++step) {
                double T = 0.1 * pow(0.002 / 0.1, (double)step / 12000.0);
                if ((rng() % 10) < 7) {
                    int u = rng() % n, v = rng() % (n - 1); if (v >= u) v++;
                    adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
                    auto [ns, nsucc] = eval_rule();
                    if (ns <= cur_sc || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cur_sc - ns) / T)) {
                        cur_sc = ns; cur_succ = nsucc;
                    } else {
                        adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
                    }
                } else {
                    int u = rng() % n; int64_t ow = w[u];
                    int64_t nw = max<int64_t>(0, ow + (int64_t)(rng() % 9) - 4);
                    if (rng() % 5 == 0) nw = 0;
                    w[u] = nw;
                    if (accumulate(w, w + n, 0LL) == 0) { w[u] = ow; continue; }
                    auto [ns, nsucc] = eval_rule();
                    if (ns <= cur_sc || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cur_sc - ns) / T)) {
                        cur_sc = ns; cur_succ = nsucc;
                    } else {
                        w[u] = ow;
                    }
                }
                if (cur_succ == 0 && cur_sc < 0.5) {
                    cout << "Rule [" << names[rule] << "] BROKEN at n=" << n << " ratio=" << cur_sc << "\n";
                    broken = true;
                    break;
                }
            }
        }
        if (!broken) cout << "Rule [" << names[rule] << "] SURVIVED at n=" << n << "!\n";
    }
    return 0;
}
