#include <bits/stdc++.h>
using namespace std;

using u32 = uint32_t;

struct Digraph {
    int n;
    u32 out[32]{};
    u32 in[32]{};
    void clear(int N) { n = N; for (int i = 0; i < 32; ++i) out[i] = in[i] = 0; }
    inline void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    inline void rem_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    inline bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
};

// Fast QK enumerator: note that for Pair-Covering / Disjoint Pair-Covering,
// if we only want to know if a valid pair exists, we can enumerate all QKs (up to limit).
// Optimization: ONLY store MAXIMAL QKs? Wait:
// If Q1 <= Q1' are both QKs, then N^+[Q1] <= N^+[Q1'], so for Pair-Covering (non-disjoint),
// maximal QKs suffice!
// For DISJOINT Pair-Covering, a smaller Q1 might be disjoint from Q2 while Q1' intersects Q2!
// So for Disjoint Pair-Covering we need all QKs (or at least all pairs (Q1, Q2) where Q1 U Q2 doesn't matter).
struct QKEnum {
    const Digraph* D;
    u32 all_mask;
    u32 in2[32];
    vector<u32> qks, cov;
    int limit;

    void init(const Digraph& g, int lim = 100000) {
        D = &g;
        all_mask = (g.n == 32) ? ~0u : ((1u << g.n) - 1u);
        limit = lim;
        qks.clear(); cov.clear();
        for (int v = 0; v < g.n; ++v) {
            u32 m = (1u << v) | g.in[v];
            u32 t = g.in[v];
            while (t) { int u = __builtin_ctz(t); t &= t - 1; m |= g.in[u]; }
            in2[v] = m;
        }
        dfs(0, 0, 0, 0);
    }

    void dfs(u32 cur, u32 forb, u32 dom1, u32 dom2) {
        if ((int)qks.size() >= limit) return;
        if (dom2 == all_mask) {
            qks.push_back(cur);
            cov.push_back(dom1);
            u32 avail = all_mask & ~forb;
            while (avail) {
                int v = __builtin_ctz(avail);
                avail &= avail - 1;
                dfs(cur | (1u << v), forb | (1u << v) | D->out[v] | D->in[v],
                    dom1 | (1u << v) | D->out[v], all_mask);
                forb |= (1u << v);
                if ((int)qks.size() >= limit) return;
            }
            return;
        }
        u32 undom = all_mask & ~dom2;
        int best_cnt = 100;
        u32 best_cand = 0;
        u32 tmp = undom;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            u32 cand = in2[v] & ~forb;
            int cnt = __builtin_popcount(cand);
            if (cnt == 0) return;
            if (cnt < best_cnt) { best_cnt = cnt; best_cand = cand; if (cnt == 1) break; }
        }
        u32 c = best_cand;
        while (c) {
            int u = __builtin_ctz(c);
            c &= c - 1;
            u32 nforb = forb | (1u << u) | D->out[u] | D->in[u];
            u32 ndom1 = dom1 | (1u << u) | D->out[u];
            u32 ndom2 = dom2 | ndom1;
            u32 added = ndom1 & ~dom1;
            while (added) { int x = __builtin_ctz(added); added &= added - 1; ndom2 |= D->out[x]; }
            dfs(cur | (1u << u), nforb, ndom1, ndom2);
            forb |= (1u << u);
            if ((int)qks.size() >= limit) return;
        }
    }
};

struct Eval {
    int num_qks, disj_pairs, disj_cov, any_cov, max_disj_cov, max_any_cov;
    bool trunc;
};

Eval eval_graph(const Digraph& D, int lim = 8000, int pair_cap = 2000) {
    QKEnum qe;
    qe.init(D, lim);
    int m = (int)qe.qks.size();
    u32 all_mask = (1u << D.n) - 1u;
    Eval e{m, 0, 0, 0, -1, -1, m >= lim};
    int cm = min(m, pair_cap);
    for (int i = 0; i < cm; ++i) {
        u32 q1 = qe.qks[i], c1 = qe.cov[i];
        int pc1 = __builtin_popcount(c1);
        if (pc1 > e.max_any_cov) e.max_any_cov = pc1;
        if (c1 == all_mask) e.any_cov++;
        for (int j = i + 1; j < cm; ++j) {
            u32 c12 = c1 | qe.cov[j];
            int pc = __builtin_popcount(c12);
            if (pc > e.max_any_cov) e.max_any_cov = pc;
            if (c12 == all_mask) e.any_cov++;
            if ((q1 & qe.qks[j]) == 0) {
                e.disj_pairs++;
                if (pc > e.max_disj_cov) e.max_disj_cov = pc;
                if (c12 == all_mask) e.disj_cov++;
            }
        }
    }
    return e;
}

mt19937_64 rng(2026120402ULL);

void sa_undir(string name, int n, const vector<pair<int,int>>& E, int mode, bool req_sf, int trials, int steps) {
    int best_cnt = 1e9;
    int best_cov = n;
    for (int t = 0; t < trials; ++t) {
        Digraph D; D.clear(n);
        for (auto [u, v] : E) {
            if (rng() & 1) D.add_arc(u, v);
            else D.add_arc(v, u);
        }
        if (req_sf) {
            for (int v = 0; v < n; ++v) {
                if (D.in[v] == 0) {
                    for (auto [a, b] : E) {
                        if (a == v || b == v) {
                            int u = (a == v ? b : a);
                            D.rem_arc(v, u); D.add_arc(u, v);
                            break;
                        }
                    }
                }
            }
            if (!D.source_free()) continue;
        }
        auto sc = eval_graph(D, 4000, 1200);
        auto get_val = [&](const Eval& e) {
            int cov = (mode == 0 ? e.max_disj_cov : e.max_any_cov);
            int cnt = (mode == 0 ? e.disj_cov : e.any_cov);
            if (cov < n) return -1000.0 + cov;
            return log(1.0 + cnt);
        };
        double cur = get_val(sc);
        double temp = 1.0;
        for (int s = 0; s < steps; ++s) {
            auto [u, v] = E[rng() % E.size()];
            Digraph D2 = D;
            if (D2.has_arc(u, v)) { D2.rem_arc(u, v); D2.add_arc(v, u); }
            else { D2.rem_arc(v, u); D2.add_arc(u, v); }
            if (req_sf && !D2.source_free()) continue;
            auto sc2 = eval_graph(D2, 4000, 1200);
            int c2 = (mode == 0 ? sc2.disj_cov : sc2.any_cov);
            if (c2 == 0) {
                auto fsc = eval_graph(D2, 300000, 300000);
                int fc = (mode == 0 ? fsc.disj_cov : fsc.any_cov);
                if (fc == 0 && !fsc.trunc) {
                    cout << "!!! COUNTEREXAMPLE [" << name << "] n=" << n
                         << " num_qks=" << fsc.num_qks << " disj_pairs=" << fsc.disj_pairs
                         << " disj_cov=" << fsc.disj_cov << " any_cov=" << fsc.any_cov
                         << " max_disj_cov=" << fsc.max_disj_cov << "/" << n
                         << " max_any_cov=" << fsc.max_any_cov << "/" << n << "\n";
                    cout << "arcs=[";
                    bool f = true;
                    for (int a = 0; a < n; ++a)
                        for (int b = 0; b < n; ++b)
                            if (D2.has_arc(a, b)) { if (!f) cout << ","; f = false; cout << "(" << a << "," << b << ")"; }
                    cout << "]\n";
                    return;
                }
            }
            if (c2 < best_cnt) best_cnt = c2;
            double v2 = get_val(sc2);
            if (v2 <= cur || exp((cur - v2) / temp) > (double)(rng() % 10000) / 10000.0) {
                D = D2; cur = v2;
            }
            temp *= 0.995;
        }
    }
    cout << "[OK] " << name << " (n=" << n << ") min_valid_pairs=" << best_cnt << "\n";
}

int main() {
    // 1. C5 join C5 (10v, chi=6, alpha=2!)
    vector<pair<int,int>> c5c5;
    for (int i = 0; i < 5; ++i) {
        c5c5.push_back({i, (i+1)%5});
        c5c5.push_back({5+i, 5+(i+1)%5});
    }
    for (int i = 0; i < 5; ++i)
        for (int j = 0; j < 5; ++j)
            c5c5.push_back({i, 5+j});
    sa_undir("C5+C5 (chi=6, alpha=2) DisjPC", 10, c5c5, 0, true, 100, 800);
    sa_undir("C5+C5 (chi=6, alpha=2) ANY PC", 10, c5c5, 1, false, 100, 800);

    // 2. K_{2,2,2,2,2,2} (12v, chi=6, alpha=2!)
    vector<pair<int,int>> k26;
    for (int i = 0; i < 12; ++i)
        for (int j = i + 1; j < 12; ++j)
            if ((i % 6) != (j % 6)) k26.push_back({i, j});
    sa_undir("K_{2^6} (chi=6, alpha=2) DisjPC", 12, k26, 0, true, 100, 800);
    sa_undir("K_{2^6} (chi=6, alpha=2) ANY PC", 12, k26, 1, false, 100, 800);

    // 3. C7_bar + C7_bar? No, 14v chi=8. What about C7_bar + K2 (9v, chi=6, alpha=2!)
    vector<pair<int,int>> c7b_k2;
    for (int i = 0; i < 7; ++i)
        for (int j = i + 1; j < 7; ++j)
            if ((j - i) != 1 && (j - i) != 6) c7b_k2.push_back({i, j});
    c7b_k2.push_back({7, 8});
    for (int i = 0; i < 7; ++i) { c7b_k2.push_back({i, 7}); c7b_k2.push_back({i, 8}); }
    sa_undir("C7_bar+K2 (chi=6, alpha=2) DisjPC", 9, c7b_k2, 0, true, 100, 800);

    // 4. K_{2,2,2,2,1} (9v, chi=5, alpha=2!)
    vector<pair<int,int>> k22221;
    int col9[9] = {0,0,1,1,2,2,3,3,4};
    for (int i = 0; i < 9; ++i)
        for (int j = i + 1; j < 9; ++j)
            if (col9[i] != col9[j]) k22221.push_back({i, j});
    sa_undir("K_{2,2,2,2,1} (chi=5, alpha=2) DisjPC", 9, k22221, 0, true, 120, 800);

    // 5. Complement of C9 (9v, chi=5, alpha=2!)
    vector<pair<int,int>> c9b;
    for (int i = 0; i < 9; ++i)
        for (int j = i + 1; j < 9; ++j)
            if ((j - i) != 1 && (j - i) != 8) c9b.push_back({i, j});
    sa_undir("C9_bar (chi=5, alpha=2) DisjPC", 9, c9b, 0, true, 120, 800);

    // 6. Complement of C11 (11v, chi=6, alpha=2!)
    vector<pair<int,int>> c11b;
    for (int i = 0; i < 11; ++i)
        for (int j = i + 1; j < 11; ++j)
            if ((j - i) != 1 && (j - i) != 10) c11b.push_back({i, j});
    sa_undir("C11_bar (chi=6, alpha=2) DisjPC", 11, c11b, 0, true, 120, 800);

    // 7. K_7 minus a matching of size 1 (7v, chi=6, alpha=2!) -> wait, K_7 - e has chi=6!
    vector<pair<int,int>> k7me;
    for (int i = 0; i < 7; ++i)
        for (int j = i + 1; j < 7; ++j)
            if (!(i == 0 && j == 1)) k7me.push_back({i, j});
    sa_undir("K_7 - e (chi=6, alpha=2) DisjPC", 7, k7me, 0, true, 150, 800);
    sa_undir("K_7 - e (chi=6, alpha=2) ANY PC", 7, k7me, 1, false, 150, 800);

    return 0;
}
