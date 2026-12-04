#include <bits/stdc++.h>
using namespace std;

static const int MAXN = 14;
struct Digraph { int n; uint32_t out[MAXN], in[MAXN]; };

inline uint32_t out_mask(const Digraph& g, uint32_t s) {
    uint32_t r = 0; while (s) { int u = __builtin_ctz(s); s &= s-1; r |= g.out[u]; } return r;
}

void enum_qks(const Digraph& g, int idx, uint32_t cur, uint32_t forbid, vector<pair<uint32_t,uint32_t>>& qks) {
    if (idx == g.n) {
        if (cur == 0) return;
        uint32_t r1 = cur | out_mask(g, cur);
        uint32_t r2 = r1 | out_mask(g, r1 & ~cur);
        if (r2 == ((1u << g.n) - 1)) qks.push_back({cur, r1});
        return;
    }
    enum_qks(g, idx + 1, cur, forbid, qks);
    if (!((forbid >> idx) & 1))
        enum_qks(g, idx + 1, cur | (1u<<idx), forbid | g.out[idx] | g.in[idx] | (1u<<idx), qks);
}

pair<int,int> check_disj_and_P(const Digraph& g) {
    vector<pair<uint32_t,uint32_t>> qks;
    enum_qks(g, 0, 0, 0, qks);
    uint32_t full = (1u << g.n) - 1;
    int dp = 0, pp = 0;
    int m = qks.size();
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j)
            if ((qks[i].first & qks[j].first) == 0) {
                dp++;
                if ((qks[i].second | qks[j].second) == full) pp++;
            }
    return {dp, pp};
}

void print_g(const string& tag, const Digraph& g, pair<int,int> res) {
    cout << tag << " n=" << g.n << " disj=" << res.first << " P_pairs=" << res.second << " arcs=[";
    bool first = true;
    for (int i = 0; i < g.n; ++i)
        for (int j = 0; j < g.n; ++j)
            if ((g.out[i] >> j) & 1) { cout << (first ? "" : ",") << "(" << i << "," << j << ")"; first = false; }
    cout << "]\n";
}

int main() {
    mt19937_64 rng(202616799ULL);

    // 1. Test P(D) on Delta^+(D) <= 2 (source-free)
    {
        auto t0 = chrono::steady_clock::now();
        int best_p = 1e9, evals = 0;
        Digraph best_g{}; pair<int,int> best_r{1e9, 1e9};
        while (chrono::duration_cast<chrono::seconds>(chrono::steady_clock::now() - t0).count() < 7) {
            int n = 5 + (rng() % 8);
            Digraph g{}; g.n = n;
            for (int v = 0; v < n; ++v) { int u = (v+1)%n; g.out[v]|=1u<<u; g.in[u]|=1u<<v; }
            for (int v = 0; v < n; ++v) if (rng() % 2) {
                int u = rng() % n; if (u != v && !((g.out[v]>>u)&1)) { g.out[v]|=1u<<u; g.in[u]|=1u<<v; }
            }
            auto cur = check_disj_and_P(g); evals++;
            if (cur.second < best_p) { best_p = cur.second; best_g = g; best_r = cur; }
            if (best_p == 0) break;
            for (int step = 0; step < 400; ++step) {
                Digraph ng = g;
                int u = rng() % n, deg = __builtin_popcount(ng.out[u]), op = rng() % 3;
                if (op == 0 && deg < 2) {
                    int v = rng() % n; if (v==u || ((ng.out[u]>>v)&1)) continue;
                    ng.out[u]|=1u<<v; ng.in[v]|=1u<<u;
                } else if (op == 1 && deg > 0) {
                    int v1 = __builtin_ctz(ng.out[u]);
                    int rv = (deg==2 && (rng()&1)) ? __builtin_ctz(ng.out[u]^(1u<<v1)) : v1;
                    if (__builtin_popcount(ng.in[rv]) <= 1) continue;
                    ng.out[u]&=~(1u<<rv); ng.in[rv]&=~(1u<<u);
                } else if (deg > 0) {
                    int v1 = __builtin_ctz(ng.out[u]);
                    int rv = (deg==2 && (rng()&1)) ? __builtin_ctz(ng.out[u]^(1u<<v1)) : v1;
                    if (__builtin_popcount(ng.in[rv]) <= 1) continue;
                    int nv = rng() % n; if (nv==u || ((ng.out[u]>>nv)&1)) continue;
                    ng.out[u]&=~(1u<<rv); ng.in[rv]&=~(1u<<u);
                    ng.out[u]|=1u<<nv; ng.in[nv]|=1u<<u;
                }
                auto nxt = check_disj_and_P(ng); evals++;
                if (nxt.second <= cur.second || (rng() % 10 == 0 && nxt.second <= cur.second + 2)) {
                    g = ng; cur = nxt;
                    if (cur.second < best_p) { best_p = cur.second; best_g = g; best_r = cur; }
                    if (best_p == 0) break;
                }
            }
            if (best_p == 0) break;
        }
        cout << "[P on Delta^+<=2] evals=" << evals << " min_P=" << best_p << "\n";
        print_g("BEST_P_dplus2", best_g, best_r);
    }

    // 2. Test 2-disjoint-QKs and P(D) on 2-acyclic source-free digraphs!
    {
        auto t0 = chrono::steady_clock::now();
        int best_dp = 1e9, best_p = 1e9, evals = 0;
        Digraph best_dg{}, best_pg{}; pair<int,int> best_dr{1e9,1e9}, best_pr{1e9,1e9};
        while (chrono::duration_cast<chrono::seconds>(chrono::steady_clock::now() - t0).count() < 10) {
            int n = 6 + (rng() % 7); // 6..12
            int k = 2 + (rng() % (n - 3));
            // V1 = [0..k-1] acyclic (only i->j for i<j), V2 = [k..n-1] acyclic (only i->j for i<j), arbitrary cross arcs!
            Digraph g{}; g.n = n;
            int p_in = 20 + (rng() % 60), p_cross = 20 + (rng() % 60);
            for (int i = 0; i < k; ++i)
                for (int j = i + 1; j < k; ++j)
                    if ((int)(rng() % 100) < p_in) { g.out[i]|=1u<<j; g.in[j]|=1u<<i; }
            for (int i = k; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if ((int)(rng() % 100) < p_in) { g.out[i]|=1u<<j; g.in[j]|=1u<<i; }
            for (int i = 0; i < k; ++i)
                for (int j = k; j < n; ++j) {
                    if ((int)(rng() % 100) < p_cross) { g.out[i]|=1u<<j; g.in[j]|=1u<<i; }
                    if ((int)(rng() % 100) < p_cross) { g.out[j]|=1u<<i; g.in[i]|=1u<<j; }
                }
            bool sf = true;
            for (int v = 0; v < n; ++v) if (g.in[v] == 0) sf = false;
            if (!sf) continue;
            auto res = check_disj_and_P(g); evals++;
            if (res.first < best_dp) { best_dp = res.first; best_dg = g; best_dr = res; }
            if (res.second < best_p) { best_p = res.second; best_pg = g; best_pr = res; }
            if (best_dp == 0) break;
        }
        cout << "[2-acyclic SF] evals=" << evals << " min_disj=" << best_dp << " min_P=" << best_p << "\n";
        print_g("BEST_2acyc_disj", best_dg, best_dr);
        print_g("BEST_2acyc_P", best_pg, best_pr);
    }
    return 0;
}
