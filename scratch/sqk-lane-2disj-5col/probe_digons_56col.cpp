#include <bits/stdc++.h>
using namespace std;

using u32 = uint32_t;

struct Digraph {
    int n;
    u32 out[32]{}, in[32]{};
    void clear(int N) { n = N; for (int i = 0; i < 32; ++i) out[i] = in[i] = 0; }
    inline void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    inline void rem_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    inline bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
};

struct QKEnum {
    const Digraph* D;
    u32 all_mask, in2[32];
    vector<u32> qks, cov;
    int limit;
    void init(const Digraph& g, int lim = 50000) {
        D = &g; all_mask = (1u << g.n) - 1u; limit = lim;
        qks.clear(); cov.clear();
        for (int v = 0; v < g.n; ++v) {
            u32 m = (1u << v) | g.in[v], t = g.in[v];
            while (t) { int u = __builtin_ctz(t); t &= t - 1; m |= g.in[u]; }
            in2[v] = m;
        }
        dfs(0, 0, 0, 0);
    }
    void dfs(u32 cur, u32 forb, u32 dom1, u32 dom2) {
        if ((int)qks.size() >= limit) return;
        if (dom2 == all_mask) {
            qks.push_back(cur); cov.push_back(dom1);
            u32 avail = all_mask & ~forb;
            while (avail) {
                int v = __builtin_ctz(avail); avail &= avail - 1;
                dfs(cur | (1u << v), forb | (1u << v) | D->out[v] | D->in[v],
                    dom1 | (1u << v) | D->out[v], all_mask);
                forb |= (1u << v);
                if ((int)qks.size() >= limit) return;
            }
            return;
        }
        u32 undom = all_mask & ~dom2;
        int bd = 100; u32 bc = 0, tmp = undom;
        while (tmp) {
            int v = __builtin_ctz(tmp); tmp &= tmp - 1;
            u32 c = in2[v] & ~forb;
            int d = __builtin_popcount(c);
            if (d == 0) return;
            if (d < bd) { bd = d; bc = c; if (d == 1) break; }
        }
        while (bc) {
            int u = __builtin_ctz(bc); bc &= bc - 1;
            u32 nf = forb | (1u << u) | D->out[u] | D->in[u];
            u32 nd1 = dom1 | (1u << u) | D->out[u];
            u32 nd2 = dom2 | nd1, add = nd1 & ~dom1;
            while (add) { int x = __builtin_ctz(add); add &= add - 1; nd2 |= D->out[x]; }
            dfs(cur | (1u << u), nf, nd1, nd2);
            forb |= (1u << u);
            if ((int)qks.size() >= limit) return;
        }
    }
};

pair<int,int> eval_pairs(const Digraph& D, int lim = 10000) {
    QKEnum qe; qe.init(D, lim);
    int m = min((int)qe.qks.size(), 2000);
    u32 all = (1u << D.n) - 1u;
    int disj_cov = 0, any_cov = 0;
    for (int i = 0; i < m; ++i) {
        if (qe.cov[i] == all) any_cov++;
        for (int j = i + 1; j < m; ++j) {
            if ((qe.cov[i] | qe.cov[j]) == all) {
                any_cov++;
                if ((qe.qks[i] & qe.qks[j]) == 0) disj_cov++;
            }
        }
    }
    return {disj_cov, any_cov};
}

mt19937_64 rng(555666777ULL);

void sa_digon(string name, int n, const vector<pair<int,int>>& E, int trials, int steps) {
    int min_dc = 1e9, min_ac = 1e9;
    for (int t = 0; t < trials; ++t) {
        Digraph D; D.clear(n);
        for (auto [u, v] : E) {
            int r = rng() % 3;
            if (r == 0) D.add_arc(u, v);
            else if (r == 1) D.add_arc(v, u);
            else { D.add_arc(u, v); D.add_arc(v, u); }
        }
        if (!D.source_free()) continue;
        auto [dc, ac] = eval_pairs(D, 4000);
        double cur = log(1.0 + dc);
        double temp = 1.0;
        for (int s = 0; s < steps; ++s) {
            auto [u, v] = E[rng() % E.size()];
            Digraph D2 = D;
            int r = rng() % 4;
            D2.rem_arc(u, v); D2.rem_arc(v, u);
            if (r == 0) D2.add_arc(u, v);
            else if (r == 1) D2.add_arc(v, u);
            else if (r == 2) { D2.add_arc(u, v); D2.add_arc(v, u); }
            if (!D2.source_free()) continue;
            auto [dc2, ac2] = eval_pairs(D2, 4000);
            if (dc2 == 0) {
                auto [fdc, fac] = eval_pairs(D2, 100000);
                if (fdc == 0) {
                    cout << "!!! DIGON CE [" << name << "] disj_cov=" << fdc << " any_cov=" << fac << "\n";
                    return;
                }
            }
            if (dc2 < min_dc) min_dc = dc2;
            if (ac2 < min_ac) min_ac = ac2;
            double v2 = log(1.0 + dc2);
            if (v2 <= cur || exp((cur - v2) / temp) > (double)(rng() % 10000) / 10000.0) {
                D = D2; cur = v2;
            }
            temp *= 0.994;
        }
    }
    cout << "[OK] " << name << " (digons, n=" << n << ") min_disj_cov=" << min_dc << " min_any_cov=" << min_ac << "\n";
}

int main() {
    vector<pair<int,int>> k7me, c9b, k22221, c5c5;
    for (int i = 0; i < 7; ++i)
        for (int j = i + 1; j < 7; ++j)
            if (!(i == 0 && j == 1)) k7me.push_back({i, j});
    for (int i = 0; i < 9; ++i)
        for (int j = i + 1; j < 9; ++j)
            if ((j - i) != 1 && (j - i) != 8) c9b.push_back({i, j});
    int col9[9] = {0,0,1,1,2,2,3,3,4};
    for (int i = 0; i < 9; ++i)
        for (int j = i + 1; j < 9; ++j)
            if (col9[i] != col9[j]) k22221.push_back({i, j});
    for (int i = 0; i < 5; ++i) {
        c5c5.push_back({i, (i+1)%5});
        c5c5.push_back({5+i, 5+(i+1)%5});
    }
    for (int i = 0; i < 5; ++i)
        for (int j = 0; j < 5; ++j)
            c5c5.push_back({i, 5+j});

    sa_digon("K_7 - e (chi=6)", 7, k7me, 60, 500);
    sa_digon("C9_bar (chi=5)", 9, c9b, 60, 500);
    sa_digon("K_{2,2,2,2,1} (chi=5)", 9, k22221, 60, 500);
    sa_digon("C5+C5 (chi=6)", 10, c5c5, 60, 500);
    return 0;
}
