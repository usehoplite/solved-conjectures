#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <random>
#include <vector>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[20], in[20];
    Digraph(int n_ = 0) : n(n_) { for (int i = 0; i < 20; ++i) out[i] = in[i] = 0; }
    inline void add_arc(int u, int v) { if (u == v) return; out[u] |= (1u << v); in[v] |= (1u << u); }
    inline void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    inline bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    bool alpha_le(int k) const {
        uint32_t adj[20];
        for (int i = 0; i < n; ++i) adj[i] = out[i] | in[i] | (1u << i);
        uint32_t all = (1u << n) - 1u;
        auto dfs = [&](auto&& self, uint32_t avail, int sz) -> bool {
            if (sz > k) return false;
            if (sz + __builtin_popcount(avail) <= k) return true;
            while (avail) { int v = __builtin_ctz(avail); avail &= avail - 1; if (!self(self, avail & ~adj[v], sz + 1)) return false; }
            return true;
        };
        return dfs(dfs, all, 0);
    }
};

pair<int,int> count_qks_and_disj(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u << n) - 1u;
    uint32_t reach2[20], adj[20];
    for (int i = 0; i < n; ++i) {
        adj[i] = D.out[i] | D.in[i] | (1u << i);
        uint32_t r = (1u << i) | D.out[i], m = D.out[i];
        while (m) { int x = __builtin_ctz(m); m &= m - 1; r |= D.out[x]; }
        reach2[i] = r;
    }
    vector<uint32_t> qks;
    auto dfs = [&](auto&& self, uint32_t avail, uint32_t cur, uint32_t cov) -> void {
        if (cov == all) {
            qks.push_back(cur);
            if (qks.size() > 2000) return;
        }
        while (avail) {
            int v = __builtin_ctz(avail); avail &= avail - 1;
            self(self, avail & ~adj[v], cur | (1u << v), cov | reach2[v]);
            if (qks.size() > 2000) return;
        }
    };
    dfs(dfs, all, 0, 0);
    int disj = 0, m = qks.size();
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j)
            if ((qks[i] & qks[j]) == 0) disj++;
    return {m, disj};
}

int main() {
    auto t0 = chrono::steady_clock::now();
    mt19937 rng(202612046);

    // Try octahedron-seeded SA for n=6..12 (oriented and with digons), targeting disj==0 with alpha<=3
    for (int n : {6, 7, 8, 9, 10, 11, 12}) {
        int best_disj = 1e9, best_qks = 0;
        Digraph bestD(n);
        for (int ori = 1; ori >= 0; --ori) {
            for (int r = 0; r < 60; ++r) {
                Digraph D(n);
                // Seed octahedron arcs on 0..5: matching {0,5}, {1,4}, {2,3}
                if (r % 2 == 0) {
                    D.add_arc(0, 5); D.add_arc(1, 4); D.add_arc(2, 3);
                    if (!ori) { D.add_arc(5, 0); D.add_arc(4, 1); D.add_arc(3, 2); }
                    // Connect 6..n-1 densely to keep alpha<=3
                    for (int i = 6; i < n; ++i) {
                        for (int j = 0; j < i; ++j) {
                            if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                        }
                    }
                    // Fix source-free
                    for (int i = 0; i < n; ++i) if (D.in[i] == 0) {
                        int u = (i + 1) % n;
                        if (ori && D.has_arc(i, u)) D.del_arc(i, u);
                        D.add_arc(u, i);
                    }
                } else {
                    for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
                    for (int g = 0; g < 1000 && !D.alpha_le(3); ++g) {
                        int u = rng() % n, v = rng() % (n - 1); if (v >= u) v++;
                        if (ori && D.has_arc(v, u)) continue;
                        D.add_arc(u, v);
                    }
                }
                if (!D.is_source_free() || !D.alpha_le(3)) continue;
                auto [cq, cd] = count_qks_and_disj(D);
                double cur_sc = cd * 10.0 + 0.05 * cq;
                for (int st = 0; st < 350; ++st) {
                    Digraph cand = D;
                    int u = rng() % n, v = rng() % (n - 1); if (v >= u) v++;
                    int op = rng() % 3;
                    if (op == 0) {
                        if (cand.has_arc(u, v)) cand.del_arc(u, v);
                        else { if (ori && cand.has_arc(v, u)) cand.del_arc(v, u); cand.add_arc(u, v); }
                    } else if (op == 1) {
                        if (cand.has_arc(u, v) && !cand.has_arc(v, u)) { cand.del_arc(u, v); cand.add_arc(v, u); }
                        else if (cand.has_arc(v, u) && !cand.has_arc(u, v)) { cand.del_arc(v, u); cand.add_arc(u, v); }
                        else { cand.del_arc(u, v); cand.del_arc(v, u); }
                    } else {
                        // double flip
                        int u2 = rng() % n, v2 = rng() % (n - 1); if (v2 >= u2) v2++;
                        if (cand.has_arc(u, v)) cand.del_arc(u, v); else { if (ori) cand.del_arc(v, u); cand.add_arc(u, v); }
                        if (cand.has_arc(u2, v2)) cand.del_arc(u2, v2); else { if (ori) cand.del_arc(v2, u2); cand.add_arc(u2, v2); }
                    }
                    if (!cand.is_source_free() || !cand.alpha_le(3)) continue;
                    auto [q, d] = count_qks_and_disj(cand);
                    if (d < best_disj || (d == best_disj && q < best_qks)) {
                        best_disj = d; best_qks = q; bestD = cand;
                    }
                    double csc = d * 10.0 + 0.05 * q;
                    double temp = 5.0 * (1.0 - (double)st / 350) + 0.05;
                    if (csc < cur_sc || exp((cur_sc - csc) / temp) > (double)(rng() % 10000) / 10000.0) {
                        D = cand; cur_sc = csc;
                    }
                }
            }
        }
        cout << "alpha<=3 n=" << setw(2) << n << " | min_disj=" << best_disj << " | qks=" << best_qks << "\n";
        if (best_disj == 0) {
            cout << "  FOUND 0-DISJ AT ALPHA<=3 n=" << n << " ARCS:";
            for (int u = 0; u < n; ++u) for (int v = 0; v < n; ++v) if (bestD.has_arc(u, v)) cout << " (" << u << "," << v << ")";
            cout << "\n";
        }
    }
    cout << "Elapsed: " << fixed << setprecision(2) << chrono::duration<double>(chrono::steady_clock::now() - t0).count() << "s\n";
    return 0;
}
