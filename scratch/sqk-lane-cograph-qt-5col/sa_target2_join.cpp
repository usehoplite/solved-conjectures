#include <bits/stdc++.h>
using namespace std;

// SA to find ANY source-free D = D1 v E_m (no V1-QK) with NO disjoint QK pair in E_m
struct Digraph {
    int n, n1, n2;
    uint32_t out[20], in[20];
    Digraph(int n1=0, int n2=0) : n(n1+n2), n1(n1), n2(n2) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
    }
    void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    void rem_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    uint32_t out_closed(uint32_t S) const {
        uint32_t res = S, m = S;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; res |= out[u]; }
        return res;
    }
    int num_sources() const {
        int s = 0;
        for (int i = 0; i < n; i++) if (in[i] == 0) s++;
        return s;
    }
    int count_v1_qks() const {
        uint32_t full = (1u << n) - 1u;
        uint32_t m1 = (1u << n1) - 1u;
        uint32_t reach2[20];
        for (int u = 0; u < n1; u++) reach2[u] = (1u << u) | out[u] | out_closed(out[u]);
        int cnt = 0;
        function<void(uint32_t, uint32_t)> dfs = [&](uint32_t cand, uint32_t n2m) {
            if (n2m == full) { cnt++; return; } // count minimal-ish or all
            uint32_t c = cand;
            while (c) {
                int u = __builtin_ctz(c); c &= c - 1;
                dfs(c & ~(out[u] | in[u]), n2m | reach2[u]);
            }
        };
        dfs(m1, 0);
        return cnt;
    }
    pair<int,int> v2_qk_stats() const {
        vector<uint32_t> qks;
        uint32_t full = (1u << n) - 1u;
        for (uint32_t mask = 1; mask < (1u << n2); mask++) {
            uint32_t S = mask << n1;
            if (out_closed(out_closed(S)) == full) qks.push_back(mask);
        }
        int disj = 0;
        for (size_t i = 0; i < qks.size(); i++)
            for (size_t j = i + 1; j < qks.size(); j++)
                if ((qks[i] & qks[j]) == 0) disj++;
        return {(int)qks.size(), disj};
    }
};

int main() {
    mt19937 rng(31415);
    for (int n1 : {5, 6, 7}) {
        for (int n2 : {3, 4, 5}) {
            int found_no_disj = 0, valid_tested = 0;
            for (int trial = 0; trial < 40; trial++) {
                Digraph D(n1, n2);
                // Seed D1 as random digraph (sometimes Paley7 when n1==7)
                if (n1 == 7 && trial % 2 == 0) {
                    int qr[3] = {1, 2, 4};
                    for (int i = 0; i < 7; i++)
                        for (int r : qr) D.add_arc(i, (i + r) % 7);
                } else {
                    for (int i = 0; i < n1; i++)
                        for (int j = i + 1; j < n1; j++)
                            if (rng() % 3 != 0) {
                                if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                            }
                }
                for (int i = 0; i < n1; i++)
                    for (int j = n1; j < n1 + n2; j++)
                        if (rng() % 3 == 0) D.add_arc(i, j); else D.add_arc(j, i);

                auto cost = [&](const Digraph& G) -> int {
                    int src = G.num_sources();
                    int v1q = G.count_v1_qks();
                    auto [q2, d2] = G.v2_qk_stats();
                    if (src == 0 && v1q == 0) {
                        valid_tested++;
                        if (d2 == 0) return -1;
                    }
                    return src * 1000 + v1q * 100 + d2;
                };
                int cur = cost(D);
                for (int step = 0; step < 800; step++) {
                    if (cur == -1) {
                        found_no_disj++;
                        auto [q2, d2] = D.v2_qk_stats();
                        cout << "FOUND NO-DISJOINT-PAIR D1 v E_" << n2 << " (n1=" << n1 << ", q2=" << q2 << ")!\n";
                        // print arcs
                        cout << "  D1 arcs: ";
                        for (int i = 0; i < n1; i++)
                            for (int j = 0; j < n1; j++)
                                if ((D.out[i] >> j) & 1) cout << i << "->" << j << " ";
                        cout << "\n  V1->V2 arcs: ";
                        for (int i = 0; i < n1; i++)
                            for (int j = 0; j < n2; j++)
                                if ((D.out[i] >> (n1+j)) & 1) cout << i << "->e" << j << " ";
                        cout << "\n";
                        goto next_cfg;
                    }
                    int u = rng() % D.n, v = rng() % D.n;
                    if (u == v || (u >= n1 && v >= n1)) continue;
                    bool uv = (D.out[u] >> v) & 1, vu = (D.out[v] >> u) & 1;
                    D.rem_arc(u, v); D.rem_arc(v, u);
                    if (u < n1 && v < n1) {
                        int st = rng() % 3;
                        if (st == 1) D.add_arc(u, v);
                        else if (st == 2) D.add_arc(v, u);
                    } else {
                        // join edge: must have at least one arc
                        int st = rng() % 2;
                        if (st == 0) D.add_arc(u, v);
                        else D.add_arc(v, u);
                    }
                    int nxt = cost(D);
                    double T = 10.0 * (1.0 - (double)step / 800.0) + 0.1;
                    if (nxt <= cur || uniform_real_distribution<>(0,1)(rng) < exp((cur - nxt) / T)) {
                        cur = nxt;
                    } else {
                        D.rem_arc(u, v); D.rem_arc(v, u);
                        if (uv) D.add_arc(u, v);
                        if (vu) D.add_arc(v, u);
                    }
                }
            }
            next_cfg:;
            cout << "n1=" << n1 << ", n2=" << n2 << ": valid_states=" << valid_tested
                 << ", found_no_disj=" << found_no_disj << "\n";
        }
    }
    return 0;
}
