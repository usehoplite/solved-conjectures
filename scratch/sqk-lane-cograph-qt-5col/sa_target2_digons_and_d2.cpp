#include <bits/stdc++.h>
using namespace std;

// 1. Test D1 v E_m with digons allowed, n1 up to 9, n2 in {2,3,4,5,6,7}
// 2. Test D1 v D2 (cograph D1, D2 = A1 U A2 with sources) for disjoint QK pair & min_qk_size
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
            if (cnt >= 5) return;
            if (n2m == full) { cnt++; return; }
            uint32_t c = cand;
            while (c) {
                int u = __builtin_ctz(c); c &= c - 1;
                dfs(c & ~(out[u] | in[u]), n2m | reach2[u]);
                if (cnt >= 5) return;
            }
        };
        dfs(m1, 0);
        return cnt;
    }
    pair<int,int> v2_em_stats(int& min_sz) const {
        vector<uint32_t> qks;
        uint32_t full = (1u << n) - 1u;
        min_sz = 99;
        for (uint32_t mask = 1; mask < (1u << n2); mask++) {
            uint32_t S = mask << n1;
            if (out_closed(out_closed(S)) == full) {
                qks.push_back(mask);
                min_sz = min(min_sz, __builtin_popcount(mask));
            }
        }
        int disj = 0;
        for (size_t i = 0; i < qks.size(); i++)
            for (size_t j = i + 1; j < qks.size(); j++)
                if ((qks[i] & qks[j]) == 0) disj++;
        return {(int)qks.size(), disj};
    }
};

int main() {
    mt19937 rng(12345);
    cout << "=== SA: D1 v E_m (with digons, trying to minimize disjoint QK pairs) ===\n";
    for (int n1 : {4, 6, 8}) {
        for (int n2 : {2, 3, 5, 7}) {
            int valid = 0, no_disj = 0, max_min_sz = 0;
            for (int trial = 0; trial < 35; trial++) {
                Digraph D(n1, n2);
                bool digons = (trial % 2 == 1);
                for (int i = 0; i < n1; i++)
                    for (int j = i + 1; j < n1; j++)
                        if (rng() % 3 != 0) {
                            int r = rng() % (digons ? 3 : 2);
                            if (r == 0) D.add_arc(i, j);
                            else if (r == 1) D.add_arc(j, i);
                            else { D.add_arc(i, j); D.add_arc(j, i); }
                        }
                for (int i = 0; i < n1; i++)
                    for (int j = n1; j < n1 + n2; j++) {
                        int r = rng() % 10;
                        if (r < 3) D.add_arc(i, j);
                        else if (r < 9 || !digons) D.add_arc(j, i);
                        else { D.add_arc(i, j); D.add_arc(j, i); }
                    }
                auto cost = [&](const Digraph& G) -> int {
                    int src = G.num_sources();
                    int v1q = G.count_v1_qks();
                    int msz = 99;
                    auto [q2, d2] = G.v2_em_stats(msz);
                    if (src == 0 && v1q == 0) {
                        valid++;
                        max_min_sz = max(max_min_sz, msz);
                        if (d2 == 0) return -1;
                    }
                    return src * 10000 + v1q * 500 + d2;
                };
                int cur = cost(D);
                for (int step = 0; step < 600; step++) {
                    if (cur == -1) {
                        no_disj++;
                        cout << "FOUND NO-DISJOINT-PAIR! n1=" << n1 << " n2=" << n2 << "\n";
                        goto next_p;
                    }
                    int u = rng() % D.n, v = rng() % D.n;
                    if (u == v || (u >= n1 && v >= n1)) continue;
                    bool uv = (D.out[u] >> v) & 1, vu = (D.out[v] >> u) & 1;
                    D.rem_arc(u, v); D.rem_arc(v, u);
                    if (u < n1 && v < n1) {
                        int st = rng() % (digons ? 4 : 3);
                        if (st == 1) D.add_arc(u, v);
                        else if (st == 2) D.add_arc(v, u);
                        else if (st == 3) { D.add_arc(u, v); D.add_arc(v, u); }
                    } else {
                        int st = rng() % (digons ? 3 : 2);
                        if (st == 0) D.add_arc(u, v);
                        else if (st == 1) D.add_arc(v, u);
                        else { D.add_arc(u, v); D.add_arc(v, u); }
                    }
                    int nxt = cost(D);
                    double T = 10.0 * (1.0 - (double)step / 600.0) + 0.1;
                    if (nxt <= cur || uniform_real_distribution<>(0,1)(rng) < exp((cur - nxt) / T)) {
                        cur = nxt;
                    } else {
                        D.rem_arc(u, v); D.rem_arc(v, u);
                        if (uv) D.add_arc(u, v);
                        if (vu) D.add_arc(v, u);
                    }
                }
            }
            next_p:;
            cout << "n1=" << n1 << ", n2=" << n2 << ": valid=" << valid
                 << ", no_disj=" << no_disj << ", max(min_qk_sz)=" << max_min_sz << "\n";
        }
    }
    return 0;
}
