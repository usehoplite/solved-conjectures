#include <bits/stdc++.h>
using namespace std;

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
    int count_v2_singletons() const {
        uint32_t full = (1u << n) - 1u;
        int cnt = 0;
        for (int j = 0; j < n2; j++) {
            uint32_t S = 1u << (n1 + j);
            if (out_closed(out_closed(S)) == full) cnt++;
        }
        return cnt;
    }
};

int main() {
    mt19937 rng(7777);
    for (int n1 : {4, 5, 6, 7}) {
        for (int n2 : {2, 3, 4, 5}) {
            int found = 0;
            for (int trial = 0; trial < 40 && !found; trial++) {
                Digraph D(n1, n2);
                for (int i = 0; i < n1; i++)
                    for (int j = i + 1; j < n1; j++)
                        if (rng() % 3 != 0) {
                            if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                        }
                for (int i = 0; i < n1; i++)
                    for (int j = n1; j < n1 + n2; j++)
                        if (rng() % 3 == 0) D.add_arc(i, j); else D.add_arc(j, i);
                auto cost = [&](const Digraph& G) -> int {
                    return G.num_sources() * 1000 + G.count_v1_qks() * 100 + G.count_v2_singletons() * 10;
                };
                int cur = cost(D);
                for (int step = 0; step < 800; step++) {
                    if (cur == 0) {
                        found = 1;
                        cout << "FOUND NO-SINGLETON D1 v E_" << n2 << " (n1=" << n1 << ")!\n";
                        // Print all V2 QKs
                        uint32_t full = (1u << D.n) - 1u;
                        vector<uint32_t> qks;
                        for (uint32_t m = 1; m < (1u << n2); m++)
                            if (D.out_closed(D.out_closed(m << n1)) == full) qks.push_back(m);
                        int disj = 0;
                        for (size_t i = 0; i < qks.size(); i++)
                            for (size_t j = i + 1; j < qks.size(); j++)
                                if ((qks[i] & qks[j]) == 0) disj++;
                        cout << "  #v2_qks=" << qks.size() << " disj_pairs=" << disj << " min_sz="
                             << __builtin_popcount(qks[0]) << "\n";
                        cout << "  D1 arcs: ";
                        for (int i = 0; i < n1; i++)
                            for (int j = 0; j < n1; j++)
                                if ((D.out[i] >> j) & 1) cout << i << "->" << j << " ";
                        cout << "\n  V1->V2 arcs: ";
                        for (int i = 0; i < n1; i++)
                            for (int j = 0; j < n2; j++)
                                if ((D.out[i] >> (n1+j)) & 1) cout << i << "->e" << j << " ";
                        cout << "\n";
                        break;
                    }
                    int u = rng() % D.n, v = rng() % D.n;
                    if (u == v || (u >= n1 && v >= n1)) continue;
                    bool uv = (D.out[u] >> v) & 1, vu = (D.out[v] >> u) & 1;
                    D.rem_arc(u, v); D.rem_arc(v, u);
                    if (u < n1 && v < n1) {
                        int st = rng() % 3;
                        if (st == 1) D.add_arc(u, v); else if (st == 2) D.add_arc(v, u);
                    } else {
                        if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                    }
                    int nxt = cost(D);
                    double T = 10.0 * (1.0 - (double)step / 800.0) + 0.1;
                    if (nxt <= cur || uniform_real_distribution<>(0,1)(rng) < exp((cur - nxt) / T)) {
                        cur = nxt;
                    } else {
                        D.rem_arc(u, v); D.rem_arc(v, u);
                        if (uv) D.add_arc(u, v); if (vu) D.add_arc(v, u);
                    }
                }
            }
            if (!found) cout << "n1=" << n1 << ", n2=" << n2 << ": NOT FOUND\n";
        }
    }
    return 0;
}
