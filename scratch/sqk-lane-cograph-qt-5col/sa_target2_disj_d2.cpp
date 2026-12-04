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
    pair<int,int> v2_stats(vector<uint32_t>& qks_out) const {
        qks_out.clear();
        uint32_t full = (1u << n) - 1u;
        uint32_t m2 = ((1u << n2) - 1u) << n1;
        uint32_t reach2[20];
        for (int u = n1; u < n; u++) reach2[u] = (1u << u) | out[u] | out_closed(out[u]);
        function<void(uint32_t, uint32_t, uint32_t)> dfs = [&](uint32_t S, uint32_t cand, uint32_t n2m) {
            if (n2m == full) qks_out.push_back(S >> n1);
            uint32_t c = cand;
            while (c) {
                int u = __builtin_ctz(c); c &= c - 1;
                dfs(S | (1u << u), c & ~(out[u] | in[u]), n2m | reach2[u]);
            }
        };
        dfs(0, m2, 0);
        int disj = 0;
        for (size_t i = 0; i < qks_out.size(); i++)
            for (size_t j = i + 1; j < qks_out.size(); j++)
                if ((qks_out[i] & qks_out[j]) == 0) disj++;
        return {(int)qks_out.size(), disj};
    }
};

void run_test(const string& name, int n2, const vector<pair<int,int>>& d2_arcs) {
    mt19937 rng(2026);
    int total_valid = 0, no_disj = 0;
    for (int n1 : {4, 5, 6}) {
        for (int trial = 0; trial < 30; trial++) {
            Digraph D(n1, n2);
            bool digons = (trial % 2 == 1);
            for (auto [u, v] : d2_arcs) D.add_arc(n1+u, n1+v);
            for (int i = 0; i < n1; i++)
                for (int j = i + 1; j < n1; j++)
                    if (rng() % 3 != 0) {
                        int r = rng() % (digons ? 3 : 2);
                        if (r == 0) D.add_arc(i, j); else if (r == 1) D.add_arc(j, i);
                        else { D.add_arc(i, j); D.add_arc(j, i); }
                    }
            for (int i = 0; i < n1; i++)
                for (int j = n1; j < n1 + n2; j++) {
                    int r = rng() % 10;
                    if (r < 3) D.add_arc(i, j);
                    else if (r < 9 || !digons) D.add_arc(j, i);
                    else { D.add_arc(i, j); D.add_arc(j, i); }
                }
            vector<uint32_t> qks;
            auto cost = [&](const Digraph& G) -> int {
                int src = G.num_sources();
                int v1q = G.count_v1_qks();
                auto [q2, d2] = G.v2_stats(qks);
                if (src == 0 && v1q == 0) {
                    total_valid++;
                    if (d2 == 0) return -1;
                }
                return src * 10000 + v1q * 500 + d2 * 10;
            };
            int cur = cost(D);
            for (int step = 0; step < 500; step++) {
                if (cur == -1) {
                    no_disj++;
                    D.v2_stats(qks);
                    cout << "[" << name << "] FOUND NO-DISJOINT-PAIR! n1=" << n1 << " #qks=" << qks.size() << ": ";
                    for (auto q : qks) cout << bitset<8>(q).to_string().substr(8-n2) << " ";
                    cout << "\n";
                    goto done_name;
                }
                int u = rng() % D.n, v = rng() % D.n;
                if (u == v || (u >= n1 && v >= n1)) continue;
                bool uv = (D.out[u] >> v) & 1, vu = (D.out[v] >> u) & 1;
                D.rem_arc(u, v); D.rem_arc(v, u);
                if (u < n1 && v < n1) {
                    int st = rng() % (digons ? 4 : 3);
                    if (st == 1) D.add_arc(u, v); else if (st == 2) D.add_arc(v, u);
                    else if (st == 3) { D.add_arc(u, v); D.add_arc(v, u); }
                } else {
                    int st = rng() % (digons ? 3 : 2);
                    if (st == 0) D.add_arc(u, v); else if (st == 1) D.add_arc(v, u);
                    else { D.add_arc(u, v); D.add_arc(v, u); }
                }
                int nxt = cost(D);
                double T = 10.0 * (1.0 - (double)step / 500.0) + 0.1;
                if (nxt <= cur || uniform_real_distribution<>(0,1)(rng) < exp((cur - nxt) / T)) cur = nxt;
                else { D.rem_arc(u, v); D.rem_arc(v, u); if (uv) D.add_arc(u, v); if (vu) D.add_arc(v, u); }
            }
        }
    }
    done_name:;
    cout << "[" << name << "] total_valid=" << total_valid << ", no_disj=" << no_disj << "\n";
}

int main() {
    run_test("P2 U P2", 4, {{0,1},{2,3}});
    run_test("P3 U P3", 6, {{0,1},{1,2},{3,4},{4,5}});
    run_test("P2 U K1", 3, {{0,1}});
    run_test("(K1 v C3) U K1", 5, {{0,1},{0,2},{0,3},{1,2},{2,3},{3,1}});
    return 0;
}
