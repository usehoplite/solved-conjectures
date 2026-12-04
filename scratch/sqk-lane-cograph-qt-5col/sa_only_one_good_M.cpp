#include <bits/stdc++.h>
using namespace std;

// Search for source-free D = D1 v E_m (no V1-QK, |M| >= 2) with ONLY ONE good B* in M
// (where B in M is "good" iff B reaches all of V1 in <= 2 steps).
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
    // Returns (|M|, num_good_in_M)
    pair<int,int> M_stats() const {
        uint32_t m1 = (1u << n1) - 1u;
        bool g2[12][12];
        for (int i = 0; i < n2; i++)
            for (int j = 0; j < n2; j++)
                g2[i][j] = (i != j) && ((out[n1+i] & in[n1+j] & m1) != 0);
        int cls[12]; memset(cls, -1, sizeof(cls));
        int C = 0, rep[12];
        for (int i = 0; i < n2; i++) {
            if (cls[i] != -1) continue;
            cls[i] = C; rep[C] = i;
            for (int j = i + 1; j < n2; j++)
                if (!g2[i][j] && !g2[j][i]) cls[j] = C;
            C++;
        }
        int nm = 0, ng = 0;
        for (int c = 0; c < C; c++) {
            bool is_max = true;
            for (int d = 0; d < C; d++) if (d != c && !g2[rep[c]][rep[d]]) { is_max = false; break; }
            if (is_max) {
                nm++;
                uint32_t n1u = out[n1 + rep[c]] & m1;
                uint32_t n2u = (n1u | out_closed(n1u)) & m1;
                if (n2u == m1) ng++;
            }
        }
        return {nm, ng};
    }
};

int main() {
    mt19937 rng(2026);
    int total_valid = 0, found_one = 0;
    for (int n1 : {5, 6, 7, 8}) {
        for (int n2 : {3, 4, 5}) {
            for (int trial = 0; trial < 35; trial++) {
                Digraph D(n1, n2);
                bool digons = (trial % 2 == 1);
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
                auto cost = [&](const Digraph& G) -> int {
                    int src = G.num_sources();
                    int v1q = G.count_v1_qks();
                    auto [nm, ng] = G.M_stats();
                    if (src == 0 && v1q == 0 && nm >= 2) {
                        total_valid++;
                        if (ng <= 1) return -1;
                    }
                    return src * 10000 + v1q * 500 + (nm < 2 ? 200 : 0) + ng * 20;
                };
                int cur = cost(D);
                for (int step = 0; step < 500; step++) {
                    if (cur == -1) {
                        found_one++;
                        auto [nm, ng] = D.M_stats();
                        cout << "FOUND |M|=" << nm << ", num_good=" << ng << " at n1=" << n1 << ", n2=" << n2 << "!\n";
                        goto done_all;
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
    }
    done_all:;
    cout << "Total valid (|M|>=2): " << total_valid << ", found num_good<=1: " << found_one << "\n";
    return 0;
}
