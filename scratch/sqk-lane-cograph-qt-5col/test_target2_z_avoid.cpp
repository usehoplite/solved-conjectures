#include <bits/stdc++.h>
using namespace std;

// Test D = D1 v ({z} U A2) where A2 = C_3 (or K_2, or E_2)
// Source-free, NO V1-QK: can EVERY Q2 in Q(A2) fail to be in Q(D)?
// Wait: even more generally, can D have NO QK in A2 at all?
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
    // Count QKs in V2 \ {z} where z = n1
    int count_qks_avoiding_z() const {
        uint32_t full = (1u << n) - 1u;
        uint32_t m_a2 = ((1u << n2) - 2u) << n1; // V2 \ {z}
        uint32_t reach2[20];
        for (int u = n1 + 1; u < n; u++) reach2[u] = (1u << u) | out[u] | out_closed(out[u]);
        int cnt = 0;
        function<void(uint32_t, uint32_t)> dfs = [&](uint32_t cand, uint32_t n2m) {
            if (n2m == full) cnt++;
            uint32_t c = cand;
            while (c) {
                int u = __builtin_ctz(c); c &= c - 1;
                dfs(c & ~(out[u] | in[u]), n2m | reach2[u]);
            }
        };
        dfs(m_a2, 0);
        return cnt;
    }
};

int main() {
    mt19937 rng(8888);
    // D2 = {z} U C_3 (n2 = 4: z=n1, C_3 = n1+1 -> n1+2 -> n1+3 -> n1+1)
    for (int n1 : {4, 5, 6, 7}) {
        int valid = 0, no_avoid_z = 0;
        for (int trial = 0; trial < 40; trial++) {
            Digraph D(n1, 4);
            bool digons = (trial % 2 == 1);
            // Fix D2 = {z} U C_3
            D.add_arc(n1+1, n1+2); D.add_arc(n1+2, n1+3); D.add_arc(n1+3, n1+1);
            for (int i = 0; i < n1; i++)
                for (int j = i + 1; j < n1; j++)
                    if (rng() % 3 != 0) {
                        int r = rng() % (digons ? 3 : 2);
                        if (r == 0) D.add_arc(i, j); else if (r == 1) D.add_arc(j, i);
                        else { D.add_arc(i, j); D.add_arc(j, i); }
                    }
            for (int i = 0; i < n1; i++)
                for (int j = n1; j < n1 + 4; j++) {
                    int r = rng() % 10;
                    if (r < 3) D.add_arc(i, j);
                    else if (r < 9 || !digons) D.add_arc(j, i);
                    else { D.add_arc(i, j); D.add_arc(j, i); }
                }
            auto cost = [&](const Digraph& G) -> int {
                int src = G.num_sources();
                int v1q = G.count_v1_qks();
                int az = G.count_qks_avoiding_z();
                if (src == 0 && v1q == 0) {
                    valid++;
                    if (az == 0) return -1;
                }
                return src * 1000 + v1q * 100 + az * 10;
            };
            int cur = cost(D);
            for (int step = 0; step < 600; step++) {
                if (cur == -1) {
                    no_avoid_z++;
                    cout << "FOUND NO-AVOID-z in D1 v ({z} U C_3)! n1=" << n1 << "\n";
                    cout << "  D1 arcs: ";
                    for (int i = 0; i < n1; i++)
                        for (int j = 0; j < n1; j++)
                            if ((D.out[i] >> j) & 1) cout << i << "->" << j << " ";
                    cout << "\n  V1->V2 arcs: ";
                    for (int i = 0; i < n1; i++)
                        for (int j = 0; j < 4; j++)
                            if ((D.out[i] >> (n1+j)) & 1) cout << i << "->v" << j << " ";
                    cout << "\n";
                    goto next_n1;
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
                double T = 10.0 * (1.0 - (double)step / 600.0) + 0.1;
                if (nxt <= cur || uniform_real_distribution<>(0,1)(rng) < exp((cur - nxt) / T)) cur = nxt;
                else { D.rem_arc(u, v); D.rem_arc(v, u); if (uv) D.add_arc(u, v); if (vu) D.add_arc(v, u); }
            }
        }
        next_n1:;
        cout << "n1=" << n1 << ": valid=" << valid << ", no_avoid_z=" << no_avoid_z << "\n";
    }
    return 0;
}
