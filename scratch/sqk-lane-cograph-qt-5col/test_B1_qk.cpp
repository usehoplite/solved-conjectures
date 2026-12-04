#include <bits/stdc++.h>
using namespace std;

// SA specifically trying to find a source-free D = D1 v E_m with NO V1-QK
// where some maximal class B_1 of G_2 is NOT a QK of D!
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
    // Find all maximal twin classes in G_2, check how many are QKs of D
    // Returns (num_max_classes, num_max_classes_that_are_QKs)
    pair<int,int> check_max_classes() const {
        uint32_t full = (1u << n) - 1u;
        // u ->_2 v iff (out[u] & in[v] & m1) != 0
        uint32_t m1 = (1u << n1) - 1u;
        bool g2[12][12];
        for (int i = 0; i < n2; i++)
            for (int j = 0; j < n2; j++)
                g2[i][j] = (i != j) && ((out[n1+i] & in[n1+j] & m1) != 0);
        // Twin classes: i ~ j iff !g2[i][j] && !g2[j][i]
        int cls[12]; memset(cls, -1, sizeof(cls));
        int C = 0;
        uint32_t cmask[12]; memset(cmask, 0, sizeof(cmask));
        for (int i = 0; i < n2; i++) {
            if (cls[i] != -1) continue;
            cls[i] = C; cmask[C] |= (1u << (n1 + i));
            for (int j = i + 1; j < n2; j++) {
                if (!g2[i][j] && !g2[j][i]) {
                    cls[j] = C; cmask[C] |= (1u << (n1 + j));
                }
            }
            C++;
        }
        int num_max = 0, num_qk = 0;
        for (int c = 0; c < C; c++) {
            int rep = __builtin_ctz(cmask[c]) - n1;
            bool is_max = true;
            for (int d = 0; d < C; d++) {
                if (d == c) continue;
                int rep2 = __builtin_ctz(cmask[d]) - n1;
                if (!g2[rep][rep2]) { is_max = false; break; }
            }
            if (is_max) {
                num_max++;
                if (out_closed(out_closed(cmask[c])) == full) num_qk++;
            }
        }
        return {num_max, num_qk};
    }
};

int main() {
    mt19937 rng(202604);
    int total_valid = 0, fail_one = 0, fail_two = 0;
    for (int n1 : {4, 5, 6, 7}) {
        for (int n2 : {2, 3, 4, 5}) {
            for (int trial = 0; trial < 30; trial++) {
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
                    auto [nm, nq] = G.check_max_classes();
                    if (src == 0 && v1q == 0) {
                        total_valid++;
                        if (nq < nm) fail_one++;
                        if (nq < 2) fail_two++;
                        if (nq < nm) return -1;
                    }
                    return src * 1000 + v1q * 100 + nq * 10;
                };
                int cur = cost(D);
                for (int step = 0; step < 500; step++) {
                    if (cur == -1) {
                        auto [nm, nq] = D.check_max_classes();
                        cout << "FOUND max class NOT a QK! n1=" << n1 << " n2=" << n2
                             << " num_max=" << nm << " num_qk=" << nq << "\n";
                        goto done_pair;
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
            done_pair:;
        }
    }
    cout << "Total valid: " << total_valid << ", fail_one (nq < nm): " << fail_one << ", fail_two (nq < 2): " << fail_two << "\n";
    return 0;
}
