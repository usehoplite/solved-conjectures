#include <bits/stdc++.h>
using namespace std;

// Test if 5-colorable digraphs always have a QK covering >=2 (or >=3) color classes
// AND test if 5-colorable digraphs always have an out-kernel remainder on C5[E3] / G13-like seeds!
struct Digraph {
    int n;
    uint32_t out[24], in[24];
    int col[24];
    Digraph(int n=0) : n(n) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
        memset(col, 0, sizeof(col));
    }
    void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    void rem_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    uint32_t out_closed(uint32_t S) const {
        uint32_t res = S, m = S;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; res |= out[u]; }
        return res;
    }
    void find_all_qks(vector<uint32_t>& qks) const {
        qks.clear();
        uint32_t full = (1u << n) - 1u;
        uint32_t reach2[24];
        for (int u = 0; u < n; u++) reach2[u] = (1u << u) | out[u] | out_closed(out[u]);
        function<void(uint32_t, uint32_t, uint32_t)> dfs = [&](uint32_t S, uint32_t cand, uint32_t n2) {
            if (n2 == full) qks.push_back(S);
            if (cand == 0) return;
            uint32_t c = cand;
            while (c) {
                int u = __builtin_ctz(c); c &= c - 1;
                dfs(S | (1u << u), c & ~(out[u] | in[u]), n2 | reach2[u]);
            }
        };
        dfs(0, full, 0);
    }
};

int main() {
    mt19937 rng(4242);
    for (int target_cov : {3, 2}) {
        cout << "=== SA: 5-col QK covering >=" << target_cov << " color classes ===\n";
        for (int n : {10, 12, 15}) {
            int best = 999999;
            for (int trial = 0; trial < 25; trial++) {
                Digraph D(n);
                uint32_t cmask[5] = {0,0,0,0,0};
                for (int i = 0; i < n; i++) { D.col[i] = i % 5; cmask[D.col[i]] |= (1u << i); }
                for (int i = 0; i < n; i++)
                    for (int j = i + 1; j < n; j++)
                        if (D.col[i] != D.col[j] && rng() % 4 != 0) {
                            if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                        }
                auto score = [&](const Digraph& G) -> int {
                    vector<uint32_t> qks;
                    G.find_all_qks(qks);
                    int cnt = 0;
                    for (uint32_t S : qks) {
                        uint32_t n1 = G.out_closed(S);
                        int cov = 0;
                        for (int c = 0; c < 5; c++) if ((cmask[c] & ~n1) == 0) cov++;
                        if (cov >= target_cov) cnt++;
                    }
                    return cnt;
                };
                int cur = score(D);
                best = min(best, cur);
                for (int step = 0; step < 600 && best > 0; step++) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v || D.col[u] == D.col[v]) continue;
                    bool uv = (D.out[u] >> v) & 1, vu = (D.out[v] >> u) & 1;
                    D.rem_arc(u, v); D.rem_arc(v, u);
                    int st = rng() % 3;
                    if (st == 1) D.add_arc(u, v); else if (st == 2) D.add_arc(v, u);
                    int nxt = score(D);
                    if (nxt <= cur || uniform_real_distribution<>(0,1)(rng) < exp((cur - nxt) / 1.5)) {
                        cur = nxt;
                        best = min(best, cur);
                    } else {
                        D.rem_arc(u, v); D.rem_arc(v, u);
                        if (uv) D.add_arc(u, v); if (vu) D.add_arc(v, u);
                    }
                }
                if (best == 0) break;
            }
            cout << "n=" << n << ": min QKs covering >=" << target_cov << " colors = " << best << "\n";
        }
    }
    return 0;
}
