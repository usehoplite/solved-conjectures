#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[24], in[24];
    int col[24];
    Digraph(int n=0) : n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); memset(col, 0, sizeof(col)); }
    void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    void rem_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    uint32_t out_closed(uint32_t S) const {
        uint32_t res = S, m = S;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; res |= out[u]; }
        return res;
    }
    bool solve_ok(uint32_t uncov, uint32_t cand) const {
        if (uncov == 0) return true;
        int best_cnt = 100; uint32_t best_cov = 0;
        uint32_t m = uncov;
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            uint32_t cov = (in[v] | (1u << v)) & cand;
            int cnt = __builtin_popcount(cov);
            if (cnt == 0) return false;
            if (cnt < best_cnt) { best_cnt = cnt; best_cov = cov; if (cnt == 1) break; }
        }
        uint32_t c = best_cov;
        while (c) {
            int u = __builtin_ctz(c); c &= c - 1;
            if (solve_ok(uncov & ~(out[u] | (1u << u)), cand & ~(out[u] | in[u] | (1u << u)))) return true;
        }
        return false;
    }
    bool has_out_kernel(uint32_t M) const { return M == 0 || solve_ok(M, M); }
    bool is_bipartite(uint32_t M) const {
        int c[24]; memset(c, -1, sizeof(c));
        for (int i = 0; i < n; i++) {
            if (!(M & (1u << i)) || c[i] != -1) continue;
            int q[24], h = 0, t = 0;
            c[i] = 0; q[t++] = i;
            while (h < t) {
                int u = q[h++];
                uint32_t adj = (out[u] | in[u]) & M;
                while (adj) {
                    int v = __builtin_ctz(adj); adj &= adj - 1;
                    if (c[v] == -1) { c[v] = c[u] ^ 1; q[t++] = v; }
                    else if (c[v] == c[u]) return false;
                }
            }
        }
        return true;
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

void print_graph(const Digraph& D) {
    cout << "n=" << D.n << " cols=[";
    for (int i = 0; i < D.n; i++) cout << D.col[i] << (i+1<D.n?",":"");
    cout << "] arcs=[";
    bool first = true;
    for (int u = 0; u < D.n; u++)
        for (int v = 0; v < D.n; v++)
            if ((D.out[u] >> v) & 1) {
                if (!first) cout << ",";
                cout << "(" << u << "," << v << ")";
                first = false;
            }
    cout << "]\n";
}

int main() {
    mt19937 rng(314159);
    // Test 1: Attack max-|N^+[S]| Out-Kernel Remainder on UNBALANCED 5-colorable digraphs
    cout << "=== Test 1: Unbalanced 5-col max-|N^+[S]| Out-Kernel Remainder ===\n";
    bool refuted_maxN1 = false;
    for (int n : {10, 12, 14, 16}) {
        if (refuted_maxN1) break;
        for (int trial = 0; trial < 30 && !refuted_maxN1; trial++) {
            Digraph D(n);
            for (int i = 0; i < n; i++) D.col[i] = (i < 5) ? i : (rng() % 5);
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++)
                    if (D.col[i] != D.col[j] && rng() % 4 != 0) {
                        if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                    }
            auto score = [&](const Digraph& G) -> int {
                vector<uint32_t> qks; G.find_all_qks(qks);
                uint32_t full = (1u << G.n) - 1u;
                int max_good = -1, max_bad = -1;
                for (uint32_t S : qks) {
                    int sz = __builtin_popcount(G.out_closed(S));
                    if (G.has_out_kernel(full & ~G.out_closed(S))) max_good = max(max_good, sz);
                    else max_bad = max(max_bad, sz);
                }
                if (max_bad > max_good) return -1;
                return (max_good - max_bad + 1);
            };
            int cur = score(D);
            for (int step = 0; step < 600; step++) {
                if (cur == -1) {
                    cout << "REFUTED max-|N^+[S]| Out-Kernel Remainder at n=" << n << "!\n";
                    print_graph(D);
                    refuted_maxN1 = true;
                    break;
                }
                int u = rng() % n, v = rng() % n;
                if (u == v || D.col[u] == D.col[v]) continue;
                bool uv = (D.out[u] >> v) & 1, vu = (D.out[v] >> u) & 1;
                D.rem_arc(u, v); D.rem_arc(v, u);
                int st = rng() % 3;
                if (st == 1) D.add_arc(u, v); else if (st == 2) D.add_arc(v, u);
                int nxt = score(D);
                if (nxt <= cur || uniform_real_distribution<>(0,1)(rng) < exp((cur - nxt) / 1.5)) cur = nxt;
                else { D.rem_arc(u, v); D.rem_arc(v, u); if (uv) D.add_arc(u, v); if (vu) D.add_arc(v, u); }
            }
        }
    }
    if (!refuted_maxN1) cout << "max-|N^+[S]| NOT refuted on unbalanced 5-col n=10..16!\n";

    // Test 2: Attack 5-col BIPARTITE Remainder on unbalanced 5-col n=14, 16, 18, 20
    cout << "=== Test 2: Unbalanced 5-col BIPARTITE Remainder (n=14..20) ===\n";
    for (int n : {14, 16, 18, 20}) {
        int best_g = 999999, best_a = 0;
        for (int trial = 0; trial < 25; trial++) {
            Digraph D(n);
            for (int i = 0; i < n; i++) D.col[i] = (i < 5) ? i : (rng() % 5);
            double p = 0.65 + 0.3 * (trial % 4) / 3.0;
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++)
                    if (D.col[i] != D.col[j] && uniform_real_distribution<>(0,1)(rng) < p) {
                        if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                    }
            auto eval = [&](const Digraph& G, int& g, int& a) -> int {
                vector<uint32_t> qks; G.find_all_qks(qks);
                a = qks.size();
                uint32_t full = (1u << G.n) - 1u;
                g = 0;
                for (uint32_t S : qks) if (G.is_bipartite(full & ~G.out_closed(S))) g++;
                int pen = (a < 8) ? (8 - a) * 50 : 0;
                return g * 10 + pen;
            };
            int cg = 0, ca = 0;
            int cur = eval(D, cg, ca);
            if (ca >= 8 && cg < best_g) { best_g = cg; best_a = ca; }
            for (int step = 0; step < 800; step++) {
                int u = rng() % n, v = rng() % n;
                if (u == v || D.col[u] == D.col[v]) continue;
                bool uv = (D.out[u] >> v) & 1, vu = (D.out[v] >> u) & 1;
                D.rem_arc(u, v); D.rem_arc(v, u);
                int st = rng() % 3;
                if (st == 1) D.add_arc(u, v); else if (st == 2) D.add_arc(v, u);
                int ng = 0, na = 0;
                int nxt = eval(D, ng, na);
                double T = 10.0 * (1.0 - (double)step / 800.0) + 0.1;
                if (nxt <= cur || uniform_real_distribution<>(0,1)(rng) < exp((cur - nxt) / T)) {
                    cur = nxt; cg = ng; ca = na;
                    if (cg == 0) {
                        cout << "COUNTEREXAMPLE TO 5-COL BIPARTITE REMAINDER at n=" << n << " (all_qks=" << ca << ")!\n";
                        print_graph(D);
                        return 0;
                    }
                    if (ca >= 8 && cg < best_g) { best_g = cg; best_a = ca; }
                } else {
                    D.rem_arc(u, v); D.rem_arc(v, u); if (uv) D.add_arc(u, v); if (vu) D.add_arc(v, u);
                }
            }
        }
        cout << "n=" << n << ": min_bip=" << best_g << " (all_qks=" << best_a << ")\n";
    }
    return 0;
}
