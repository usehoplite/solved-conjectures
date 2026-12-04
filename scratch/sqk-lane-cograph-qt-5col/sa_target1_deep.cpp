#include <bits/stdc++.h>
using namespace std;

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
            if (solve_ok(uncov & ~(out[u] | (1u << u)), cand & ~(out[u] | in[u] | (1u << u))))
                return true;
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
    // Check if M has any directed C3 (oriented or with digons? For oriented, u->v->w->u)
    bool has_c3(uint32_t M) const {
        uint32_t m = M;
        while (m) {
            int u = __builtin_ctz(m); m &= m - 1;
            uint32_t n1 = out[u] & M;
            while (n1) {
                int v = __builtin_ctz(n1); n1 &= n1 - 1;
                if (out[v] & in[u] & M) return true;
            }
        }
        return false;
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
    for (int u = 0; u < D.n; u++) {
        for (int v = 0; v < D.n; v++) {
            if ((D.out[u] >> v) & 1) {
                if (!first) cout << ",";
                cout << "(" << u << "," << v << ")";
                first = false;
            }
        }
    }
    cout << "]\n";
}

int main() {
    mt19937 rng(2026);
    // Attack objective 0: minimize bip_qks (5-col Bipartite Remainder)
    // Attack objective 1: minimize outk_qks (5-col Out-Kernel Remainder)
    for (int obj = 0; obj < 2; obj++) {
        cout << "=== Attacking 5-col " << (obj == 0 ? "BIPARTITE" : "OUT-KERNEL") << " Remainder ===\n";
        for (int n : {11, 13, 15, 17, 19}) {
            int best_val = 999999;
            int best_all = 0;
            Digraph best_D(n);
            for (int trial = 0; trial < 40; trial++) {
                Digraph D(n);
                for (int i = 0; i < n; i++) D.col[i] = i % 5;
                double p = 0.5 + 0.45 * (trial % 4) / 3.0;
                bool digons = (trial % 2 == 1);
                for (int i = 0; i < n; i++) {
                    for (int j = i + 1; j < n; j++) {
                        if (D.col[i] == D.col[j]) continue;
                        if (uniform_real_distribution<>(0,1)(rng) < p) {
                            if (digons && uniform_real_distribution<>(0,1)(rng) < 0.2) {
                                D.add_arc(i, j); D.add_arc(j, i);
                            } else if (rng() & 1) D.add_arc(i, j);
                            else D.add_arc(j, i);
                        }
                    }
                }
                auto score = [&](const Digraph& G, int& out_all) -> int {
                    vector<uint32_t> qks;
                    G.find_all_qks(qks);
                    out_all = qks.size();
                    uint32_t full = (1u << G.n) - 1u;
                    int cnt = 0;
                    for (uint32_t S : qks) {
                        uint32_t rem = full & ~G.out_closed(S);
                        if (obj == 0) { if (G.is_bipartite(rem)) cnt++; }
                        else { if (G.has_out_kernel(rem)) cnt++; }
                    }
                    return cnt;
                };
                int cur_all = 0;
                int cur = score(D, cur_all);
                if (cur < best_val) { best_val = cur; best_all = cur_all; best_D = D; }
                for (int step = 0; step < 1200; step++) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v || D.col[u] == D.col[v]) continue;
                    bool uv = (D.out[u] >> v) & 1, vu = (D.out[v] >> u) & 1;
                    int st = rng() % (digons ? 4 : 3);
                    D.rem_arc(u, v); D.rem_arc(v, u);
                    if (st == 1) D.add_arc(u, v);
                    else if (st == 2) D.add_arc(v, u);
                    else if (st == 3) { D.add_arc(u, v); D.add_arc(v, u); }
                    int nxt_all = 0;
                    int nxt = score(D, nxt_all);
                    double T = 3.0 * (1.0 - (double)step / 1200.0) + 0.05;
                    if (nxt <= cur || uniform_real_distribution<>(0,1)(rng) < exp((cur - nxt) / T)) {
                        cur = nxt; cur_all = nxt_all;
                        if (cur < best_val) { best_val = cur; best_all = cur_all; best_D = D; }
                    } else {
                        D.rem_arc(u, v); D.rem_arc(v, u);
                        if (uv) D.add_arc(u, v);
                        if (vu) D.add_arc(v, u);
                    }
                    if (best_val == 0) {
                        cout << "COUNTEREXAMPLE FOUND! obj=" << obj << " n=" << n << " all_qks=" << best_all << "\n";
                        print_graph(best_D);
                        goto next_obj;
                    }
                }
            }
            cout << "n=" << n << ": min_good=" << best_val << " (all_qks=" << best_all << ")\n";
        }
        next_obj:;
    }
    return 0;
}
