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
    bool is_sf() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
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
    mt19937 rng(9999);
    // obj 0: Bipartite Remainder; obj 1: C3-free Remainder; obj 2: Out-Kernel Remainder
    const char* names[3] = {"BIPARTITE", "C3-FREE", "OUT-KERNEL"};
    for (int obj = 0; obj < 3; obj++) {
        cout << "=== Anti-Trap SA: 5-col " << names[obj] << " Remainder ===\n";
        for (int n : {12, 14, 16, 18}) {
            double best_ratio = 2.0;
            int best_good = 999999, best_all = 0;
            Digraph best_D(n);
            for (int trial = 0; trial < 30; trial++) {
                Digraph D(n);
                for (int i = 0; i < n; i++) D.col[i] = i % 5;
                double p = 0.65 + 0.35 * (trial % 4) / 3.0;
                bool digons = (trial % 3 == 2);
                // Seed from regular tournament on 5 colors + random perturbations
                for (int i = 0; i < n; i++) {
                    for (int j = i + 1; j < n; j++) {
                        if (D.col[i] == D.col[j]) continue;
                        if (uniform_real_distribution<>(0,1)(rng) < p) {
                            if (trial % 2 == 0) {
                                int d = (D.col[j] - D.col[i] + 5) % 5;
                                bool fwd = (d == 1 || d == 2);
                                if (uniform_real_distribution<>(0,1)(rng) < 0.25) fwd = !fwd;
                                if (fwd) D.add_arc(i, j); else D.add_arc(j, i);
                            } else {
                                if (digons && uniform_real_distribution<>(0,1)(rng) < 0.15) {
                                    D.add_arc(i, j); D.add_arc(j, i);
                                } else if (rng() & 1) D.add_arc(i, j);
                                else D.add_arc(j, i);
                            }
                        }
                    }
                }
                auto eval = [&](const Digraph& G, int& g_out, int& a_out) -> double {
                    vector<uint32_t> qks;
                    G.find_all_qks(qks);
                    a_out = qks.size();
                    uint32_t full = (1u << G.n) - 1u;
                    int cnt = 0;
                    for (uint32_t S : qks) {
                        uint32_t rem = full & ~G.out_closed(S);
                        bool ok = false;
                        if (obj == 0) ok = G.is_bipartite(rem);
                        else if (obj == 1) ok = !G.has_c3(rem);
                        else ok = G.has_out_kernel(rem);
                        if (ok) cnt++;
                    }
                    g_out = cnt;
                    // Ratio + penalty if a_out < 6 or not source-free
                    double pen = 0.0;
                    if (!G.is_sf()) pen += 0.5;
                    if (a_out < 6) pen += 0.1 * (6 - a_out);
                    return (double)cnt / max(1, a_out) + pen;
                };
                int cg = 0, ca = 0;
                double cur = eval(D, cg, ca);
                if (cg < best_good || (cg == best_good && ca > best_all)) {
                    best_good = cg; best_all = ca; best_ratio = (double)cg / max(1, ca); best_D = D;
                }
                for (int step = 0; step < 1000; step++) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v || D.col[u] == D.col[v]) continue;
                    bool uv = (D.out[u] >> v) & 1, vu = (D.out[v] >> u) & 1;
                    int st = rng() % (digons ? 4 : 3);
                    D.rem_arc(u, v); D.rem_arc(v, u);
                    if (st == 1) D.add_arc(u, v);
                    else if (st == 2) D.add_arc(v, u);
                    else if (st == 3) { D.add_arc(u, v); D.add_arc(v, u); }
                    int ng = 0, na = 0;
                    double nxt = eval(D, ng, na);
                    double T = 0.25 * (1.0 - (double)step / 1000.0) + 0.005;
                    if (nxt <= cur || uniform_real_distribution<>(0,1)(rng) < exp((cur - nxt) / T)) {
                        cur = nxt; cg = ng; ca = na;
                        if (cg == 0) {
                            cout << "COUNTEREXAMPLE FOUND! obj=" << names[obj] << " n=" << n
                                 << " good=0 all_qks=" << ca << "\n";
                            print_graph(D);
                            goto next_obj;
                        }
                        if ((double)cg / max(1, ca) < best_ratio) {
                            best_ratio = (double)cg / max(1, ca);
                            best_good = cg; best_all = ca; best_D = D;
                        }
                    } else {
                        D.rem_arc(u, v); D.rem_arc(v, u);
                        if (uv) D.add_arc(u, v);
                        if (vu) D.add_arc(v, u);
                    }
                }
            }
            cout << "n=" << n << ": best ratio=" << fixed << setprecision(4) << best_ratio
                 << " (good=" << best_good << "/" << best_all << ")\n";
        }
        next_obj:;
    }
    return 0;
}
