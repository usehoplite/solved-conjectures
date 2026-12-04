#include <bits/stdc++.h>
using namespace std;

static inline bool is_qr(int d) { d = (d % 7 + 7) % 7; return d == 1 || d == 2 || d == 4; }

struct Digraph {
    int n;
    uint32_t out[32], in[32], adj[32];
    Digraph(int n_ = 0) : n(n_) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
        memset(adj, 0, sizeof(adj));
    }
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    void build_undir() { for (int i = 0; i < n; ++i) adj[i] = out[i] | in[i]; }
    bool has_is(int k, uint32_t cand) const {
        if (k == 0) return true;
        if (__builtin_popcount(cand) < k) return false;
        int v = __builtin_ctz(cand);
        uint32_t rest = cand & ~(1u << v);
        if (has_is(k - 1, rest & ~adj[v])) return true;
        return has_is(k, rest);
    }
    bool alpha_le_7() { build_undir(); return !has_is(8, (1u << n) - 1u); }
    int count_qks_avoiding(uint32_t forbid_mask, int cap = 20) {
        build_undir();
        uint32_t all = (1u << n) - 1u;
        uint32_t allowed = all & ~forbid_mask;
        uint32_t in2[32], out2[32];
        for (int u = 0; u < n; ++u) {
            uint32_t r1 = in[u] | (1u << u), r2 = r1, t = r1;
            while (t) { int w = __builtin_ctz(t); t &= t - 1; r2 |= in[w]; }
            in2[u] = r2;
            uint32_t o1 = out[u] | (1u << u), o2 = o1; t = o1;
            while (t) { int w = __builtin_ctz(t); t &= t - 1; o2 |= out[w]; }
            out2[u] = o2;
        }
        int cnt = 0;
        function<void(uint32_t, uint32_t)> dfs = [&](uint32_t cand, uint32_t dom) {
            if (cnt >= cap) return;
            uint32_t uncov = all & ~dom;
            if (uncov == 0) { cnt++; return; }
            int best_u = -1, best_cnt = 100;
            uint32_t t = uncov;
            while (t) {
                int u = __builtin_ctz(t); t &= t - 1;
                int c = __builtin_popcount(cand & in2[u]);
                if (c == 0) return;
                if (c < best_cnt) { best_cnt = c; best_u = u; if (c == 1) break; }
            }
            uint32_t opts = cand & in2[best_u];
            while (opts) {
                int v = __builtin_ctz(opts); opts &= opts - 1;
                dfs(cand & ~adj[v] & ~(1u << v), dom | out2[v]);
                cand &= ~(1u << v);
                if (cnt >= cap) return;
            }
        };
        dfs(allowed, 0);
        return cnt;
    }
};

uint32_t get_Ei(int i) {
    uint32_t m = 0;
    int idx[4] = {i, (i+1)%7, (i+2)%7, (i+4)%7};
    for (int k : idx) m |= (1u << (7 + k));
    return m;
}

int main() {
    mt19937 rng(314159);
    cout << "=== Focused SA on Type-IN Only (N+(R) cap Q = empty, alpha<=7) ===\n";
    for (int r : {1, 2, 3, 4, 5, 7}) {
        int best_k = 7;
        Digraph best_D;
        int restarts = (r <= 4) ? 60 : 30;
        int steps = (r <= 4) ? 1000 : 600;
        for (int rep = 0; rep < restarts; ++rep) {
            int n = 14 + r;
            Digraph D(n);
            for (int i = 0; i < 7; ++i) {
                for (int j = 0; j < 7; ++j) if (is_qr(j - i)) D.add_arc(i, j);
                D.add_arc(i, 7 + i);
            }
            // Random Q -> U back-arcs
            for (int q = 7; q < 14; ++q)
                for (int u = 0; u < 7; ++u)
                    if (rng() % 5 == 0) D.add_arc(q, u);
            // R_in: Q -> R (no R -> Q!), R <-> U, R <-> R
            for (int a = 14; a < n; ++a) {
                // Ensure adjacency to Q via Q -> a
                for (int q = 7; q < 14; ++q)
                    if (rng() % 2 == 0) D.add_arc(q, a);
                D.add_arc(7 + (a % 7), a);
                for (int u = 0; u < 7; ++u) {
                    if (rng() % 4 == 0) D.add_arc(a, u);
                    if (rng() % 4 == 0) D.add_arc(u, a);
                }
                for (int b = 14; b < n; ++b)
                    if (a != b && rng() % 4 == 0) D.add_arc(a, b);
            }
            if (!D.source_free() || !D.alpha_le_7()) {
                for (int a = 14; a < n; ++a)
                    for (int q = 7; q < 14; ++q) D.add_arc(q, a);
                if (!D.source_free() || !D.alpha_le_7()) continue;
            }
            auto eval = [&](Digraph &G) -> pair<int, int> {
                int k = 0, tot = 0;
                for (int i = 0; i < 7; ++i) {
                    int c = G.count_qks_avoiding(get_Ei(i), 15);
                    if (c > 0) k++;
                    tot += c;
                }
                return {k, tot};
            };
            auto [ck, ct] = eval(D);
            int cur_score = ck * 200 + ct;
            if (ck < best_k) { best_k = ck; best_D = D; }

            vector<pair<int,int>> arcs;
            for (int q = 7; q < 14; ++q)
                for (int u = 0; u < 7; ++u) arcs.push_back({q, u});
            for (int a = 14; a < n; ++a) {
                for (int q = 7; q < 14; ++q) arcs.push_back({q, a}); // ONLY Q -> R!
                for (int u = 0; u < 7; ++u) { arcs.push_back({a, u}); arcs.push_back({u, a}); }
                for (int b = 14; b < n; ++b) if (a != b) arcs.push_back({a, b});
            }
            for (int st = 0; st < steps; ++st) {
                auto [u, v] = arcs[rng() % arcs.size()];
                bool had = D.has_arc(u, v);
                if (had) D.del_arc(u, v); else D.add_arc(u, v);
                if (!D.source_free() || !D.alpha_le_7()) {
                    if (had) D.add_arc(u, v); else D.del_arc(u, v);
                    continue;
                }
                auto [nk, nt] = eval(D);
                int nscore = nk * 200 + nt;
                if (nk < best_k) { best_k = nk; best_D = D; }
                double temp = 25.0 * (1.0 - (double)st / steps) + 0.5;
                if (nscore <= cur_score || uniform_real_distribution<double>(0,1)(rng) < exp((cur_score - nscore)/temp))
                    cur_score = nscore;
                else {
                    if (had) D.add_arc(u, v); else D.del_arc(u, v);
                }
            }
        }
        cout << "r_in=" << r << " (n=" << 14+r << "): min_avoidable_kings = " << best_k << "/7\n";
        if (best_k <= 2) {
            cout << "  Avoidable kings: ";
            for (int i = 0; i < 7; ++i)
                if (best_D.count_qks_avoiding(get_Ei(i), 1) > 0) cout << "u" << i << " ";
            cout << "\n  Extra arcs: ";
            for (int u = 0; u < best_D.n; ++u)
                for (int v = 0; v < best_D.n; ++v)
                    if (best_D.has_arc(u, v) && !(u < 7 && v < 7) && !(u < 7 && v == 7 + u))
                        cout << "(" << u << "->" << v << ") ";
            cout << "\n";
        }
    }
    return 0;
}
