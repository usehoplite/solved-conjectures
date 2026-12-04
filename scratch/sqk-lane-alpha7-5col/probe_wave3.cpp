#include <bits/stdc++.h>
using namespace std;

static inline bool is_qr(int d) { d = (d % 7 + 7) % 7; return d == 1 || d == 2 || d == 4; }

struct Digraph {
    int n;
    uint32_t out[32], in[32], adj[32];
    int color[32];
    Digraph(int n_ = 0) : n(n_) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
        memset(adj, 0, sizeof(adj));
        memset(color, 0, sizeof(color));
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
    // Count QKs avoiding forbid_mask up to cap
    int count_qks_avoiding(uint32_t forbid_mask, int cap = 50) {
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
    uint32_t closed_out1(uint32_t S) const {
        uint32_t d1 = S, t = S;
        while (t) { int v = __builtin_ctz(t); t &= t - 1; d1 |= out[v]; }
        return d1;
    }
    void enum_max_qks(vector<uint32_t> &qks, int cap = 50000) const {
        qks.clear();
        uint32_t all = (1u << n) - 1u;
        uint32_t ladj[32], out2[32];
        for (int u = 0; u < n; ++u) {
            ladj[u] = out[u] | in[u];
            uint32_t o1 = out[u] | (1u << u), o2 = o1, t = o1;
            while (t) { int w = __builtin_ctz(t); t &= t - 1; o2 |= out[w]; }
            out2[u] = o2;
        }
        function<void(uint32_t, uint32_t, uint32_t, uint32_t)> bk = [&](uint32_t R, uint32_t P, uint32_t X, uint32_t dom) {
            if ((int)qks.size() >= cap) return;
            if (P == 0 && X == 0) { if (dom == all) qks.push_back(R); return; }
            uint32_t ux = P | X;
            int pivot = __builtin_ctz(ux);
            uint32_t cand = P & (ladj[pivot] | (1u << pivot));
            while (cand) {
                int v = __builtin_ctz(cand); cand &= cand - 1;
                uint32_t non_nbr = all & ~ladj[v] & ~(1u << v);
                bk(R | (1u << v), P & non_nbr, X & non_nbr, dom | out2[v]);
                P &= ~(1u << v); X |= (1u << v);
                if ((int)qks.size() >= cap) return;
            }
        };
        bk(0, all, 0, 0);
    }
};

uint32_t get_Ei(int i) {
    uint32_t m = 0;
    int idx[4] = {i, (i+1)%7, (i+2)%7, (i+4)%7};
    for (int k : idx) m |= (1u << (7 + k));
    return m;
}

int main() {
    mt19937 rng(999);

    // PART 1: Gradient-guided SA on Paley_7 + Q + R
    cout << "=== PART 1: Gradient SA on Paley_7 + Q + R (alpha<=7) ===\n";
    for (int r : {0, 1, 2, 3, 5}) {
        int best_k = 7;
        Digraph best_D;
        for (int rep = 0; rep < 50; ++rep) {
            int n = 14 + r;
            Digraph D(n);
            for (int i = 0; i < 7; ++i) {
                for (int j = 0; j < 7; ++j) if (is_qr(j - i)) D.add_arc(i, j);
                D.add_arc(i, 7 + i);
            }
            for (int i = 0; i < 7; ++i)
                for (int j = 0; j < 7; ++j)
                    if (rng() % 4 == 0) D.add_arc(7 + i, j);
            for (int a = 14; a < n; ++a) {
                D.add_arc(7 + rng() % 7, a);
                for (int q = 7; q < 14; ++q) {
                    if (rng() % 3 == 0) D.add_arc(a, q);
                    if (rng() % 3 == 0) D.add_arc(q, a);
                }
                for (int u = 0; u < 7; ++u) {
                    if (rng() % 4 == 0) D.add_arc(a, u);
                    if (rng() % 4 == 0) D.add_arc(u, a);
                }
            }
            if (!D.source_free() || !D.alpha_le_7()) {
                for (int a = 14; a < n; ++a)
                    for (int q = 7; q < 14; ++q) D.add_arc(q, a);
                if (!D.source_free() || !D.alpha_le_7()) continue;
            }
            auto eval = [&](Digraph &G) -> pair<int, int> {
                int k = 0, tot = 0;
                for (int i = 0; i < 7; ++i) {
                    int c = G.count_qks_avoiding(get_Ei(i), 20);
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
                for (int q = 7; q < 14; ++q) { arcs.push_back({a, q}); arcs.push_back({q, a}); }
                for (int u = 0; u < 7; ++u) { arcs.push_back({a, u}); arcs.push_back({u, a}); }
                for (int b = 14; b < n; ++b) if (a != b) arcs.push_back({a, b});
            }
            int steps = 600;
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
                double temp = 30.0 * (1.0 - (double)st / steps) + 1.0;
                if (nscore <= cur_score || uniform_real_distribution<double>(0,1)(rng) < exp((cur_score - nscore)/temp)) {
                    cur_score = nscore;
                } else {
                    if (had) D.add_arc(u, v); else D.del_arc(u, v);
                }
            }
        }
        cout << "r=" << r << " (n=" << 14+r << "): min_avoidable_kings = " << best_k << "/7\n";
        if (best_k <= 3) {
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

    // PART 2: SA on 5-colorable: can EVERY 5-colorable H have a Pair-Split (S1, S2) where S1 1-dominates 2 colors?
    cout << "\n=== PART 2: SA Attack on 5-Colorable '2-Color S1 + S2' Pair-Split ===\n";
    for (int n : {10, 12}) {
        int fail_2col = 0, fail_any = 0;
        for (int rep = 0; rep < 40; ++rep) {
            Digraph G(n);
            for (int i = 0; i < n; ++i) G.color[i] = i % 5;
            uint32_t cmask[5] = {0};
            for (int i = 0; i < n; ++i) cmask[G.color[i]] |= (1u << i);
            vector<pair<int,int>> pairs;
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (G.color[i] != G.color[j]) pairs.push_back({i, j});
            for (auto [u, v] : pairs) {
                if (rng() & 1) G.add_arc(u, v); else G.add_arc(v, u);
            }
            auto eval5 = [&](const Digraph &H) -> pair<int, int> {
                vector<uint32_t> qks;
                H.enum_max_qks(qks, 30000);
                uint32_t all = (1u << H.n) - 1u;
                vector<uint32_t> cov;
                for (uint32_t S : qks) cov.push_back(H.closed_out1(S));
                sort(cov.begin(), cov.end());
                cov.erase(unique(cov.begin(), cov.end()), cov.end());
                int p_any = 0, p_2col = 0;
                for (int i = 0; i < (int)cov.size(); ++i) {
                    bool has2 = false;
                    for (int c1 = 0; c1 < 5 && !has2; ++c1)
                        for (int c2 = c1 + 1; c2 < 5; ++c2)
                            if (((cmask[c1] | cmask[c2]) & cov[i]) == (cmask[c1] | cmask[c2])) has2 = true;
                    for (int j = i; j < (int)cov.size(); ++j) {
                        if ((cov[i] | cov[j]) == all) {
                            p_any++;
                            bool has2j = has2;
                            if (!has2j) {
                                for (int c1 = 0; c1 < 5 && !has2j; ++c1)
                                    for (int c2 = c1 + 1; c2 < 5; ++c2)
                                        if (((cmask[c1] | cmask[c2]) & cov[j]) == (cmask[c1] | cmask[c2])) has2j = true;
                            }
                            if (has2j) p_2col++;
                        }
                    }
                }
                return {p_any, p_2col};
            };
            auto [ca, c2] = eval5(G);
            int cur_score = c2 * 100 + ca;
            for (int st = 0; st < 300; ++st) {
                auto [u, v] = pairs[rng() % pairs.size()];
                bool uv = G.has_arc(u, v);
                if (uv) { G.del_arc(u, v); G.add_arc(v, u); }
                else { G.del_arc(v, u); G.add_arc(u, v); }
                auto [na, n2] = eval5(G);
                if (na == 0) { fail_any++; break; }
                if (n2 == 0) { fail_2col++; break; }
                int nscore = n2 * 100 + na;
                double temp = 10.0 * (1.0 - (double)st / 300) + 0.2;
                if (nscore <= cur_score || uniform_real_distribution<double>(0,1)(rng) < exp((cur_score - nscore)/temp))
                    cur_score = nscore;
                else {
                    if (uv) { G.del_arc(v, u); G.add_arc(u, v); }
                    else { G.del_arc(u, v); G.add_arc(v, u); }
                }
            }
        }
        cout << "5-col n=" << n << ": fail_any=" << fail_any << ", fail_2col_S1=" << fail_2col << "\n";
    }

    // PART 3: Structured 5-chromatic: Mycielski M_5 (23 vertices, chi=5)
    cout << "\n=== PART 3: Mycielski M_5 (23 vertices, chi=5) ===\n";
    // M_3 = C_5 (5v), M_4 = Grotzsch (11v), M_5 = 23v
    auto build_mycielski = [](const vector<pair<int,int>> &E, int n) {
        // vertices 0..n-1: old; n..2n-1: shadows; 2n: apex
        vector<pair<int,int>> NE = E;
        for (auto [u, v] : E) {
            NE.push_back({u, n + v});
            NE.push_back({v, n + u});
        }
        for (int i = 0; i < n; ++i) NE.push_back({n + i, 2 * n});
        return make_pair(NE, 2 * n + 1);
    };
    vector<pair<int,int>> E3 = {{0,1},{1,2},{2,3},{3,4},{4,0}};
    auto [E4, n4] = build_mycielski(E3, 5);
    auto [E5, n5] = build_mycielski(E4, n4);
    int m5_fail = 0;
    for (int tr = 0; tr < 15; ++tr) {
        Digraph G(n5);
        for (auto [u, v] : E5) {
            if (rng() & 1) G.add_arc(u, v); else G.add_arc(v, u);
        }
        vector<uint32_t> qks;
        G.enum_max_qks(qks, 50000);
        uint32_t all = (1u << n5) - 1u;
        vector<uint32_t> cov;
        for (uint32_t S : qks) cov.push_back(G.closed_out1(S));
        sort(cov.begin(), cov.end());
        cov.erase(unique(cov.begin(), cov.end()), cov.end());
        bool ok = false;
        for (int i = 0; i < (int)cov.size() && !ok; ++i)
            for (int j = i; j < (int)cov.size(); ++j)
                if ((cov[i] | cov[j]) == all) { ok = true; break; }
        if (!ok) m5_fail++;
    }
    cout << "Mycielski M_5 (23v, chi=5) 15 random orientations: Pair-Split failures = " << m5_fail << "\n";
    return 0;
}
