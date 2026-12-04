#include <bits/stdc++.h>
using namespace std;

static inline bool is_qr(int d) {
    d = (d % 7 + 7) % 7;
    return d == 1 || d == 2 || d == 4;
}

struct Digraph {
    int n;
    uint32_t out[32];
    uint32_t in[32];
    uint32_t adj_undir[32];

    Digraph(int n_ = 0) : n(n_) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
        memset(adj_undir, 0, sizeof(adj_undir));
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool has_arc(int u, int v) const {
        return (out[u] >> v) & 1u;
    }
    bool source_free() const {
        for (int i = 0; i < n; ++i)
            if (in[i] == 0) return false;
        return true;
    }
    void build_undir() {
        for (int i = 0; i < n; ++i) adj_undir[i] = out[i] | in[i];
    }
    bool has_is_of_size(int k, uint32_t cand) const {
        if (k == 0) return true;
        if (__builtin_popcount(cand) < k) return false;
        int v = __builtin_ctz(cand);
        uint32_t rest = cand & ~(1u << v);
        if (has_is_of_size(k - 1, rest & ~adj_undir[v])) return true;
        return has_is_of_size(k, rest);
    }
    bool alpha_le_7() {
        build_undir();
        uint32_t all = (n == 32) ? ~0u : ((1u << n) - 1u);
        return !has_is_of_size(8, all);
    }
    uint32_t closed_out2(uint32_t S) const {
        uint32_t d1 = S, tmp = S;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            d1 |= out[v];
        }
        uint32_t d2 = d1;
        tmp = d1;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            d2 |= out[v];
        }
        return d2;
    }
    bool exists_qk_avoiding(uint32_t forbid_mask, uint32_t req_mask, uint32_t &found_F) {
        build_undir();
        uint32_t all = (1u << n) - 1u;
        if (req_mask & forbid_mask) return false;
        uint32_t tmp = req_mask, req_adj = 0;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            if (adj_undir[v] & req_mask) return false;
            req_adj |= adj_undir[v];
        }
        uint32_t allowed = all & ~forbid_mask & ~req_mask & ~req_adj;
        uint32_t in2[32];
        for (int u = 0; u < n; ++u) {
            uint32_t r1 = in[u] | (1u << u), r2 = r1, t = r1;
            while (t) { int w = __builtin_ctz(t); t &= t - 1; r2 |= in[w]; }
            in2[u] = r2;
        }
        function<bool(uint32_t, uint32_t, uint32_t)> dfs = [&](uint32_t S, uint32_t cand, uint32_t dom) -> bool {
            uint32_t uncov = all & ~dom;
            if (uncov == 0) { found_F = S; return true; }
            int best_u = -1, best_cnt = 100;
            uint32_t t = uncov;
            while (t) {
                int u = __builtin_ctz(t); t &= t - 1;
                int c = __builtin_popcount(cand & in2[u]);
                if (c == 0) return false;
                if (c < best_cnt) { best_cnt = c; best_u = u; if (c == 1) break; }
            }
            uint32_t opts = cand & in2[best_u];
            while (opts) {
                int v = __builtin_ctz(opts); opts &= opts - 1;
                uint32_t nS = S | (1u << v);
                uint32_t ncand = cand & ~adj_undir[v] & ~(1u << v);
                uint32_t v1 = (1u << v) | out[v], v2 = v1, tv = out[v];
                while (tv) { int w = __builtin_ctz(tv); tv &= tv - 1; v2 |= out[w]; }
                if (dfs(nS, ncand, dom | v2)) return true;
                cand &= ~(1u << v);
            }
            return false;
        };
        return dfs(req_mask, allowed, closed_out2(req_mask));
    }
};

uint32_t get_Ei(int i) {
    uint32_t m = 0;
    int idx[4] = {i, (i+1)%7, (i+2)%7, (i+4)%7};
    for (int k : idx) m |= (1u << (7 + k));
    return m;
}

Digraph make_base_paley7(int r, mt19937 &rng, double p_back, double p_rq, double p_ru, double p_rr) {
    int n = 14 + r;
    Digraph D(n);
    for (int i = 0; i < 7; ++i) {
        for (int j = 0; j < 7; ++j)
            if (is_qr(j - i)) D.add_arc(i, j);
        D.add_arc(i, 7 + i);
    }
    uniform_real_distribution<double> U(0.0, 1.0);
    for (int i = 0; i < 7; ++i)
        for (int j = 0; j < 7; ++j)
            if (U(rng) < p_back) D.add_arc(7 + i, j);
    for (int a = 14; a < n; ++a) {
        for (int q = 7; q < 14; ++q) {
            if (U(rng) < p_rq) D.add_arc(a, q);
            if (U(rng) < p_rq) D.add_arc(q, a);
        }
        for (int u = 0; u < 7; ++u) {
            if (U(rng) < p_ru) D.add_arc(a, u);
            if (U(rng) < p_ru) D.add_arc(u, a);
        }
        for (int b = 14; b < n; ++b) {
            if (a != b && U(rng) < p_rr) D.add_arc(a, b);
        }
    }
    return D;
}

struct KingStats {
    int any_avoid = 0;
    int ui_avoid = 0;
    int zi_empty = 0;
};

KingStats eval_kings(Digraph &D) {
    KingStats st;
    uint32_t all = (1u << D.n) - 1u;
    for (int i = 0; i < 7; ++i) {
        uint32_t Ei = get_Ei(i);
        uint32_t F = 0;
        bool has_ui = D.exists_qk_avoiding(Ei, 1u << i, F);
        if (has_ui) {
            st.ui_avoid++;
            st.any_avoid++;
        } else {
            if (D.exists_qk_avoiding(Ei, 0, F)) st.any_avoid++;
        }
        uint32_t Wi = all & ~D.closed_out2(1u << i);
        uint32_t Zi = Wi & D.in[i];
        if (Zi == 0) st.zi_empty++;
    }
    return st;
}

int main() {
    mt19937 rng(42);
    cout << "=== SA Attack on Paley_7 + Q + R (with and without alpha<=7) ===\n";
    for (int enforce_alpha : {1, 0}) {
        cout << "\n--- enforce_alpha = " << enforce_alpha << " ---\n";
        for (int r : {1, 2, 3, 4, 5, 7, 10}) {
            int best_any = 7, best_ui = 7, best_zi = 7;
            Digraph best_D;
            int restarts = (r <= 5) ? 40 : 20;
            int steps = (r <= 5) ? 600 : 300;
            for (int rep = 0; rep < restarts; ++rep) {
                Digraph D;
                bool ok = false;
                for (int tries = 0; tries < 200; ++tries) {
                    D = make_base_paley7(r, rng, 0.25, 0.35, 0.25, 0.25);
                    if (D.source_free() && (!enforce_alpha || D.alpha_le_7())) {
                        ok = true; break;
                    }
                }
                if (!ok) {
                    D = make_base_paley7(r, rng, 0.2, 0.0, 0.0, 0.2);
                    for (int a = 14; a < 14 + r; ++a) {
                        D.add_arc(0, a);
                        for (int q = 7; q < 14; ++q) {
                            if (rng() & 1) D.add_arc(a, q); else D.add_arc(q, a);
                        }
                    }
                    if (!D.source_free() || (enforce_alpha && !D.alpha_le_7())) continue;
                }
                KingStats cur = eval_kings(D);
                int cur_score = cur.any_avoid * 100 + cur.ui_avoid * 10 + cur.zi_empty;
                auto update_best = [&](const KingStats &st, const Digraph &G) {
                    if (st.any_avoid < best_any) { best_any = st.any_avoid; best_D = G; }
                    if (st.ui_avoid < best_ui) best_ui = st.ui_avoid;
                    if (st.zi_empty < best_zi) best_zi = st.zi_empty;
                };
                update_best(cur, D);

                vector<pair<int,int>> arcs;
                for (int q = 7; q < 14; ++q)
                    for (int u = 0; u < 7; ++u) arcs.push_back({q, u});
                for (int a = 14; a < D.n; ++a) {
                    for (int q = 7; q < 14; ++q) { arcs.push_back({a, q}); arcs.push_back({q, a}); }
                    for (int u = 0; u < 7; ++u) { arcs.push_back({a, u}); arcs.push_back({u, a}); }
                    for (int b = 14; b < D.n; ++b) if (a != b) arcs.push_back({a, b});
                }

                for (int step = 0; step < steps; ++step) {
                    auto [u, v] = arcs[rng() % arcs.size()];
                    bool had = D.has_arc(u, v);
                    if (had) D.del_arc(u, v); else D.add_arc(u, v);

                    if (!D.source_free() || (enforce_alpha && !D.alpha_le_7())) {
                        if (had) D.add_arc(u, v); else D.del_arc(u, v);
                        continue;
                    }
                    KingStats nxt = eval_kings(D);
                    int nxt_score = nxt.any_avoid * 100 + nxt.ui_avoid * 10 + nxt.zi_empty;
                    update_best(nxt, D);
                    double temp = 15.0 * (1.0 - (double)step / steps) + 0.5;
                    if (nxt_score <= cur_score || uniform_real_distribution<double>(0,1)(rng) < exp((cur_score - nxt_score)/temp)) {
                        cur = nxt; cur_score = nxt_score;
                    } else {
                        if (had) D.add_arc(u, v); else D.del_arc(u, v);
                    }
                }
            }
            cout << "r=" << r << " (n=" << 14+r << "): min_any_avoid=" << best_any
                 << "/7, min_ui_avoid=" << best_ui << "/7, min_zi_empty=" << best_zi << "/7\n";
            if (best_any <= 1) {
                cout << "  FOUND COUNTEREXAMPLE TO >=2 KINGS AVOIDABLE! Printing arcs:\n";
                for (int u = 0; u < best_D.n; ++u) {
                    for (int v = 0; v < best_D.n; ++v)
                        if (best_D.has_arc(u, v) && !(u < 7 && v < 7) && !(u < 7 && v == 7 + u))
                            cout << "(" << u << "->" << v << ") ";
                }
                cout << "\n";
            }
        }
    }
    return 0;
}
