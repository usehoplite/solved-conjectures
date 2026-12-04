#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    void remove_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    bool is_sink_free() const {
        for (int i = 0; i < n; ++i) if (out[i] == 0) return false;
        return true;
    }
    bool is_oriented() const {
        for (int i = 0; i < n; ++i)
            if (out[i] & in[i]) return false;
        return true;
    }
    int max_in_deg() const {
        int d = 0;
        for (int i = 0; i < n; ++i) d = max(d, __builtin_popcountll(in[i]));
        return d;
    }
    int max_out_deg() const {
        int d = 0;
        for (int i = 0; i < n; ++i) d = max(d, __builtin_popcountll(out[i]));
        return d;
    }
};

int pure_margin_is(const Digraph& D, uint64_t I) {
    uint64_t all = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1);
    uint64_t NpI = I;
    uint64_t tmp = I;
    while (tmp) {
        int u = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        NpI |= D.out[u];
    }
    uint64_t rem = all & ~NpI;
    uint64_t S = 0;
    tmp = rem;
    while (tmp) {
        int s = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        if ((D.in[s] & ~NpI) == 0) S |= (1ULL << s);
    }
    uint64_t NoutS = 0;
    tmp = S;
    while (tmp) {
        int s = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        NoutS |= D.out[s];
    }
    uint64_t U = NpI | S | NoutS;
    uint64_t I_rem = I & ~NoutS;
    return __builtin_popcountll(U) - 2 * (__builtin_popcountll(S) + __builtin_popcountll(I_rem));
}

int peel_margin_is(const Digraph& D, uint64_t I) {
    uint64_t all = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1);
    uint64_t NpI = I;
    uint64_t tmp = I;
    while (tmp) {
        int u = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        NpI |= D.out[u];
    }
    uint64_t rem = all & ~NpI;
    uint64_t S = 0;
    tmp = rem;
    while (tmp) {
        int s = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        if ((D.in[s] & ~NpI) == 0) S |= (1ULL << s);
    }
    uint64_t NoutS = 0;
    tmp = S;
    while (tmp) {
        int s = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        NoutS |= D.out[s];
    }
    uint64_t U = NpI | S | NoutS;
    uint64_t H = all & ~U;
    uint64_t Qpeel = 0;
    uint64_t NoutQpeel = 0;
    while (H) {
        uint64_t srcs = 0;
        uint64_t t = H;
        while (t) {
            int v = __builtin_ctzll(t);
            t &= t - 1;
            if ((D.in[v] & H) == 0) srcs |= (1ULL << v);
        }
        if (srcs == 0) break;
        uint64_t iso = 0;
        t = srcs;
        while (t) {
            int v = __builtin_ctzll(t);
            t &= t - 1;
            if ((D.out[v] & H) == 0) iso |= (1ULL << v);
        }
        if (iso) {
            H &= ~iso;
            continue;
        }
        int best_v = -1, best_score = -1;
        uint64_t I_rem = I & ~(NoutS | NoutQpeel);
        t = srcs;
        while (t) {
            int v = __builtin_ctzll(t);
            t &= t - 1;
            int sc = __builtin_popcountll(D.out[v] & H) + 2 * __builtin_popcountll(D.out[v] & I_rem);
            if (sc > best_score) { best_score = sc; best_v = v; }
        }
        Qpeel |= (1ULL << best_v);
        NoutQpeel |= D.out[best_v];
        H &= ~((1ULL << best_v) | (D.out[best_v] & H));
    }
    int removed = D.n - __builtin_popcountll(H);
    uint64_t I_final = I & ~(NoutS | NoutQpeel);
    int q_added = __builtin_popcountll(S) + __builtin_popcountll(Qpeel) + __builtin_popcountll(I_final);
    return removed - 2 * q_added;
}

int pure_margin_arc(const Digraph& D, int u, int v) {
    uint64_t all = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1);
    uint64_t X = (1ULL << u) | (1ULL << v);
    uint64_t NpX = X | D.out[u] | D.out[v];
    uint64_t rem = all & ~NpX;
    uint64_t S = 0;
    uint64_t tmp = rem;
    while (tmp) {
        int s = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        if ((D.in[s] & ~NpX) == 0) S |= (1ULL << s);
    }
    uint64_t NoutS = 0;
    tmp = S;
    while (tmp) {
        int s = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        NoutS |= D.out[s];
    }
    uint64_t U = NpX | S | NoutS;
    int aX = ((X & ~NoutS) == 0) ? 0 : 1;
    return __builtin_popcountll(U) - 2 * (__builtin_popcountll(S) + aX);
}

struct EvalResult {
    int best_t1, best_t2_is, best_t2_arc, best_t3_is, best_peel_t1, best_peel_t2;
};

EvalResult eval_t123(const Digraph& D, bool do_t3 = true) {
    EvalResult res{-999, -999, -999, -999, -999, -999};
    int n = D.n;
    for (int i = 0; i < n; ++i) {
        uint64_t m1 = 1ULL << i;
        res.best_t1 = max(res.best_t1, pure_margin_is(D, m1));
        res.best_peel_t1 = max(res.best_peel_t1, peel_margin_is(D, m1));
    }
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            if (!D.has_arc(i, j) && !D.has_arc(j, i)) {
                uint64_t m2 = (1ULL << i) | (1ULL << j);
                res.best_t2_is = max(res.best_t2_is, pure_margin_is(D, m2));
                res.best_peel_t2 = max(res.best_peel_t2, peel_margin_is(D, m2));
            }
            if (D.has_arc(i, j)) res.best_t2_arc = max(res.best_t2_arc, pure_margin_arc(D, i, j));
            if (D.has_arc(j, i)) res.best_t2_arc = max(res.best_t2_arc, pure_margin_arc(D, j, i));
        }
    }
    if (do_t3) {
        for (int i = 0; i < n; ++i) {
            uint64_t adj_i = D.out[i] | D.in[i];
            for (int j = i + 1; j < n; ++j) {
                if ((adj_i >> j) & 1ULL) continue;
                uint64_t adj_ij = adj_i | D.out[j] | D.in[j];
                for (int k = j + 1; k < n; ++k) {
                    if ((adj_ij >> k) & 1ULL) continue;
                    uint64_t m3 = (1ULL << i) | (1ULL << j) | (1ULL << k);
                    res.best_t3_is = max(res.best_t3_is, pure_margin_is(D, m3));
                }
            }
        }
    }
    return res;
}

void dfs_all_is(const Digraph& D, int idx, uint64_t cur, uint64_t avail,
                int& best_pure, uint64_t& best_mask, bool stop_at_zero, int max_size = 64) {
    if (stop_at_zero && best_pure >= 0) return;
    if (cur != 0) {
        int m = pure_margin_is(D, cur);
        if (m > best_pure) {
            best_pure = m;
            best_mask = cur;
            if (stop_at_zero && best_pure >= 0) return;
        }
    }
    if (__builtin_popcountll(cur) >= max_size) return;
    uint64_t cand = avail & (~0ULL << idx);
    while (cand) {
        int v = __builtin_ctzll(cand);
        cand &= cand - 1;
        uint64_t next_avail = avail & ~((1ULL << v) | D.out[v] | D.in[v]);
        dfs_all_is(D, v + 1, cur | (1ULL << v), next_avail, best_pure, best_mask, stop_at_zero, max_size);
        if (stop_at_zero && best_pure >= 0) return;
    }
}

Digraph build_ck_im_partner(int k, int m, int q, bool sparse_out = false) {
    int n = k * (m + q);
    Digraph D(n);
    auto base = [&](int g, int r) { return g * m + r; };
    auto part = [&](int g, int j) { return k * m + g * q + j; };
    for (int g = 0; g < k; ++g) {
        int g1 = (g + 1) % k;
        int g2 = (g + 2) % k;
        for (int r = 0; r < m; ++r)
            for (int r2 = 0; r2 < m; ++r2)
                D.add_arc(base(g, r), base(g1, r2));
        for (int r = 0; r < m; ++r)
            for (int j = 0; j < q; ++j)
                D.add_arc(base(g1, r), part(g, j));
        for (int j = 0; j < q; ++j) {
            if (sparse_out) {
                D.add_arc(part(g, j), base(g2, j % m));
            } else {
                for (int r = 0; r < m; ++r)
                    D.add_arc(part(g, j), base(g2, r));
            }
        }
    }
    return D;
}

int main() {
    cout << "=== Testing C_k[I_m] + q-partner family ===" << endl;
    for (int k : {3, 4, 5}) {
        for (int m = 1; m <= 4; ++m) {
            for (int q : {2 * m, 2 * m + 1, 3 * m}) {
                int n = k * (m + q);
                if (n > 60) continue;
                for (bool sp : {false, true}) {
                    Digraph D = build_ck_im_partner(k, m, q, sp);
                    auto r = eval_t123(D, n <= 40);
                    int best_any = -999;
                    uint64_t best_mask = 0;
                    if (n <= 28) {
                        dfs_all_is(D, 0, 0, (1ULL << n) - 1, best_any, best_mask, true, n);
                    }
                    if (r.best_t2_is < 0 || r.best_t3_is < 0 || (n <= 28 && best_any < 0)) {
                        cout << "C_" << k << "[I_" << m << "]+q=" << q << (sp ? "(sp)" : "(dn)")
                             << " n=" << n << " ori=" << D.is_oriented()
                             << " D-=" << D.max_in_deg() << " D+=" << D.max_out_deg()
                             << " | t1=" << r.best_t1
                             << " t2_is=" << r.best_t2_is
                             << " t2_arc=" << r.best_t2_arc
                             << " t3_is=" << r.best_t3_is
                             << " peel1=" << r.best_peel_t1
                             << " peel2=" << r.best_peel_t2;
                        if (n <= 28) cout << " any_IS=" << best_any << "(|I|=" << __builtin_popcountll(best_mask) << ")";
                        cout << endl;
                    }
                }
            }
        }
    }

    mt19937_64 rng(42);
    auto run_sa = [&](int n, bool oriented, int target_mode, int restarts, int steps) {
        int global_best = 999;
        Digraph best_D(n);
        for (int rep = 0; rep < restarts; ++rep) {
            Digraph D(n);
            for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
            for (int i = 0; i < n; ++i) {
                for (int j = 0; j < n; ++j) {
                    if (i == j || D.has_arc(i, j)) continue;
                    if (oriented && D.has_arc(j, i)) continue;
                    if (rng() % 4 == 0) D.add_arc(i, j);
                }
            }
            auto score = [&](const Digraph& G) -> int {
                if (target_mode == 2) {
                    auto r = eval_t123(G, false);
                    return max(r.best_t1, r.best_t2_is);
                } else if (target_mode == 20) {
                    auto r = eval_t123(G, false);
                    return max({r.best_t1, r.best_t2_is, r.best_t2_arc});
                } else if (target_mode == 3) {
                    auto r = eval_t123(G, true);
                    return max({r.best_t1, r.best_t2_is, r.best_t3_is});
                } else if (target_mode == 99) {
                    int b = -999; uint64_t bm = 0;
                    dfs_all_is(G, 0, 0, (1ULL << G.n) - 1, b, bm, false, G.n);
                    return b;
                } else if (target_mode == 102) {
                    auto r = eval_t123(G, false);
                    return max(r.best_peel_t1, r.best_peel_t2);
                }
                return 0;
            };
            int cur_sc = score(D);
            double temp = 1.5;
            for (int st = 0; st < steps; ++st) {
                if (cur_sc < global_best) {
                    global_best = cur_sc;
                    best_D = D;
                    if (global_best < 0) return make_pair(global_best, best_D);
                }
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                bool had_uv = D.has_arc(u, v);
                bool had_vu = D.has_arc(v, u);
                int move = 0;
                if (oriented && had_vu) {
                    D.remove_arc(v, u); D.add_arc(u, v); move = 1;
                } else if (had_uv) {
                    D.remove_arc(u, v); move = 2;
                } else {
                    D.add_arc(u, v); move = 3;
                }
                if (!D.is_source_free() || !D.is_sink_free()) {
                    if (move == 1) { D.remove_arc(u, v); D.add_arc(v, u); }
                    else if (move == 2) D.add_arc(u, v);
                    else D.remove_arc(u, v);
                    continue;
                }
                int nxt_sc = score(D);
                int delta = nxt_sc - cur_sc;
                if (delta <= 0 || exp(-delta / temp) > (double)(rng() % 1000000) / 1000000.0) {
                    cur_sc = nxt_sc;
                } else {
                    if (move == 1) { D.remove_arc(u, v); D.add_arc(v, u); }
                    else if (move == 2) D.add_arc(u, v);
                    else D.remove_arc(u, v);
                }
                temp *= 0.998;
            }
        }
        return make_pair(global_best, best_D);
    };

    cout << "\n=== SA Search for Smallest Counterexamples to t<=2 (IS) ===" << endl;
    for (int ori : {0, 1}) {
        for (int n : {8, 9, 10, 11, 12, 14, 16}) {
            auto [sc2, D2] = run_sa(n, ori, 2, 15, 2500);
            cout << (ori ? "ORI" : "DIG") << " n=" << n << " t<=2(IS) min_best=" << sc2;
            if (sc2 < 0) {
                auto r = eval_t123(D2, true);
                int ba = -999; uint64_t bm = 0;
                dfs_all_is(D2, 0, 0, (1ULL << n) - 1, ba, bm, false, n);
                cout << " [CE! t1=" << r.best_t1 << " t2_is=" << r.best_t2_is
                     << " t2_arc=" << r.best_t2_arc << " t3_is=" << r.best_t3_is
                     << " peel1=" << r.best_peel_t1 << " peel2=" << r.best_peel_t2
                     << " any_IS=" << ba << "(|I|=" << __builtin_popcountll(bm) << ")]";
            }
            cout << endl;
        }
    }

    cout << "\n=== SA Search for Unbounded IS Pure-Deletion (n=8..14) ===" << endl;
    for (int ori : {0, 1}) {
        for (int n : {8, 10, 12, 14}) {
            auto [sc99, D99] = run_sa(n, ori, 99, 12, 1200);
            cout << (ori ? "ORI" : "DIG") << " n=" << n << " ANY_IS min_best=" << sc99 << endl;
        }
    }

    cout << "\n=== SA Search for Peeling t<=2 (n=8..14) ===" << endl;
    for (int ori : {0, 1}) {
        for (int n : {8, 10, 12, 14}) {
            auto [scp, Dp] = run_sa(n, ori, 102, 12, 1500);
            cout << (ori ? "ORI" : "DIG") << " n=" << n << " PEEL_t<=2 min_best=" << scp << endl;
        }
    }
    return 0;
}
