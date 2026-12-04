#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= 1ULL << v; in[v] |= 1ULL << u; } }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
    bool is_source_free() const { for (int i = 0; i < n; ++i) if (in[i] == 0) return false; return true; }
    bool is_sink_free() const { for (int i = 0; i < n; ++i) if (out[i] == 0) return false; return true; }
    bool is_oriented() const { for (int i = 0; i < n; ++i) if (out[i] & in[i]) return false; return true; }
};

int pure_margin_is(const Digraph& D, uint64_t I) {
    uint64_t all = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1);
    uint64_t NpI = I, tmp = I;
    while (tmp) { int u = __builtin_ctzll(tmp); tmp &= tmp - 1; NpI |= D.out[u]; }
    uint64_t rem = all & ~NpI, S = 0; tmp = rem;
    while (tmp) { int s = __builtin_ctzll(tmp); tmp &= tmp - 1; if ((D.in[s] & ~NpI) == 0) S |= 1ULL << s; }
    uint64_t NoutS = 0; tmp = S;
    while (tmp) { int s = __builtin_ctzll(tmp); tmp &= tmp - 1; NoutS |= D.out[s]; }
    uint64_t U = NpI | S | NoutS;
    return __builtin_popcountll(U) - 2 * (__builtin_popcountll(S) + __builtin_popcountll(I & ~NoutS));
}

int peel_margin_greedy(const Digraph& D, uint64_t I) {
    uint64_t all = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1);
    uint64_t NpI = I, tmp = I;
    while (tmp) { int u = __builtin_ctzll(tmp); tmp &= tmp - 1; NpI |= D.out[u]; }
    uint64_t rem = all & ~NpI, S = 0; tmp = rem;
    while (tmp) { int s = __builtin_ctzll(tmp); tmp &= tmp - 1; if ((D.in[s] & ~NpI) == 0) S |= 1ULL << s; }
    uint64_t NoutS = 0; tmp = S;
    while (tmp) { int s = __builtin_ctzll(tmp); tmp &= tmp - 1; NoutS |= D.out[s]; }
    uint64_t U = NpI | S | NoutS;
    uint64_t H = all & ~U;
    uint64_t Qp = 0, NoutQp = 0;
    while (H) {
        uint64_t srcs = 0, iso = 0, t = H;
        while (t) {
            int v = __builtin_ctzll(t); t &= t - 1;
            if ((D.in[v] & H) == 0) {
                srcs |= 1ULL << v;
                if ((D.out[v] & H) == 0) iso |= 1ULL << v;
            }
        }
        if (!srcs) break;
        if (iso) { H &= ~iso; continue; }
        int best_v = -1, best_sc = -1;
        uint64_t I_rem = I & ~(NoutS | NoutQp);
        t = srcs;
        while (t) {
            int v = __builtin_ctzll(t); t &= t - 1;
            int sc = __builtin_popcountll(D.out[v] & H) + 2 * __builtin_popcountll(D.out[v] & I_rem);
            if (sc > best_sc) { best_sc = sc; best_v = v; }
        }
        Qp |= 1ULL << best_v;
        NoutQp |= D.out[best_v];
        H &= ~((1ULL << best_v) | (D.out[best_v] & H));
    }
    int removed = D.n - __builtin_popcountll(H);
    int q_added = __builtin_popcountll(S) + __builtin_popcountll(Qp) + __builtin_popcountll(I & ~(NoutS | NoutQp));
    return removed - 2 * q_added;
}

Digraph build_circ_pair_leaves(int m, const vector<int>& out_steps, const vector<int>& in_pair, const vector<int>& leaf_out, int q) {
    Digraph D(m * (1 + q));
    for (int i = 0; i < m; ++i)
        for (int d : out_steps) D.add_arc(i, (i + d) % m);
    for (int i = 0; i < m; ++i) {
        for (int r = 0; r < q; ++r) {
            int l = m + i * q + r;
            for (int a : in_pair) D.add_arc((i + a) % m, l);
            for (int b : leaf_out) D.add_arc(l, (i + b) % m);
        }
    }
    return D;
}

int main() {
    vector<int> t9 = {1,2,3,4};
    for (int q : {2, 3, 4, 5}) {
        for (auto lo : vector<vector<int>>{{6,7}, {6,7,8}, {7,8}}) {
            Digraph D = build_circ_pair_leaves(9, t9, {0,1}, lo, q);
            if (!D.is_oriented()) continue;
            int bp1 = -999, bt1 = -999;
            for (int i = 0; i < D.n; ++i) {
                bt1 = max(bt1, pure_margin_is(D, 1ULL << i));
                bp1 = max(bp1, peel_margin_greedy(D, 1ULL << i));
            }
            cout << "T9 pair-leaves lo.sz=" << lo.size() << " q=" << q << " n=" << D.n
                 << " PURE t1=" << bt1 << " PEEL t1=" << bp1 << endl;
        }
    }
    vector<int> t7 = {1,2,3};
    for (int q : {2, 3, 4, 5, 6}) {
        Digraph D = build_circ_pair_leaves(7, t7, {0,1}, {5,6}, q);
        if (!D.is_oriented()) continue;
        int bp1 = -999, bt1 = -999;
        for (int i = 0; i < D.n; ++i) {
            bt1 = max(bt1, pure_margin_is(D, 1ULL << i));
            bp1 = max(bp1, peel_margin_greedy(D, 1ULL << i));
        }
        cout << "T7 pair-leaves lo={5,6} q=" << q << " n=" << D.n
             << " PURE t1=" << bt1 << " PEEL t1=" << bp1 << endl;
    }
    return 0;
}
