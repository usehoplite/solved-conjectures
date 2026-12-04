#include <bits/stdc++.h>
using namespace std;

// Search for:
// 1. Smallest ORIENTED sink-free CE to Clow t<=2 (pure-deletion) - we already have n=20 (T5+3-partners)!
//    Can we get n=15,16,17,18,19? Check structured families and SA!
// 2. Can ANY oriented sink-free digraph refute PEEL t=1 or PEEL t<=2?

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= 1ULL << v; in[v] |= 1ULL << u; } }
    void rem_arc(int u, int v) { out[u] &= ~(1ULL << v); in[v] &= ~(1ULL << u); }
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

// Test 2-layer oriented partner construction to defeat oriented PEELING!
// Take K_3^{<->} + q-leaves (G9_dig) and replace each hub i by a T_3 (3-cycle a_i->b_i->c_i->a_i)
// OR take B = T_5 and for each i in 0..4 have L_i (q leaves) with i -> L_i -> (i+1)%5,
// AND add a "shield" arc from (i+3)%5 -> L_i? No, then L_i not in S(i)!
// What if we take B = T_5 + q-partners, and inside each L_i we DON'T add arcs, instead we test
// ALL circulant / block-symmetric oriented graphs on m hubs + q leaves where each leaf has out-set O_i!
int main() {
    // Check G9_dig minimality: can ANY digon sink-free graph on n=6,7,8 refute t<=2 or t=1?
    mt19937_64 rng(101);
    for (int n : {6, 7, 8}) {
        int min_t1 = 999, min_t2 = 999;
        for (int rep = 0; rep < 30; ++rep) {
            Digraph D(n);
            for (int i = 0; i < n; ++i) D.add_arc(i, (i+1)%n);
            for (int i = 0; i < n; ++i) for (int j = 0; j < n; ++j) if (i != j && rng()%3==0) D.add_arc(i, j);
            auto sc = [&](const Digraph& G) {
                int b = -999;
                for (int i = 0; i < G.n; ++i) b = max(b, pure_margin_is(G, 1ULL << i));
                return b;
            };
            int cur = sc(D);
            double temp = 1.0;
            for (int st = 0; st < 2000; ++st) {
                min_t1 = min(min_t1, cur);
                int u = rng()%n, v = rng()%n; if (u == v) continue;
                bool had = D.has_arc(u, v);
                if (had) D.rem_arc(u, v); else D.add_arc(u, v);
                if (!D.is_source_free() || !D.is_sink_free()) {
                    if (had) D.add_arc(u, v); else D.rem_arc(u, v);
                    continue;
                }
                int nxt = sc(D);
                if (nxt <= cur || exp(-(nxt - cur)/temp) > (double)(rng()%1000000)/1000000.0) cur = nxt;
                else { if (had) D.add_arc(u, v); else D.rem_arc(u, v); }
                temp *= 0.997;
            }
        }
        cout << "SA DIG t=1 n=" << n << ": min_best=" << min_t1 << endl;
    }

    // Test oriented B = T_5 + q-partners where L_i -> (i+1)%5 AND L_i -> (i+2)%5, OR L_i -> (i+3)%5, etc.
    // Also test oriented B = C_3 (m=3) with 2-level partners, or B = T_4 (not regular: 3-cycle + 1)!
    // Wait: what about 4-vertex oriented base with delta^+ = 1,2? E.g., K_4 minus 1 arc? No, tournament T_4 has a sink!
    // Minimum oriented sink-free digraph with delta^+ >= 2 is T_5 (n=5).
    // What if a hub has out-degree 1 in B, and 1 out-neighbor in L? No, then d^+_B = 1 => S(v) = L_u (size q), N^+(v) = {u} u L_v (size q+1) => margin >= 0!
    // Wait: THAT'S A PROOF SKETCH that for a hub-leaf graph with uniform q, we need d^+_B >= 2!
    // What about T_5 + 3-partners with 1 leaf removed (n=19), or T_5 with L_i -> (i+1) AND (i+2)?
    for (int mask = 1; mask < 16; ++mask) {
        // Out-offsets from L_i in T_5 (offsets 1,2,3,4 mod 5; offset 0 forbidden since oriented & i->L_i)
        for (int q : {2, 3, 4}) {
            Digraph D(5 * (1 + q));
            for (int i = 0; i < 5; ++i) { D.add_arc(i, (i+1)%5); D.add_arc(i, (i+2)%5); }
            for (int i = 0; i < 5; ++i) {
                for (int r = 0; r < q; ++r) {
                    int l = 5 + i * q + r;
                    D.add_arc(i, l);
                    for (int b = 0; b < 4; ++b) if ((mask >> b) & 1) D.add_arc(l, (i + b + 1) % 5);
                }
            }
            int bt1 = -999, bp1 = -999;
            for (int i = 0; i < D.n; ++i) {
                bt1 = max(bt1, pure_margin_is(D, 1ULL << i));
                bp1 = max(bp1, peel_margin_greedy(D, 1ULL << i));
            }
            if (bt1 < 0 || bp1 <= 1) {
                cout << "T5 mask=" << mask << " q=" << q << " n=" << D.n
                     << " PURE t1=" << bt1 << " PEEL t1=" << bp1 << endl;
            }
        }
    }
    return 0;
}
