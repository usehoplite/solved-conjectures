#include <bits/stdc++.h>
using namespace std;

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

Digraph build_B_back_partners(const Digraph& B, int q) {
    int m = B.n;
    Digraph D(m * (1 + q));
    for (int i = 0; i < m; ++i)
        for (int j = 0; j < m; ++j)
            if (B.has_arc(i, j)) D.add_arc(i, j);
    for (int i = 0; i < m; ++i) {
        for (int r = 0; r < q; ++r) {
            int l = m + i * q + r;
            D.add_arc(i, l);
            for (int j = 0; j < m; ++j)
                if (B.has_arc(j, i)) D.add_arc(l, j);
        }
    }
    return D;
}

Digraph make_T5() {
    Digraph B(5);
    for (int i = 0; i < 5; ++i) { B.add_arc(i, (i+1)%5); B.add_arc(i, (i+2)%5); }
    return B;
}
Digraph make_P7() {
    Digraph B(7);
    for (int i = 0; i < 7; ++i) for (int d : {1, 2, 4}) B.add_arc(i, (i+d)%7);
    return B;
}

int main() {
    for (auto [name, B] : vector<pair<string, Digraph>>{{"T5", make_T5()}, {"P7", make_P7()}}) {
        for (int q : {2, 3, 4, 5}) {
            Digraph D = build_B_back_partners(B, q);
            if (D.n > 45) continue;
            int bt1 = -999, bt2 = -999, bp1 = -999, bp2 = -999;
            for (int i = 0; i < D.n; ++i) {
                bt1 = max(bt1, pure_margin_is(D, 1ULL << i));
                bp1 = max(bp1, peel_margin_greedy(D, 1ULL << i));
            }
            for (int i = 0; i < D.n; ++i)
                for (int j = i + 1; j < D.n; ++j)
                    if (!D.has_arc(i, j) && !D.has_arc(j, i)) {
                        uint64_t m = (1ULL << i) | (1ULL << j);
                        bt2 = max(bt2, pure_margin_is(D, m));
                        bp2 = max(bp2, peel_margin_greedy(D, m));
                    }
            cout << name << "_back + q=" << q << " (n=" << D.n << ", ori=" << D.is_oriented() << "): "
                 << "PURE t1=" << bt1 << " t2=" << bt2 << " | PEEL t1=" << bp1 << " t2=" << bp2 << endl;
        }
    }

    mt19937_64 rng(2026);
    for (int n : {12, 14, 16, 18}) {
        int best_peel1 = 999;
        for (int rep = 0; rep < 20; ++rep) {
            Digraph D(n);
            for (int i = 0; i < n; ++i) D.add_arc(i, (i+1)%n);
            for (int i = 0; i < n; ++i)
                for (int j = i+1; j < n; ++j)
                    if (!D.has_arc(i,j) && !D.has_arc(j,i) && (rng()%4==0)) {
                        if (rng()&1) D.add_arc(i,j); else D.add_arc(j,i);
                    }
            auto sc_peel1 = [&](const Digraph& G) {
                int b = -999;
                for (int i = 0; i < G.n; ++i) b = max(b, peel_margin_greedy(G, 1ULL << i));
                return b;
            };
            int cur = sc_peel1(D);
            double temp = 1.2;
            for (int st = 0; st < 2000; ++st) {
                best_peel1 = min(best_peel1, cur);
                int u = rng()%n, v = rng()%n;
                if (u == v) continue;
                bool huv = D.has_arc(u,v), hvu = D.has_arc(v,u);
                if (hvu) { D.rem_arc(v,u); D.add_arc(u,v); }
                else if (huv) D.rem_arc(u,v);
                else D.add_arc(u,v);
                if (!D.is_source_free() || !D.is_sink_free()) {
                    D.rem_arc(u,v); D.rem_arc(v,u);
                    if (huv) D.add_arc(u,v);
                    if (hvu) D.add_arc(v,u);
                    continue;
                }
                int nxt = sc_peel1(D);
                if (nxt <= cur || exp(-(nxt - cur)/temp) > (double)(rng()%1000000)/1000000.0) cur = nxt;
                else {
                    D.rem_arc(u,v); D.rem_arc(v,u);
                    if (huv) D.add_arc(u,v);
                    if (hvu) D.add_arc(v,u);
                }
                temp *= 0.998;
            }
        }
        cout << "SA ORI PEEL t=1 n=" << n << ": min_best=" << best_peel1 << endl;
    }
    return 0;
}
