#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1ULL << v); in[v] |= (1ULL << u); } }
    void del_arc(int u, int v) { out[u] &= ~(1ULL << v); in[v] &= ~(1ULL << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
    int d_out(int u) const { return __builtin_popcountll(out[u]); }
    int d_in(int u) const { return __builtin_popcountll(in[u]); }
    bool source_free() const { for (int i = 0; i < n; i++) if (!in[i]) return false; return true; }
    int num_sinks() const { int c = 0; for (int i = 0; i < n; i++) if (!out[i]) c++; return c; }
};

int margin_t1(const Digraph& D, int v, int* out_delta = nullptr, uint64_t* out_S = nullptr) {
    uint64_t np = (1ULL << v) | D.out[v];
    uint64_t S = 0;
    for (int w = 0; w < D.n; w++)
        if (!((np >> w) & 1ULL) && (D.in[w] & ~np) == 0) S |= (1ULL << w);
    uint64_t nS = 0;
    for (uint64_t m = S; m; m &= m - 1) nS |= D.out[__builtin_ctzll(m)];
    uint64_t U = np | S | nS;
    int a1 = ((nS >> v) & 1ULL) ? 0 : 1;
    int s_cnt = __builtin_popcountll(S);
    if (out_delta) *out_delta = s_cnt - D.d_out(v);
    if (out_S) *out_S = S;
    return __builtin_popcountll(U) - 2 * (s_cnt + a1);
}

int margin_t2_arc(const Digraph& D, int u, int v) {
    uint64_t np = (1ULL << u) | (1ULL << v) | D.out[u] | D.out[v];
    uint64_t S = 0;
    for (int w = 0; w < D.n; w++)
        if (!((np >> w) & 1ULL) && (D.in[w] & ~np) == 0) S |= (1ULL << w);
    uint64_t nS = 0;
    for (uint64_t m = S; m; m &= m - 1) nS |= D.out[__builtin_ctzll(m)];
    uint64_t U = np | S | nS;
    int a_arc = (((nS >> u) & 1ULL) && ((nS >> v) & 1ULL)) ? 0 : 1;
    return __builtin_popcountll(U) - 2 * (__builtin_popcountll(S) + a_arc);
}

Digraph build_C3_I2_1z_1lf(bool digon) {
    int H = 6, n = 18;
    Digraph D(n);
    for (int b = 0; b < 3; b++) {
        int nb = (b + 1) % 3;
        for (int i = 0; i < 2; i++) {
            int h = 2 * b + i;
            for (int j = 0; j < 2; j++) D.add_arc(h, 2 * nb + j);
            int z = 6 + 2 * h;
            int lf = 6 + 2 * h + 1;
            D.add_arc(h, z);
            D.add_arc(h, lf);
            if (digon) D.add_arc(lf, h);
            D.add_arc(lf, 2 * b + (1 - i));
        }
    }
    return D;
}

int main() {
    mt19937_64 rng(99999);
    for (bool ori : {true, false}) {
        int t1_fails = 0, b1_all_pos = 0, no_kx2 = 0, min_t2arc = 999;
        Digraph best_b1pos, best_nokx2;
        bool have_b1pos = false, have_nokx2 = false;

        // Seeded from C3[I2]+1z+1lf and variations (also add 1..3 extra vertices!)
        for (int extra : {0, 2, 4}) {
            for (int r = 0; r < 60; r++) {
                Digraph base = build_C3_I2_1z_1lf(!ori);
                Digraph D(base.n + extra);
                for (int i = 0; i < base.n; i++)
                    for (uint64_t m = base.out[i]; m; m &= m - 1)
                        D.add_arc(i, __builtin_ctzll(m));
                for (int i = base.n; i < D.n; i++) {
                    // attach as a non-sink pointing to 2..3 hubs, receiving from a leaf
                    int h = rng() % 6;
                    D.add_arc(i, h);
                    D.add_arc(i, (h + 1) % 6);
                    int src = rng() % base.n;
                    if (D.d_out(src) < 4 && D.d_out(src) > 0 && (!ori || !D.has_arc(i, src))) D.add_arc(src, i);
                    else {
                        for (int s = 0; s < base.n; s++) if (D.d_out(s) > 0 && D.d_out(s) < 4 && (!ori || !D.has_arc(i, s))) { D.add_arc(s, i); break; }
                    }
                }
                if (!D.source_free()) continue;

                auto eval_obj = [&](const Digraph& G, int& out_t1, int& out_min_b1_del, int& out_kx2) -> int {
                    out_t1 = -999; int dsW = 999; out_min_b1_del = 999;
                    uint64_t Z = 0;
                    for (int i = 0; i < G.n; i++) if (G.d_out(i) == 0) Z |= (1ULL << i);
                    int pos_sum = 0;
                    for (int v = 0; v < G.n; v++) {
                        int del = 0;
                        int m1 = margin_t1(G, v, &del);
                        out_t1 = max(out_t1, m1);
                        if (m1 >= 0) pos_sum += (m1 + 1);
                        if (G.d_out(v) > 0) {
                            dsW = min(dsW, del);
                            if (G.out[v] & Z) out_min_b1_del = min(out_min_b1_del, del);
                        }
                    }
                    out_kx2 = 0;
                    for (int v = 0; v < G.n; v++) {
                        if (G.d_out(v) == 0) continue;
                        int del = 0; uint64_t Sv = 0;
                        margin_t1(G, v, &del, &Sv);
                        if (del != dsW) continue;
                        for (uint64_t m = G.out[v]; m; m &= m - 1)
                            if (__builtin_popcountll(G.out[__builtin_ctzll(m)] & Sv) == 2) out_kx2++;
                    }
                    if (out_t1 >= 0) return 200 + pos_sum * 10 - out_min_b1_del * 5 + out_kx2;
                    return out_kx2 * 10 - out_min_b1_del * 20;
                };

                int ct1 = 0, cb1 = 0, ckx2 = 0;
                int csc = eval_obj(D, ct1, cb1, ckx2);
                for (int st = 0; st < 400; st++) {
                    Digraph D2 = D;
                    int op = rng() % 3, u = rng() % D2.n;
                    if (D2.d_out(u) == 0) continue;
                    if (op == 0 && D2.d_out(u) < 4) {
                        int v = rng() % D2.n;
                        if (u != v && !D2.has_arc(u, v) && (!ori || !D2.has_arc(v, u))) D2.add_arc(u, v);
                    } else if (op == 1 && D2.d_out(u) > 1) {
                        vector<int> nb;
                        for (uint64_t m = D2.out[u]; m; m &= m - 1) nb.push_back(__builtin_ctzll(m));
                        int v = nb[rng() % nb.size()];
                        if (D2.d_in(v) > 1) D2.del_arc(u, v);
                    } else {
                        vector<int> nb;
                        for (uint64_t m = D2.out[u]; m; m &= m - 1) nb.push_back(__builtin_ctzll(m));
                        int v = nb[rng() % nb.size()];
                        int v2 = rng() % D2.n;
                        if (D2.d_in(v) > 1 && v2 != u && v2 != v && !D2.has_arc(u, v2) && (!ori || !D2.has_arc(v2, u))) {
                            D2.del_arc(u, v); D2.add_arc(u, v2);
                        }
                    }
                    if (!D2.source_free() || D2.num_sinks() == 0) continue;
                    int nt1 = 0, nb1 = 0, nkx2 = 0;
                    int nsc = eval_obj(D2, nt1, nb1, nkx2);
                    if (nt1 < 0) {
                        t1_fails++;
                        int bt2 = -999;
                        for (int a = 0; a < D2.n; a++)
                            for (uint64_t m = D2.out[a]; m; m &= m - 1)
                                bt2 = max(bt2, margin_t2_arc(D2, a, __builtin_ctzll(m)));
                        min_t2arc = min(min_t2arc, bt2);
                        if (nb1 >= 1) { b1_all_pos++; best_b1pos = D2; have_b1pos = true; }
                        if (nkx2 == 0) { no_kx2++; best_nokx2 = D2; have_nokx2 = true; }
                    }
                    double temp = 5.0 * (1.0 - (double)st / 400) + 0.2;
                    if (nsc <= csc || exp((csc - nsc) / temp) > (double)(rng() % 10000) / 10000.0) {
                        D = move(D2); csc = nsc;
                    }
                }
            }
        }
        cout << "ori=" << ori << " t1_fails=" << t1_fails << " b1_all_pos=" << b1_all_pos
             << " no_kx2=" << no_kx2 << " min_t2arc=" << min_t2arc << "\n";
    }
    return 0;
}
