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

// Build a sink-bearing candidate: C_k[I_m] where each hub has p sinks and q partner-leaves
Digraph build_hybrid(int k, int m, int p_sinks, int q_leaves, bool digon_leaf) {
    int H = k * m;
    int n = H * (1 + p_sinks + q_leaves);
    Digraph D(n);
    for (int b = 0; b < k; b++) {
        int nb = (b + 1) % k;
        for (int i = 0; i < m; i++) {
            int h = b * m + i;
            for (int j = 0; j < m; j++) D.add_arc(h, nb * m + j);
            int base = H + h * (p_sinks + q_leaves);
            for (int t = 0; t < p_sinks; t++) {
                D.add_arc(h, base + t); // sink!
            }
            for (int t = 0; t < q_leaves; t++) {
                int lf = base + p_sinks + t;
                D.add_arc(h, lf);
                if (digon_leaf) D.add_arc(lf, h);
                for (int j = 0; j < m; j++) if (j != i) D.add_arc(lf, b * m + j);
            }
        }
    }
    return D;
}

int main() {
    cout << "=== Structured sink-bearing Delta^+<=4 families ===\n";
    for (int k : {3, 4}) {
        for (int m : {2, 3}) {
            for (int ps = 1; ps <= 4 - m; ps++) {
                for (int ql = 0; ql <= 4 - m - ps; ql++) {
                    auto D = build_hybrid(k, m, ps, ql, false);
                    int max_t1 = -999, dsW = 999, kx2_cnt = 0;
                    for (int v = 0; v < D.n; v++) {
                        int del = 0;
                        max_t1 = max(max_t1, margin_t1(D, v, &del));
                        if (D.d_out(v) > 0) dsW = min(dsW, del);
                    }
                    cout << "  C" << k << "[I" << m << "]+" << ps << "z+" << ql << "lf (n=" << D.n << "): max_t1=" << max_t1 << " dsW=" << dsW << "\n";
                }
            }
        }
    }

    // Targeted SA: minimize (max_t1 >= 0 ? 1000 + max_t1 : 10 * num_kx2_at_min)
    cout << "=== Targeted SA for t=1-failing sink-bearing Delta^+<=4 with 0 kx=2 at minimizers ===\n";
    mt19937_64 rng(2026);
    for (bool ori : {true, false}) {
        int found_t1fail = 0, found_nokx2 = 0, min_t2arc_on_t1fail = 999;
        Digraph best_D;
        for (int n : {12, 15, 18, 21}) {
            for (int r = 0; r < 80; r++) {
                // Start from random with 2..6 sinks
                int ns = 2 + (rng() % 5);
                int W = n - ns;
                Digraph D(n);
                for (int i = 0; i < W; i++) D.add_arc(i, (i + 1) % W);
                for (int z = W; z < n; z++) D.add_arc(rng() % W, z);
                for (int e = 0; e < 2 * W; e++) {
                    int u = rng() % W, v = rng() % W;
                    if (u != v && !D.has_arc(u, v) && D.d_out(u) < 4 && (!ori || !D.has_arc(v, u))) D.add_arc(u, v);
                }
                auto eval_obj = [&](const Digraph& G, int& out_t1, int& out_kx2) -> int {
                    out_t1 = -999; int dsW = 999;
                    int pos_cnt = 0;
                    for (int v = 0; v < G.n; v++) {
                        int del = 0;
                        int m1 = margin_t1(G, v, &del);
                        out_t1 = max(out_t1, m1);
                        if (m1 >= 0) pos_cnt += (m1 + 1);
                        if (G.d_out(v) > 0) dsW = min(dsW, del);
                    }
                    out_kx2 = 0;
                    for (int v = 0; v < G.n; v++) {
                        if (G.d_out(v) == 0) continue;
                        int del = 0; uint64_t Sv = 0;
                        margin_t1(G, v, &del, &Sv);
                        if (del != dsW) continue;
                        for (uint64_t m = G.out[v]; m; m &= m - 1) {
                            if (__builtin_popcountll(G.out[__builtin_ctzll(m)] & Sv) == 2) out_kx2++;
                        }
                    }
                    if (out_t1 >= 0) return 100 + pos_cnt * 5 + out_kx2;
                    return out_kx2;
                };
                int cur_t1 = 0, cur_kx2 = 0;
                int cur_sc = eval_obj(D, cur_t1, cur_kx2);
                for (int st = 0; st < 500; st++) {
                    Digraph D2 = D;
                    int op = rng() % 3, u = rng() % W;
                    if (op == 0 && D2.d_out(u) < 4) {
                        int v = rng() % n;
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
                        int v2 = rng() % n;
                        if (D2.d_in(v) > 1 && v2 != u && v2 != v && !D2.has_arc(u, v2) && (!ori || !D2.has_arc(v2, u))) {
                            D2.del_arc(u, v); D2.add_arc(u, v2);
                        }
                    }
                    if (!D2.source_free() || D2.num_sinks() == 0) continue;
                    int nt1 = 0, nkx2 = 0;
                    int nsc = eval_obj(D2, nt1, nkx2);
                    if (nt1 < 0) {
                        found_t1fail++;
                        int best_t2 = -999;
                        for (int a = 0; a < D2.n; a++)
                            for (uint64_t m = D2.out[a]; m; m &= m - 1)
                                best_t2 = max(best_t2, margin_t2_arc(D2, a, __builtin_ctzll(m)));
                        min_t2arc_on_t1fail = min(min_t2arc_on_t1fail, best_t2);
                        if (nkx2 == 0) {
                            found_nokx2++;
                            best_D = D2;
                        }
                    }
                    double temp = 2.5 * (1.0 - (double)st / 500) + 0.1;
                    if (nsc <= cur_sc || exp((cur_sc - nsc) / temp) > (double)(rng() % 10000) / 10000.0) {
                        D = move(D2); cur_sc = nsc;
                    }
                }
            }
        }
        cout << "  ori=" << ori << " found_t1fail=" << found_t1fail << " found_nokx2=" << found_nokx2
             << " min_t2arc_on_t1fail=" << min_t2arc_on_t1fail << "\n";
    }
    return 0;
}
