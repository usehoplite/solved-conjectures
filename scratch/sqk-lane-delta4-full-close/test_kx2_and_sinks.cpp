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
    bool sink_free() const { for (int i = 0; i < n; i++) if (!out[i]) return false; return true; }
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

Digraph build_Ck_Im_partner(int k, int m, int p, bool digon_leaf) {
    int H = k * m, n = H * (1 + p);
    Digraph D(n);
    for (int b = 0; b < k; b++) {
        int nb = (b + 1) % k;
        for (int i = 0; i < m; i++) {
            int h = b * m + i;
            for (int j = 0; j < m; j++) D.add_arc(h, nb * m + j);
            for (int t = 0; t < p; t++) {
                int lf = H + h * p + t;
                D.add_arc(h, lf);
                if (digon_leaf) D.add_arc(lf, h);
                for (int j = 0; j < m; j++) if (j != i) D.add_arc(lf, b * m + j);
            }
        }
    }
    return D;
}

int main() {
    mt19937_64 rng(777);
    int kx2_pairs = 0, kx2_vx_neg = 0, kx2_vx_min = 999;
    int min_dge2_checked = 0, min_dge2_no_kx2 = 0, min_dge2_no_kx2_fail_sx = 0;
    int sink_min_all_have_z = 0;
    Digraph bad_kx2;
    int bad_v = -1, bad_x = -1;

    vector<Digraph> seeds = {
        build_Ck_Im_partner(3, 2, 2, true),
        build_Ck_Im_partner(4, 2, 2, true),
        build_Ck_Im_partner(3, 2, 2, false),
        build_Ck_Im_partner(4, 2, 2, false),
    };
    // Also add sink-bearing seeds
    for (int ns : {1, 2, 4}) {
        Digraph D = build_Ck_Im_partner(3, 2, 2, true);
        for (int i = 0; i < ns; i++) for (int v = 0; v < D.n; v++) D.del_arc(6 + i, v);
        seeds.push_back(D);
    }

    for (auto seed : seeds) {
        for (int r = 0; r < 60; r++) {
            Digraph D = seed;
            int cur_t1 = -1;
            for (int st = 0; st < 400; st++) {
                Digraph D2 = D;
                int op = rng() % 3, u = rng() % D2.n;
                if (op == 0 && D2.d_out(u) > 0 && D2.d_out(u) < 4) {
                    int v = rng() % D2.n;
                    if (u != v && !D2.has_arc(u, v)) D2.add_arc(u, v);
                } else if (op == 1 && D2.d_out(u) > 1) {
                    vector<int> nb;
                    for (uint64_t m = D2.out[u]; m; m &= m - 1) nb.push_back(__builtin_ctzll(m));
                    int v = nb[rng() % nb.size()];
                    if (D2.d_in(v) > 1) D2.del_arc(u, v);
                } else if (D2.d_out(u) >= 1) {
                    vector<int> nb;
                    for (uint64_t m = D2.out[u]; m; m &= m - 1) nb.push_back(__builtin_ctzll(m));
                    int v = nb[rng() % nb.size()];
                    int v2 = rng() % D2.n;
                    if (D2.d_in(v) > 1 && v2 != u && v2 != v && !D2.has_arc(u, v2)) {
                        D2.del_arc(u, v); D2.add_arc(u, v2);
                    }
                }
                if (!D2.source_free()) continue;
                int nxt_t1 = -999, dsW = 999;
                for (int v = 0; v < D2.n; v++) {
                    int del = 0;
                    nxt_t1 = max(nxt_t1, margin_t1(D2, v, &del));
                    if (D2.d_out(v) > 0) dsW = min(dsW, del);
                }
                if (nxt_t1 < 0) {
                    bool all_z = (D2.num_sinks() > 0);
                    for (int v = 0; v < D2.n; v++) {
                        if (D2.d_out(v) == 0) continue;
                        int del = 0; uint64_t Sv = 0;
                        margin_t1(D2, v, &del, &Sv);
                        if (del != dsW) continue;
                        bool has_z = false;
                        for (uint64_t m = Sv; m; m &= m - 1) if (D2.d_out(__builtin_ctzll(m)) == 0) has_z = true;
                        if (!has_z) all_z = false;

                        bool has_kx2 = false;
                        for (uint64_t m = D2.out[v]; m; m &= m - 1) {
                            int x = __builtin_ctzll(m);
                            int kx = __builtin_popcountll(D2.out[x] & Sv);
                            if (kx == 2) {
                                has_kx2 = true;
                                kx2_pairs++;
                                int mvx = margin_t2_arc(D2, v, x);
                                if (mvx < kx2_vx_min) {
                                    kx2_vx_min = mvx;
                                    bad_kx2 = D2; bad_v = v; bad_x = x;
                                }
                                if (mvx < 0) kx2_vx_neg++;
                            }
                        }
                        if (D2.d_out(v) >= 2) {
                            min_dge2_checked++;
                            if (!has_kx2) {
                                min_dge2_no_kx2++;
                                int best_sx = -999;
                                for (uint64_t m = Sv; m; m &= m - 1) {
                                    int s = __builtin_ctzll(m);
                                    for (uint64_t m2 = D2.out[s]; m2; m2 &= m2 - 1)
                                        best_sx = max(best_sx, margin_t2_arc(D2, s, __builtin_ctzll(m2)));
                                }
                                if (best_sx < 0) min_dge2_no_kx2_fail_sx++;
                            }
                        }
                    }
                    if (all_z) sink_min_all_have_z++;
                }
                if (nxt_t1 <= cur_t1 || (rng() % 100 < 15 && nxt_t1 <= 0)) {
                    D = move(D2); cur_t1 = nxt_t1;
                }
            }
        }
    }
    cout << "kx2_pairs=" << kx2_pairs << " kx2_vx_neg=" << kx2_vx_neg << " kx2_vx_min=" << kx2_vx_min << "\n";
    cout << "min_dge2_checked=" << min_dge2_checked << " min_dge2_no_kx2=" << min_dge2_no_kx2
         << " min_dge2_no_kx2_fail_sx=" << min_dge2_no_kx2_fail_sx << "\n";
    cout << "sink_min_all_have_z=" << sink_min_all_have_z << "\n";
    if (kx2_vx_neg > 0) {
        cout << "BAD kx2: v=" << bad_v << " x=" << bad_x << " m2=" << kx2_vx_min << "\n";
    }
    return 0;
}
