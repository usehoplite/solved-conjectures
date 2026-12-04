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
    bool sinks_d1() const { for (int i = 0; i < n; i++) if (!out[i] && d_in(i) != 1) return false; return true; }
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

void print_set(const string& name, uint64_t mask) {
    cout << name << "={";
    bool f = true;
    for (uint64_t m = mask; m; m &= m - 1) {
        if (!f) cout << ",";
        f = false;
        cout << __builtin_ctzll(m);
    }
    cout << "}";
}

int main() {
    mt19937_64 rng(12345);
    vector<Digraph> seeds = {
        build_Ck_Im_partner(3, 2, 2, true),
        build_Ck_Im_partner(4, 2, 2, true),
        build_Ck_Im_partner(3, 2, 2, false),
    };
    int shown = 0;
    int total_min_checked = 0, fail_vx_sx = 0, fail_local_all = 0, fail_global_vx_sx = 0;
    for (auto seed : seeds) {
        for (int r = 0; r < 80; r++) {
            Digraph D = seed;
            int cur_t1 = -1;
            for (int st = 0; st < 400; st++) {
                Digraph D2 = D;
                int op = rng() % 3, u = rng() % D2.n;
                if (op == 0 && D2.d_out(u) < 4) {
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
                if (!D2.source_free() || !D2.sink_free()) continue;
                int nxt_t1 = -999, ds = 999;
                for (int v = 0; v < D2.n; v++) {
                    int del = 0;
                    nxt_t1 = max(nxt_t1, margin_t1(D2, v, &del));
                    ds = min(ds, del);
                }
                if (nxt_t1 < 0) {
                    int best_glob_vx_sx = -999;
                    for (int v = 0; v < D2.n; v++) {
                        int del = 0; uint64_t Sv = 0;
                        margin_t1(D2, v, &del, &Sv);
                        if (del != ds) continue;
                        total_min_checked++;
                        uint64_t loc = (1ULL << v) | D2.out[v] | Sv;
                        int best_vx_sx = -999, best_loc = -999;
                        for (uint64_t m = D2.out[v]; m; m &= m - 1) {
                            int x = __builtin_ctzll(m);
                            best_vx_sx = max(best_vx_sx, margin_t2_arc(D2, v, x));
                        }
                        for (uint64_t m = Sv; m; m &= m - 1) {
                            int s = __builtin_ctzll(m);
                            for (uint64_t m2 = D2.out[s]; m2; m2 &= m2 - 1)
                                best_vx_sx = max(best_vx_sx, margin_t2_arc(D2, s, __builtin_ctzll(m2)));
                        }
                        for (uint64_t m = loc; m; m &= m - 1) {
                            int a = __builtin_ctzll(m);
                            for (uint64_t m2 = D2.out[a] & loc; m2; m2 &= m2 - 1)
                                best_loc = max(best_loc, margin_t2_arc(D2, a, __builtin_ctzll(m2)));
                        }
                        best_glob_vx_sx = max(best_glob_vx_sx, best_vx_sx);
                        if (best_vx_sx < 0) {
                            fail_vx_sx++;
                            if (shown < 3) {
                                shown++;
                                cout << "FAIL_VX_SX #" << shown << ": v*=" << v << " d+=" << D2.d_out(v) << " best_vx_sx=" << best_vx_sx << " best_loc=" << best_loc << "\n  ";
                                print_set("N+(v*)", D2.out[v]); cout << " ";
                                print_set("S(v*)", Sv); cout << "\n";
                                for (uint64_t m = D2.out[v]; m; m &= m - 1) {
                                    int x = __builtin_ctzll(m);
                                    int dx = 0; margin_t1(D2, x, &dx);
                                    int kx = __builtin_popcountll(D2.out[x] & Sv);
                                    cout << "    x=" << x << " d+=" << D2.d_out(x) << " kx=" << kx << " Delta=" << dx
                                         << " m2(v->x)=" << margin_t2_arc(D2, v, x) << " ";
                                    print_set("N+(x)", D2.out[x]); cout << "\n";
                                }
                                for (uint64_t m = Sv; m; m &= m - 1) {
                                    int s = __builtin_ctzll(m);
                                    int ds2 = 0; margin_t1(D2, s, &ds2);
                                    cout << "    s=" << s << " d+=" << D2.d_out(s) << " Delta=" << ds2 << " ";
                                    print_set("N+(s)", D2.out[s]);
                                    cout << " "; print_set("N-(s)", D2.in[s]); cout << "\n";
                                }
                            }
                        }
                        if (best_loc < 0) fail_local_all++;
                    }
                    if (best_glob_vx_sx < 0) fail_global_vx_sx++;
                }
                if (nxt_t1 <= cur_t1 || (rng() % 100 < 15 && nxt_t1 <= 0)) {
                    D = move(D2); cur_t1 = nxt_t1;
                }
            }
        }
    }
    cout << "SUMMARY digons sf: total_min_checked=" << total_min_checked
         << " fail_vx_sx=" << fail_vx_sx << " fail_local_all=" << fail_local_all
         << " fail_global_vx_sx=" << fail_global_vx_sx << "\n";

    // Also check sink-bearing t=1-failing graphs: can ANY sink-bearing Delta^+<=4 graph have a sink z in S(v*) for ALL minimizers v* in W?
    cout << "=== Sink-bearing t=1-failing Delta^+<=4 minimizer inspection ===\n";
    int sb_t1_fails = 0, sb_max_dsW = -999, sb_has_sink_in_Sv = 0, sb_all_min_have_sink_in_Sv = 0, sb_fail_vx_sx = 0;
    for (bool ori : {true, false}) {
        for (int ns : {1, 2, 3, 4, 6}) {
            for (int r = 0; r < 30; r++) {
                Digraph D = build_Ck_Im_partner(3, 2, 2, !ori);
                for (int i = 0; i < ns; i++) {
                    int lf = 6 + i;
                    for (int v = 0; v < D.n; v++) if (D.has_arc(lf, v)) D.del_arc(lf, v);
                }
                int cur_t1 = 0;
                for (int st = 0; st < 300; st++) {
                    Digraph D2 = D;
                    int op = rng() % 3, u = rng() % D2.n;
                    if (op == 0 && D2.d_out(u) > 0 && D2.d_out(u) < 4) {
                        int v = rng() % D2.n;
                        if (u != v && !D2.has_arc(u, v) && (!ori || !D2.has_arc(v, u))) D2.add_arc(u, v);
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
                        if (D2.d_in(v) > 1 && v2 != u && v2 != v && !D2.has_arc(u, v2) && (!ori || !D2.has_arc(v2, u))) {
                            D2.del_arc(u, v); D2.add_arc(u, v2);
                        }
                    }
                    if (!D2.source_free() || D2.num_sinks() == 0) continue;
                    int nxt_t1 = -999, dsW = 999;
                    for (int v = 0; v < D2.n; v++) {
                        int del = 0;
                        nxt_t1 = max(nxt_t1, margin_t1(D2, v, &del));
                        if (D2.d_out(v) > 0) dsW = min(dsW, del);
                    }
                    if (nxt_t1 < 0) {
                        sb_t1_fails++;
                        sb_max_dsW = max(sb_max_dsW, dsW);
                        bool any_no_sink = false;
                        for (int v = 0; v < D2.n; v++) {
                            if (D2.d_out(v) == 0) continue;
                            int del = 0; uint64_t Sv = 0;
                            margin_t1(D2, v, &del, &Sv);
                            if (del != dsW) continue;
                            bool has_z = false;
                            for (uint64_t m = Sv; m; m &= m - 1) if (D2.d_out(__builtin_ctzll(m)) == 0) has_z = true;
                            if (has_z) sb_has_sink_in_Sv++; else any_no_sink = true;
                        }
                        if (!any_no_sink) sb_all_min_have_sink_in_Sv++;
                    }
                    if (nxt_t1 <= cur_t1 || (rng() % 100 < 15 && nxt_t1 <= 0)) {
                        D = move(D2); cur_t1 = nxt_t1;
                    }
                }
            }
        }
    }
    cout << "  sb_t1_fails=" << sb_t1_fails << " sb_max_dsW=" << sb_max_dsW
         << " sb_has_sink_in_Sv=" << sb_has_sink_in_Sv
         << " sb_all_min_have_sink_in_Sv=" << sb_all_min_have_sink_in_Sv << "\n";
    return 0;
}
