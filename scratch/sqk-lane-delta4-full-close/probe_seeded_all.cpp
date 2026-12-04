#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
    int d_out(int u) const { return __builtin_popcountll(out[u]); }
    int d_in(int u) const { return __builtin_popcountll(in[u]); }
    bool source_free() const {
        for (int i = 0; i < n; i++) if (!in[i]) return false;
        return true;
    }
    bool sink_free() const {
        for (int i = 0; i < n; i++) if (!out[i]) return false;
        return true;
    }
    int num_sinks() const {
        int c = 0;
        for (int i = 0; i < n; i++) if (!out[i]) c++;
        return c;
    }
    bool sinks_d1() const {
        for (int i = 0; i < n; i++) if (!out[i] && d_in(i) != 1) return false;
        return true;
    }
    int max_dout() const {
        int m = 0;
        for (int i = 0; i < n; i++) m = max(m, d_out(i));
        return m;
    }
};

int margin_t1(const Digraph& D, int v, int* out_delta = nullptr, uint64_t* out_S = nullptr) {
    uint64_t np = (1ULL << v) | D.out[v];
    uint64_t S = 0;
    for (int w = 0; w < D.n; w++) {
        if (!((np >> w) & 1ULL) && (D.in[w] & ~np) == 0) S |= (1ULL << w);
    }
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
    for (int w = 0; w < D.n; w++) {
        if (!((np >> w) & 1ULL) && (D.in[w] & ~np) == 0) S |= (1ULL << w);
    }
    uint64_t nS = 0;
    for (uint64_t m = S; m; m &= m - 1) nS |= D.out[__builtin_ctzll(m)];
    uint64_t U = np | S | nS;
    int a_arc = (((nS >> u) & 1ULL) && ((nS >> v) & 1ULL)) ? 0 : 1;
    return __builtin_popcountll(U) - 2 * (__builtin_popcountll(S) + a_arc);
}

int margin_t2_is(const Digraph& D, int u, int v) {
    uint64_t np = (1ULL << u) | (1ULL << v) | D.out[u] | D.out[v];
    uint64_t S = 0;
    for (int w = 0; w < D.n; w++) {
        if (!((np >> w) & 1ULL) && (D.in[w] & ~np) == 0) S |= (1ULL << w);
    }
    uint64_t nS = 0;
    for (uint64_t m = S; m; m &= m - 1) nS |= D.out[__builtin_ctzll(m)];
    uint64_t U = np | S | nS;
    int a_is = (((nS >> u) & 1ULL) ? 0 : 1) + (((nS >> v) & 1ULL) ? 0 : 1);
    return __builtin_popcountll(U) - 2 * (__builtin_popcountll(S) + a_is);
}

// Exact C_k[I_m] + p partner-leaves/hub
Digraph build_Ck_Im_partner(int k, int m, int p, bool digon_leaf) {
    int H = k * m;
    int n = H * (1 + p);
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
                for (int j = 0; j < m; j++) {
                    if (j != i) D.add_arc(lf, b * m + j);
                }
            }
        }
    }
    return D;
}

// Exact C_k[I_m] + p single-partner-leaves/hub (each leaf -> 1 partner)
Digraph build_Ck_Im_1partner(int k, int m, int p, bool digon_leaf) {
    int H = k * m;
    int n = H * (1 + p);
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
                D.add_arc(lf, b * m + ((i + 1 + t) % m == i ? (i + 1) % m : (i + 1 + t) % m));
            }
        }
    }
    return D;
}

struct FullEval {
    int max_t1 = -999, max_t2_arc = -999, max_t2_is = -999;
    int delta_star = 999, delta_star_W = 999;
};

FullEval full_eval(const Digraph& D) {
    FullEval r;
    for (int v = 0; v < D.n; v++) {
        int del = 0;
        int m1 = margin_t1(D, v, &del);
        r.max_t1 = max(r.max_t1, m1);
        r.delta_star = min(r.delta_star, del);
        if (D.d_out(v) > 0) r.delta_star_W = min(r.delta_star_W, del);
    }
    for (int u = 0; u < D.n; u++) {
        for (uint64_t m = D.out[u]; m; m &= m - 1) {
            r.max_t2_arc = max(r.max_t2_arc, margin_t2_arc(D, u, __builtin_ctzll(m)));
        }
        for (int v = u + 1; v < D.n; v++) {
            if (!D.has_arc(u, v) && !D.has_arc(v, u)) {
                r.max_t2_is = max(r.max_t2_is, margin_t2_is(D, u, v));
            }
        }
    }
    return r;
}

mt19937_64 rng(12345);

// Check local arc selectors at a minimizer v* for digons sink-free Delta^+ <= 4
void test_digon_local_selectors() {
    cout << "=== Target 2A: Digons Sink-Free Delta^+<=4 Local Arc Selectors ===\n";
    vector<Digraph> seeds = {
        build_Ck_Im_partner(3, 2, 2, true),
        build_Ck_Im_partner(4, 2, 2, true),
        build_Ck_Im_partner(3, 2, 2, false),
    };
    int t1_fails = 0;
    int fail_vx = 0; // max_{x in N+(v*)} margin_2arc(v* -> x) < 0
    int fail_sx = 0; // max_{s in S(v*), x in N+(s)} margin_2arc(s -> x) < 0
    int fail_vx_or_sx = 0; // max of both < 0
    int fail_kx2_vx = 0; // v* -> x with k_x = 2
    int fail_s_to_x_nodigon_or_vx = 0;

    for (auto seed : seeds) {
        for (int r = 0; r < 60; r++) {
            Digraph D = seed;
            int cur_t1 = full_eval(D).max_t1;
            for (int st = 0; st < 400; st++) {
                Digraph D2 = D;
                int op = rng() % 3;
                int u = rng() % D2.n;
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
                        D2.del_arc(u, v);
                        D2.add_arc(u, v2);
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
                    t1_fails++;
                    // Test EVERY minimizer v* (worst-case minimizer!)
                    for (int v = 0; v < D2.n; v++) {
                        int del = 0; uint64_t Sv = 0;
                        margin_t1(D2, v, &del, &Sv);
                        if (del != ds) continue;
                        int best_vx = -999, best_sx = -999, best_kx2_vx = -999, best_s_nd = -999;
                        for (uint64_t m = D2.out[v]; m; m &= m - 1) {
                            int x = __builtin_ctzll(m);
                            int mvx = margin_t2_arc(D2, v, x);
                            best_vx = max(best_vx, mvx);
                            int kx = __builtin_popcountll(D2.out[x] & Sv);
                            if (kx == 2) best_kx2_vx = max(best_kx2_vx, mvx);
                        }
                        for (uint64_t m = Sv; m; m &= m - 1) {
                            int s = __builtin_ctzll(m);
                            for (uint64_t m2 = D2.out[s]; m2; m2 &= m2 - 1) {
                                int x = __builtin_ctzll(m2);
                                int msx = margin_t2_arc(D2, s, x);
                                best_sx = max(best_sx, msx);
                                if (!D2.has_arc(x, s)) best_s_nd = max(best_s_nd, msx);
                            }
                        }
                        if (best_vx < 0) fail_vx++;
                        if (best_sx < 0) fail_sx++;
                        if (max(best_vx, best_sx) < 0) fail_vx_or_sx++;
                        if (best_kx2_vx < 0) fail_kx2_vx++;
                        if (max(best_vx, best_s_nd) < 0) fail_s_to_x_nodigon_or_vx++;
                    }
                }
                if (nxt_t1 <= cur_t1 || (rng() % 100 < 15 && nxt_t1 <= 0)) {
                    D = move(D2);
                    cur_t1 = nxt_t1;
                }
            }
        }
    }
    cout << "  t1_fails=" << t1_fails << " fail_vx=" << fail_vx << " fail_sx=" << fail_sx
         << " fail_vx_or_sx=" << fail_vx_or_sx << " fail_kx2_vx=" << fail_kx2_vx
         << " fail_vx_or_s_nodigon=" << fail_s_to_x_nodigon_or_vx << "\n";
}

// Target 2B: Seeded SA on sink-bearing Delta^+ <= 4
void test_sink_bearing_delta4() {
    cout << "=== Target 2B: Seeded SA on Sink-Bearing Delta^+<=4 ===\n";
    // Build seeds by replacing some leaves of G18_ori or G18_dig2 with sinks!
    auto make_sink_seed = [&](bool digon, int num_sinks_replace) {
        Digraph D = build_Ck_Im_partner(3, 2, 2, digon);
        // Leaves are 6..17. Turn first num_sinks_replace leaves into sinks!
        for (int i = 0; i < num_sinks_replace && 6 + i < D.n; i++) {
            int lf = 6 + i;
            for (int v = 0; v < D.n; v++) if (D.has_arc(lf, v)) D.del_arc(lf, v);
        }
        return D;
    };
    for (bool ori : {true, false}) {
        for (bool d1_only : {true, false}) {
            if (!ori && d1_only) continue;
            int best_t1 = 999, best_t12a = 999, best_all = 999, t1_fails = 0;
            Digraph best_D;
            for (int ns : {1, 2, 3, 4, 6}) {
                for (int r = 0; r < 30; r++) {
                    Digraph D = make_sink_seed(!ori, ns);
                    auto cur = full_eval(D);
                    auto sc = [&](const FullEval& e) {
                        return max({e.max_t1, e.max_t2_arc, e.max_t2_is}) * 100 + max(e.max_t1, e.max_t2_arc) * 10 + e.max_t1;
                    };
                    int cur_sc = sc(cur);
                    for (int st = 0; st < 300; st++) {
                        Digraph D2 = D;
                        int op = rng() % 4;
                        if (op == 0) { // add arc from non-sink
                            int u = rng() % D2.n;
                            int v = rng() % D2.n;
                            if (u == v || D2.d_out(u) == 0 || D2.d_out(u) >= 4 || D2.has_arc(u, v)) continue;
                            if (ori && D2.has_arc(v, u)) continue;
                            if (d1_only && D2.d_out(v) == 0 && D2.d_in(v) >= 1) continue;
                            D2.add_arc(u, v);
                        } else if (op == 1) { // del arc
                            int u = rng() % D2.n;
                            if (D2.d_out(u) <= 1) continue;
                            vector<int> nb;
                            for (uint64_t m = D2.out[u]; m; m &= m - 1) nb.push_back(__builtin_ctzll(m));
                            int v = nb[rng() % nb.size()];
                            if (D2.d_in(v) <= 1) continue;
                            D2.del_arc(u, v);
                        } else if (op == 2) { // rewire
                            int u = rng() % D2.n;
                            if (D2.d_out(u) == 0) continue;
                            vector<int> nb;
                            for (uint64_t m = D2.out[u]; m; m &= m - 1) nb.push_back(__builtin_ctzll(m));
                            int v = nb[rng() % nb.size()];
                            int v2 = rng() % D2.n;
                            if (D2.d_in(v) <= 1 || v2 == u || v2 == v || D2.has_arc(u, v2)) continue;
                            if (ori && D2.has_arc(v2, u)) continue;
                            if (d1_only && D2.d_out(v2) == 0 && D2.d_in(v2) >= 1) continue;
                            D2.del_arc(u, v);
                            D2.add_arc(u, v2);
                        } else { // toggle a vertex to sink or non-sink
                            int u = rng() % D2.n;
                            if (D2.d_out(u) == 1 && D2.num_sinks() < 8) {
                                int v = __builtin_ctzll(D2.out[u]);
                                if (D2.d_in(v) > 1 && (!d1_only || D2.d_in(u) == 1)) D2.del_arc(u, v);
                            }
                        }
                        if (!D2.source_free() || D2.num_sinks() == 0) continue;
                        if (d1_only && !D2.sinks_d1()) continue;
                        auto nxt = full_eval(D2);
                        if (nxt.max_t1 < 0) t1_fails++;
                        int m_all = max({nxt.max_t1, nxt.max_t2_arc, nxt.max_t2_is});
                        int m_12a = max(nxt.max_t1, nxt.max_t2_arc);
                        if (m_all < best_all) { best_all = m_all; best_D = D2; }
                        if (m_12a < best_t12a) best_t12a = m_12a;
                        if (nxt.max_t1 < best_t1) best_t1 = nxt.max_t1;
                        int nxt_sc = sc(nxt);
                        if (nxt_sc <= cur_sc || (rng() % 100 < 10 && nxt_sc <= cur_sc + 100)) {
                            D = move(D2); cur = nxt; cur_sc = nxt_sc;
                        }
                    }
                }
            }
            cout << "  ori=" << ori << " d1_only=" << d1_only
                 << " t1_fails=" << t1_fails << " min_t1=" << best_t1
                 << " min_max(t1,t2arc)=" << best_t12a << " min_all_t<=2=" << best_all << "\n";
            if (best_all < 0) {
                cout << "    WITNESS (n=" << best_D.n << ", sinks=" << best_D.num_sinks() << "):";
                for (int i = 0; i < best_D.n; i++) cout << " " << best_D.out[i];
                cout << "\n";
            }
        }
    }
}

int main() {
    // Target 3: Exact structured check on Delta^+ <= 5
    cout << "=== Target 3: Delta^+ <= 5 Structured Families ===\n";
    for (auto [name, D] : vector<pair<string, Digraph>>{
        {"C3[I3]+2partner (n=27, ori, d+=5)", build_Ck_Im_partner(3, 3, 2, false)},
        {"C4[I3]+2partner (n=36, ori, d+=5)", build_Ck_Im_partner(4, 3, 2, false)},
        {"C3[I3]+2partner_1p (n=27, ori, d+=5)", build_Ck_Im_1partner(3, 3, 2, false)},
        {"C4[I3]+2partner_1p (n=36, ori, d+=5)", build_Ck_Im_1partner(4, 3, 2, false)},
        {"C3[I2]+3partner (n=24, ori, d+=5)", build_Ck_Im_partner(3, 2, 3, false)},
        {"C3[I2]+3digpartner (n=24, dig, d+=5)", build_Ck_Im_partner(3, 2, 3, true)},
    }) {
        auto e = full_eval(D);
        cout << "  " << name << ": max_t1=" << e.max_t1 << " max_t2_arc=" << e.max_t2_arc
             << " max_t2_is=" << e.max_t2_is << " Delta*=" << e.delta_star << "\n";
    }

    test_digon_local_selectors();
    test_sink_bearing_delta4();
    return 0;
}
