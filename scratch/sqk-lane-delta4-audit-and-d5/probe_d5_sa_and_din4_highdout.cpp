#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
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
    int max_dout() const {
        int m = 0;
        for (int i = 0; i < n; i++) m = max(m, d_out(i));
        return m;
    }
    int max_din() const {
        int m = 0;
        for (int i = 0; i < n; i++) m = max(m, d_in(i));
        return m;
    }
};

int eval_t1_margin(const Digraph& D, int v, int* out_delta = nullptr) {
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
    return __builtin_popcountll(U) - 2 * (s_cnt + a1);
}

int eval_peel_t1(const Digraph& D, int v) {
    uint64_t all = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1ULL);
    uint64_t np = (1ULL << v) | D.out[v];
    uint64_t S = 0;
    for (int w = 0; w < D.n; w++) {
        if (!((np >> w) & 1ULL) && (D.in[w] & ~np) == 0) S |= (1ULL << w);
    }
    uint64_t nS = 0;
    for (uint64_t m = S; m; m &= m - 1) nS |= D.out[__builtin_ctzll(m)];
    uint64_t U = np | S | nS;
    int a1 = ((nS >> v) & 1ULL) ? 0 : 1;
    int q_cnt = __builtin_popcountll(S) + a1;
    uint64_t H = all & ~U;
    while (H) {
        int src = -1;
        for (uint64_t m = H; m; m &= m - 1) {
            int w = __builtin_ctzll(m);
            if ((D.in[w] & H) == 0) { src = w; break; }
        }
        if (src == -1) break;
        uint64_t outH = D.out[src] & H;
        if (outH == 0) H &= ~(1ULL << src);
        else { q_cnt++; H &= ~((1ULL << src) | outH); }
    }
    return (D.n - __builtin_popcountll(H)) - 2 * q_cnt;
}

int eval_general_X_margin(const Digraph& D, uint64_t X) {
    uint64_t np = X;
    for (uint64_t m = X; m; m &= m - 1) np |= D.out[__builtin_ctzll(m)];
    uint64_t S = 0;
    for (int w = 0; w < D.n; w++) {
        if (!((np >> w) & 1ULL) && (D.in[w] & ~np) == 0) S |= (1ULL << w);
    }
    uint64_t nS = 0;
    for (uint64_t m = S; m; m &= m - 1) nS |= D.out[__builtin_ctzll(m)];
    uint64_t U = np | S | nS;

    vector<int> xv;
    for (uint64_t m = X; m; m &= m - 1) xv.push_back(__builtin_ctzll(m));
    int k = xv.size();
    int best_a = 999;
    for (int mask = 0; mask < (1 << k); mask++) {
        uint64_t A = 0;
        bool ok = true;
        for (int i = 0; i < k; i++) {
            if ((mask >> i) & 1) {
                if ((nS >> xv[i]) & 1ULL) { ok = false; break; }
                A |= (1ULL << xv[i]);
            }
        }
        if (!ok) continue;
        for (uint64_t m = A; m; m &= m - 1) if (D.out[__builtin_ctzll(m)] & A) { ok = false; break; }
        if (!ok) continue;
        uint64_t Q0 = A | S;
        uint64_t nQ0 = 0;
        for (uint64_t m = Q0; m; m &= m - 1) nQ0 |= D.out[__builtin_ctzll(m)];
        uint64_t n2Q0 = 0;
        for (uint64_t m = nQ0; m; m &= m - 1) n2Q0 |= D.out[__builtin_ctzll(m)];
        if ((np & ~(Q0 | nQ0 | n2Q0)) == 0) best_a = min(best_a, __builtin_popcount(mask));
    }
    if (best_a == 999) return -999;
    return __builtin_popcountll(U) - 2 * (__builtin_popcountll(S) + best_a);
}

// Build a structured oriented Delta^- <= 4 graph with high d^+ hubs!
// Take C_3[I_1] (3 hubs h0->h1->h2->h0), give each hub p leaves that point to the SAME hub's out-neighbor?
// No: for C_3[I_1] + p leaves: hub h_b -> h_{b+1} and h_b -> p leaves; each leaf points to h_{b-1} or h_b?
// Better: take a k-regular or (m, p) gadget where hubs have d_in <= 4 and d_out = m + p (e.g., m=2, p=3 -> d_out=5,
// and each leaf points to a DIFFERENT hub or a cycle of leaves so d_in <= 4!).
Digraph build_din4_highdout_seed(int k, int m, int p) {
    // k blocks of I_m (k*m hubs), each hub has p leaves.
    // Each hub u=(b,i) has m arcs to B_{b+1} (so d_in from hubs is m <= 4).
    // Each leaf gets 1 arc from its hub (d_in = 1), and points to a hub in B_b (at most 4 - m arcs into each hub!).
    int base = k * m;
    int n = base * (1 + p);
    Digraph D(n);
    for (int b = 0; b < k; b++) {
        int nb = (b + 1) % k;
        for (int i = 0; i < m; i++) {
            int u = b * m + i;
            for (int j = 0; j < m; j++) D.add_arc(u, nb * m + j);
            for (int r = 0; r < p; r++) {
                int lf = base + u * p + r;
                D.add_arc(u, lf);
                // Point lf to another vertex in B_b if d_in < 4, else to another leaf in same block
                int tgt = b * m + (i + 1) % m;
                if (D.d_in(tgt) < 4) D.add_arc(lf, tgt);
                else {
                    int other_lf = base + (b * m + (i + 1) % m) * p + r;
                    D.add_arc(lf, other_lf);
                }
            }
        }
    }
    return D;
}

Digraph build_ck_im_partner(int k, int m, int p) {
    int base = k * m;
    int n = base * (1 + p);
    Digraph D(n);
    for (int b = 0; b < k; b++) {
        int nb = (b + 1) % k;
        for (int i = 0; i < m; i++) {
            int u = b * m + i;
            for (int j = 0; j < m; j++) D.add_arc(u, nb * m + j);
            for (int r = 0; r < p; r++) {
                int lf = base + u * p + r;
                D.add_arc(u, lf);
                D.add_arc(lf, b * m + (i + 1) % m);
            }
        }
    }
    return D;
}

int main() {
    mt19937_64 rng(20261204115ULL);

    cout << "=== TEST 1: ORIENTED DELTA^-(D) <= 4 HIGH-DOUT SEEDS & SA ===\n";
    vector<pair<string, Digraph>> seeds = {
        {"C3[I2]+3p_din4cap", build_din4_highdout_seed(3, 2, 3)},
        {"C3[I2]+4p_din4cap", build_din4_highdout_seed(3, 2, 4)},
        {"C3[I3]+2p_din4cap", build_din4_highdout_seed(3, 3, 2)},
        {"C3[I1]+3p_din4cap", build_din4_highdout_seed(3, 1, 3)},
        {"C4[I2]+2p", build_ck_im_partner(4, 2, 2)},
        {"C3[I2]+2p", build_ck_im_partner(3, 2, 2)},
    };
    for (auto& [name, D] : seeds) {
        int mx_t1 = -999, mn_dW = 999, mx_peel1 = -999;
        for (int v = 0; v < D.n; v++) {
            int d = 0;
            mx_t1 = max(mx_t1, eval_t1_margin(D, v, &d));
            if (D.d_out(v) > 0) mn_dW = min(mn_dW, d);
            mx_peel1 = max(mx_peel1, eval_peel_t1(D, v));
        }
        cout << name << " (n=" << D.n << ", D+=" << D.max_dout() << ", D-=" << D.max_din()
             << ", sf=" << D.source_free() << "): max_t1=" << mx_t1 << " Delta*W=" << mn_dW
             << " max_peel1=" << mx_peel1 << "\n";
    }

    // Deep SA on oriented Delta^- <= 4 specifically minimizing max_t1 AND maximizing Delta*W!
    int din4_t1_fail = 0, din4_pos_dW = 0, din4_max_dW = -999, din4_max_dout = 0;
    int din4_peel1_fail = 0;
    for (int run = 0; run < 150; run++) {
        Digraph D;
        if (run < 30) D = build_din4_highdout_seed(3, 2, 3);
        else if (run < 60) D = build_din4_highdout_seed(3, 3, 2);
        else if (run < 90) D = build_ck_im_partner(3, 2, 2);
        else {
            int n = 15 + (run % 18);
            D = Digraph(n);
            for (int v = 0; v < n; v++) D.add_arc((v + n - 1) % n, v);
            for (int v = 0; v < n; v++) {
                int tgt = 1 + (rng() % 4);
                for (int t = 0; t < 30 && D.d_in(v) < tgt; t++) {
                    int u = rng() % n;
                    if (u != v && !D.has_arc(u, v) && !D.has_arc(v, u)) D.add_arc(u, v);
                }
            }
        }
        auto eval_obj = [](const Digraph& G) -> tuple<int, int, int> {
            int mx = -999, md = 999, pos_sum = 0;
            for (int v = 0; v < G.n; v++) {
                int d = 0;
                int m = eval_t1_margin(G, v, &d);
                mx = max(mx, m);
                if (m >= 0) pos_sum += (m + 1);
                if (G.d_out(v) > 0) md = min(md, d);
            }
            return {mx, md, pos_sum};
        };
        auto cur = eval_obj(D);
        for (int step = 0; step < 1200; step++) {
            Digraph C = D;
            int u = rng() % C.n, v = rng() % C.n;
            if (u == v) continue;
            int op = rng() % 3;
            if (op == 0 && !C.has_arc(u, v) && !C.has_arc(v, u) && C.d_in(v) < 4) C.add_arc(u, v);
            else if (op == 1 && C.has_arc(u, v) && C.d_out(u) > 1 && C.d_in(v) > 1) C.del_arc(u, v);
            else if (op == 2 && C.has_arc(u, v) && C.d_out(u) > 1) {
                int w = rng() % C.n;
                if (w != v && !C.has_arc(w, v) && !C.has_arc(v, w)) {
                    C.del_arc(u, v); C.add_arc(w, v);
                }
            } else continue;
            if (!C.source_free() || !C.sink_free() || C.max_din() > 4) continue;
            auto nx = eval_obj(C);
            int sc = -get<2>(cur) * 10 + get<1>(cur) * 60 + (get<0>(cur) < 0 ? 200 : 0);
            int sn = -get<2>(nx) * 10 + get<1>(nx) * 60 + (get<0>(nx) < 0 ? 200 : 0);
            if (sn >= sc || (rng() % 100 < 3)) {
                D = C; cur = nx;
                if (get<0>(cur) < 0) {
                    din4_t1_fail++;
                    din4_max_dW = max(din4_max_dW, get<1>(cur));
                    din4_max_dout = max(din4_max_dout, D.max_dout());
                    int mp1 = -999;
                    for (int a = 0; a < D.n; a++) mp1 = max(mp1, eval_peel_t1(D, a));
                    if (mp1 < 0) din4_peel1_fail++;
                    if (get<1>(cur) > 0) {
                        din4_pos_dW++;
                        if (din4_pos_dW == 1) {
                            cout << "FOUND_DIN4_POS_DELTAW n=" << D.n << " D+=" << D.max_dout()
                                 << " D-=" << D.max_din() << " Delta*W=" << get<1>(cur) << " t1=" << get<0>(cur) << "\n";
                        }
                    }
                }
            }
        }
    }
    cout << "Oriented Delta^-<=4 SA: t1_fails=" << din4_t1_fail
         << " pos_Delta*W=" << din4_pos_dW << " max_Delta*W=" << din4_max_dW
         << " max_dout=" << din4_max_dout << " peel1_fails=" << din4_peel1_fail << "\n";

    cout << "=== TEST 2: DELTA^+(D) <= 5 TARGETING P3<0, PEEL1<0, DELTA*>=2 ===\n";
    // Also test C_5[I_3]+2p (n=45, D+=D-=5)
    {
        Digraph D = build_ck_im_partner(5, 3, 2);
        int mx_t1 = -999, mn_d = 999, mx_p1 = -999, mx_t2a = -999, mx_p3 = -999;
        for (int v = 0; v < D.n; v++) {
            int d = 0;
            mx_t1 = max(mx_t1, eval_t1_margin(D, v, &d));
            mn_d = min(mn_d, d);
            mx_p1 = max(mx_p1, eval_peel_t1(D, v));
            for (uint64_t m1 = D.out[v]; m1; m1 &= m1 - 1) {
                int x1 = __builtin_ctzll(m1);
                mx_t2a = max(mx_t2a, eval_general_X_margin(D, (1ULL << v) | (1ULL << x1)));
                for (uint64_t m2 = D.out[x1]; m2; m2 &= m2 - 1) {
                    int x2 = __builtin_ctzll(m2);
                    if (x2 != v) mx_p3 = max(mx_p3, eval_general_X_margin(D, (1ULL << v) | (1ULL << x1) | (1ULL << x2)));
                }
            }
        }
        cout << "C5[I3]+2p (n=" << D.n << ", D+=" << D.max_dout() << ", D-=" << D.max_din()
             << "): Delta*=" << mn_d << " t1=" << mx_t1 << " peel1=" << mx_p1
             << " t2_arc=" << mx_t2a << " P3=" << mx_p3 << "\n";
    }

    // Adversarial SA on Delta^+ <= 5 specifically trying to make peel1 < 0 OR P3 < 0 OR Delta* >= 2!
    int d5_t1_fail = 0, d5_peel1_fail = 0, d5_t2_fail = 0, d5_p3_fail = 0, d5_max_delta = -999;
    int d5_min_peel1 = 999, d5_min_p3 = 999;
    for (int run = 0; run < 80; run++) {
        bool dig = (run % 2 == 1);
        Digraph D = (run % 3 == 0) ? build_ck_im_partner(3, 3, 2)
                  : (run % 3 == 1) ? build_ck_im_partner(4, 3, 2)
                                   : build_ck_im_partner(3, 2, 3);
        auto eval_p1 = [](const Digraph& G) -> tuple<int, int, int> {
            int mx_t1 = -999, mx_p1 = -999, mn_d = 999;
            for (int v = 0; v < G.n; v++) {
                int d = 0;
                mx_t1 = max(mx_t1, eval_t1_margin(G, v, &d));
                mn_d = min(mn_d, d);
                mx_p1 = max(mx_p1, eval_peel_t1(G, v));
            }
            return {mx_t1, mx_p1, mn_d};
        };
        auto cur = eval_p1(D);
        for (int step = 0; step < 500; step++) {
            Digraph C = D;
            int u = rng() % C.n, v = rng() % C.n;
            if (u == v) continue;
            int op = rng() % 3;
            if (op == 0 && !C.has_arc(u, v) && C.d_out(u) < 5 && (dig || !C.has_arc(v, u))) C.add_arc(u, v);
            else if (op == 1 && C.has_arc(u, v) && C.d_out(u) > 1 && C.d_in(v) > 1) C.del_arc(u, v);
            else if (op == 2 && C.has_arc(u, v) && C.d_in(v) > 1) {
                int w = rng() % C.n;
                if (w != u && !C.has_arc(u, w) && (dig || !C.has_arc(w, u))) {
                    C.del_arc(u, v); C.add_arc(u, w);
                }
            } else continue;
            if (!C.source_free() || !C.sink_free() || C.max_dout() > 5) continue;
            auto nx = eval_p1(C);
            int sc = (get<0>(cur) < 0 ? 100 : -get<0>(cur) * 15) - get<1>(cur) * 20 + get<2>(cur) * 30;
            int sn = (get<0>(nx) < 0 ? 100 : -get<0>(nx) * 15) - get<1>(nx) * 20 + get<2>(nx) * 30;
            if (sn >= sc || (rng() % 100 < 3)) {
                D = C; cur = nx;
                if (get<0>(cur) < 0) {
                    d5_t1_fail++;
                    d5_max_delta = max(d5_max_delta, get<2>(cur));
                    d5_min_peel1 = min(d5_min_peel1, get<1>(cur));
                    if (get<1>(cur) < 0) d5_peel1_fail++;
                    int mx2 = -999;
                    for (int a = 0; a < D.n && mx2 < 0; a++)
                        for (uint64_t m = D.out[a]; m && mx2 < 0; m &= m - 1)
                            mx2 = max(mx2, eval_general_X_margin(D, (1ULL << a) | (1ULL << __builtin_ctzll(m))));
                    if (mx2 < 0) {
                        d5_t2_fail++;
                        int mx3 = -999;
                        for (int a = 0; a < D.n && mx3 < 0; a++)
                            for (uint64_t m1 = D.out[a]; m1 && mx3 < 0; m1 &= m1 - 1) {
                                int b = __builtin_ctzll(m1);
                                for (uint64_t m2 = D.out[b]; m2 && mx3 < 0; m2 &= m2 - 1) {
                                    int c = __builtin_ctzll(m2);
                                    if (c != a) mx3 = max(mx3, eval_general_X_margin(D, (1ULL << a) | (1ULL << b) | (1ULL << c)));
                                }
                            }
                        d5_min_p3 = min(d5_min_p3, mx3);
                        if (mx3 < 0) d5_p3_fail++;
                    }
                }
            }
        }
    }
    cout << "Delta^+<=5 SA (ori+dig): t1_fails=" << d5_t1_fail
         << " peel1_fails=" << d5_peel1_fail << " min_peel1=" << d5_min_peel1
         << " t2_fails=" << d5_t2_fail << " p3_fails=" << d5_p3_fail << " min_P3=" << d5_min_p3
         << " max_Delta*=" << d5_max_delta << "\n";
    return 0;
}
