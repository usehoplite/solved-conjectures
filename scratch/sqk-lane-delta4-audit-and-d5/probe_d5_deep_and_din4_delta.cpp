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
        for (uint64_t m = A; m; m &= m - 1) {
            if (D.out[__builtin_ctzll(m)] & A) { ok = false; break; }
        }
        if (!ok) continue;
        uint64_t Q0 = A | S;
        uint64_t nQ0 = 0;
        for (uint64_t m = Q0; m; m &= m - 1) nQ0 |= D.out[__builtin_ctzll(m)];
        uint64_t n2Q0 = 0;
        for (uint64_t m = nQ0; m; m &= m - 1) n2Q0 |= D.out[__builtin_ctzll(m)];
        if ((np & ~(Q0 | nQ0 | n2Q0)) == 0) {
            best_a = min(best_a, __builtin_popcount(mask));
        }
    }
    if (best_a == 999) return -999;
    return __builtin_popcountll(U) - 2 * (__builtin_popcountll(S) + best_a);
}

int eval_peel_X(const Digraph& D, uint64_t X) {
    uint64_t all = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1ULL);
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
    int q_cnt = __builtin_popcountll(S) + best_a;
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

Digraph build_ck_im_partner_exact(int k, int m, int p, int partner_mode) {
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
                if (partner_mode == 0) {
                    D.add_arc(lf, b * m + (i + 1) % m);
                } else if (partner_mode == 1) {
                    D.add_arc(lf, b * m + (i + 1) % m);
                    if (m >= 3) D.add_arc(lf, b * m + (i + 2) % m);
                } else {
                    for (int j = 0; j < m; j++) if (j != i) D.add_arc(lf, b * m + j);
                }
            }
        }
    }
    return D;
}

void report_graph(const string& name, const Digraph& D) {
    int max_t1 = -999, min_delta = 999, max_peel1 = -999;
    for (int v = 0; v < D.n; v++) {
        int d = 0;
        max_t1 = max(max_t1, eval_t1_margin(D, v, &d));
        min_delta = min(min_delta, d);
        max_peel1 = max(max_peel1, eval_peel_X(D, 1ULL << v));
    }
    int max_t2_arc = -999, max_t2_is = -999, max_peel2_arc = -999;
    for (int u = 0; u < D.n; u++) {
        for (int v = 0; v < D.n; v++) {
            if (u == v) continue;
            if (D.has_arc(u, v)) {
                max_t2_arc = max(max_t2_arc, eval_general_X_margin(D, (1ULL << u) | (1ULL << v)));
                max_peel2_arc = max(max_peel2_arc, eval_peel_X(D, (1ULL << u) | (1ULL << v)));
            } else if (u < v && !D.has_arc(v, u)) {
                max_t2_is = max(max_t2_is, eval_general_X_margin(D, (1ULL << u) | (1ULL << v)));
            }
        }
    }
    int max_p3 = -999, max_t3_any = -999;
    for (int u = 0; u < D.n; u++) {
        for (uint64_t m1 = D.out[u]; m1; m1 &= m1 - 1) {
            int x1 = __builtin_ctzll(m1);
            for (uint64_t m2 = D.out[x1]; m2; m2 &= m2 - 1) {
                int x2 = __builtin_ctzll(m2);
                if (x2 != u) max_p3 = max(max_p3, eval_general_X_margin(D, (1ULL << u) | (1ULL << x1) | (1ULL << x2)));
            }
        }
    }
    if (D.n <= 36) {
        for (int a = 0; a < D.n; a++)
            for (int b = a + 1; b < D.n; b++)
                for (int c = b + 1; c < D.n; c++)
                    max_t3_any = max(max_t3_any, eval_general_X_margin(D, (1ULL << a) | (1ULL << b) | (1ULL << c)));
    }
    cout << name << " (n=" << D.n << ", D+=" << D.max_dout() << ", D-=" << D.max_din() << "): "
         << "Delta*=" << min_delta << " t1=" << max_t1 << " peel1=" << max_peel1
         << " t2_arc=" << max_t2_arc << " peel2_arc=" << max_peel2_arc << " t2_is=" << max_t2_is
         << " P3=" << max_p3 << " any_t3=" << max_t3_any << "\n";
}

int main() {
    cout << "=== EXACT PARTNER CONSTRUCTIONS AT DELTA^+ = 5 ===\n";
    report_graph("C3[I3]+2p (mode0, d+(p)=1)", build_ck_im_partner_exact(3, 3, 2, 0));
    report_graph("C4[I3]+2p (mode0, d+(p)=1)", build_ck_im_partner_exact(4, 3, 2, 0));
    report_graph("C3[I2]+3p (mode0, d+(p)=1)", build_ck_im_partner_exact(3, 2, 3, 0));
    report_graph("C3[I3]+2p (mode1, d+(p)=2)", build_ck_im_partner_exact(3, 3, 2, 1));
    report_graph("C4[I3]+2p (mode1, d+(p)=2)", build_ck_im_partner_exact(4, 3, 2, 1));

    cout << "=== DEEP SA ON DELTA^+ <= 5 (SEEDED FROM mode0) ===\n";
    mt19937_64 rng(123456789ULL);
    for (int allow_dig = 0; allow_dig <= 1; allow_dig++) {
        int t1_fails = 0, t2_fails = 0, p3_fails = 0, peel1_fails = 0, peel2_fails = 0;
        int max_delta = -999, min_p3 = 999, min_peel1 = 999, min_peel2 = 999;
        for (int run = 0; run < 60; run++) {
            Digraph D = (run % 3 == 0) ? build_ck_im_partner_exact(3, 3, 2, 0)
                      : (run % 3 == 1) ? build_ck_im_partner_exact(3, 2, 3, 0)
                                       : build_ck_im_partner_exact(4, 3, 2, 0);
            auto eval_obj = [](const Digraph& G) -> pair<int, int> {
                int mx = -999, md = 999;
                for (int v = 0; v < G.n; v++) {
                    int d = 0;
                    mx = max(mx, eval_t1_margin(G, v, &d));
                    md = min(md, d);
                }
                return {mx, md};
            };
            auto cur = eval_obj(D);
            for (int step = 0; step < 600; step++) {
                Digraph C = D;
                int u = rng() % C.n, v = rng() % C.n;
                if (u == v) continue;
                int op = rng() % 3;
                if (op == 0 && !C.has_arc(u, v) && C.d_out(u) < 5 && (allow_dig || !C.has_arc(v, u))) C.add_arc(u, v);
                else if (op == 1 && C.has_arc(u, v) && C.d_out(u) > 1 && C.d_in(v) > 1) C.del_arc(u, v);
                else if (op == 2 && C.has_arc(u, v) && C.d_in(v) > 1) {
                    int w = rng() % C.n;
                    if (w != u && !C.has_arc(u, w) && (allow_dig || !C.has_arc(w, u))) {
                        C.del_arc(u, v); C.add_arc(u, w);
                    }
                } else continue;
                if (!C.source_free() || !C.sink_free() || C.max_dout() > 5) continue;
                auto nx = eval_obj(C);
                int sc = (cur.first < 0 ? 100 : -cur.first * 10) + cur.second * 30;
                int sn = (nx.first < 0 ? 100 : -nx.first * 10) + nx.second * 30;
                if (sn >= sc || (rng() % 100 < 3)) {
                    D = C; cur = nx;
                    if (cur.first < 0) {
                        t1_fails++;
                        max_delta = max(max_delta, cur.second);
                        int mp1 = -999;
                        for (int a = 0; a < D.n; a++) mp1 = max(mp1, eval_peel_X(D, 1ULL << a));
                        min_peel1 = min(min_peel1, mp1);
                        if (mp1 < 0) peel1_fails++;
                        int mx2 = -999;
                        for (int a = 0; a < D.n && mx2 < 0; a++)
                            for (uint64_t m = D.out[a]; m && mx2 < 0; m &= m - 1)
                                mx2 = max(mx2, eval_general_X_margin(D, (1ULL << a) | (1ULL << __builtin_ctzll(m))));
                        if (mx2 < 0) {
                            t2_fails++;
                            int mp2 = -999, mx3 = -999;
                            for (int a = 0; a < D.n; a++) {
                                for (uint64_t m1 = D.out[a]; m1; m1 &= m1 - 1) {
                                    int b = __builtin_ctzll(m1);
                                    mp2 = max(mp2, eval_peel_X(D, (1ULL << a) | (1ULL << b)));
                                    for (uint64_t m2 = D.out[b]; m2; m2 &= m2 - 1) {
                                        int c = __builtin_ctzll(m2);
                                        if (c != a) mx3 = max(mx3, eval_general_X_margin(D, (1ULL << a) | (1ULL << b) | (1ULL << c)));
                                    }
                                }
                            }
                            min_peel2 = min(min_peel2, mp2);
                            if (mp2 < 0) peel2_fails++;
                            min_p3 = min(min_p3, mx3);
                            if (mx3 < 0) p3_fails++;
                        }
                    }
                }
            }
        }
        cout << "D+<=5 (digons=" << allow_dig << "): t1_fails=" << t1_fails
             << " t2_fails=" << t2_fails << " p3_fails=" << p3_fails
             << " peel1_fails=" << peel1_fails << " peel2_fails=" << peel2_fails
             << " max_Delta*=" << max_delta << " min_P3=" << min_p3
             << " min_peel1=" << min_peel1 << " min_peel2=" << min_peel2 << "\n";
    }

    cout << "=== AGGRESSIVE SA ON ORIENTED DELTA^-(D) <= 4 (TESTING Delta*_W <= 0) ===\n";
    int din4_t1_fails = 0, din4_max_dW = -999, din4_pos_dW = 0;
    int din4_max_dout_seen = 0;
    for (int run = 0; run < 200; run++) {
        Digraph D = (run < 60) ? build_ck_im_partner_exact(3, 2, 2, 0)
                  : (run < 120) ? build_ck_im_partner_exact(4, 2, 2, 0)
                  : Digraph(15 + (run % 16));
        if (run >= 120) {
            for (int v = 0; v < D.n; v++) D.add_arc((v + D.n - 1) % D.n, v);
            for (int v = 0; v < D.n; v++) {
                int target = 1 + (rng() % 4);
                for (int t = 0; t < 20 && D.d_in(v) < target; t++) {
                    int u = rng() % D.n;
                    if (u != v && !D.has_arc(u, v) && !D.has_arc(v, u)) D.add_arc(u, v);
                }
            }
        }
        auto eval_obj = [](const Digraph& G) -> pair<int, int> {
            int mx = -999, md = 999;
            for (int v = 0; v < G.n; v++) {
                int d = 0;
                mx = max(mx, eval_t1_margin(G, v, &d));
                if (G.d_out(v) > 0) md = min(md, d);
            }
            return {mx, md};
        };
        auto cur = eval_obj(D);
        for (int step = 0; step < 1000; step++) {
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
            int sc = (cur.first < 0 ? 100 : -cur.first * 10) + cur.second * 50;
            int sn = (nx.first < 0 ? 100 : -nx.first * 10) + nx.second * 50;
            if (sn >= sc || (rng() % 100 < 4)) {
                D = C; cur = nx;
                if (cur.first < 0) {
                    din4_t1_fails++;
                    din4_max_dW = max(din4_max_dW, cur.second);
                    din4_max_dout_seen = max(din4_max_dout_seen, D.max_dout());
                    if (cur.second > 0) {
                        din4_pos_dW++;
                        if (din4_pos_dW <= 2) {
                            cout << "FOUND_DIN4_POS_DELTAW n=" << D.n << " D+=" << D.max_dout()
                                 << " D-=" << D.max_din() << " Delta*W=" << cur.second << " t1=" << cur.first << "\n";
                        }
                    }
                }
            }
        }
    }
    cout << "Oriented Delta^-<=4: t1_fails=" << din4_t1_fails
         << " max_Delta*W=" << din4_max_dW << " pos_Delta*W=" << din4_pos_dW
         << " max_dout_seen=" << din4_max_dout_seen << "\n";
    return 0;
}
