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
    bool sinks_d1() const {
        for (int i = 0; i < n; i++) if (!out[i] && d_in(i) != 1) return false;
        return true;
    }
};

struct EvalResult {
    int max_t1 = -999, max_t2_arc = -999, max_t2_is = -999;
    int delta_star = 999;
    int delta_star_W = 999;
};

int margin_t1(const Digraph& D, int v, int* out_delta = nullptr) {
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

EvalResult evaluate(const Digraph& D, bool need_t2 = true) {
    EvalResult r;
    for (int v = 0; v < D.n; v++) {
        int del = 0;
        int m1 = margin_t1(D, v, &del);
        r.max_t1 = max(r.max_t1, m1);
        r.delta_star = min(r.delta_star, del);
        if (D.d_out(v) > 0) r.delta_star_W = min(r.delta_star_W, del);
    }
    if (!need_t2) return r;
    for (int u = 0; u < D.n; u++) {
        for (uint64_t m = D.out[u]; m; m &= m - 1) {
            int v = __builtin_ctzll(m);
            r.max_t2_arc = max(r.max_t2_arc, margin_t2_arc(D, u, v));
        }
        for (int v = u + 1; v < D.n; v++) {
            if (!D.has_arc(u, v) && !D.has_arc(v, u)) {
                r.max_t2_is = max(r.max_t2_is, margin_t2_is(D, u, v));
            }
        }
    }
    return r;
}

Digraph build_C4_I3_2partner() {
    Digraph D(36);
    for (int b = 0; b < 4; b++) {
        int nb = (b + 1) % 4;
        for (int i = 0; i < 3; i++) {
            int h = 3 * b + i;
            for (int j = 0; j < 3; j++) D.add_arc(h, 3 * nb + j);
            int l1 = 12 + 2 * h;
            int l2 = 12 + 2 * h + 1;
            D.add_arc(h, l1);
            D.add_arc(h, l2);
            D.add_arc(l1, 3 * b + (i + 1) % 3);
            D.add_arc(l2, 3 * b + (i + 2) % 3);
        }
    }
    return D;
}

Digraph build_G18_dig2() {
    // C_3[I_2] + 2 digon-partner-leaves per hub (n=18, 2<=d+<=4)
    Digraph D(18);
    for (int b = 0; b < 3; b++) {
        int nb = (b + 1) % 3;
        for (int i = 0; i < 2; i++) {
            int h = 2 * b + i;
            for (int j = 0; j < 2; j++) D.add_arc(h, 2 * nb + j);
            int l1 = 6 + 2 * h;
            int l2 = 6 + 2 * h + 1;
            D.add_arc(h, l1); D.add_arc(l1, h);
            D.add_arc(h, l2); D.add_arc(l2, h);
            D.add_arc(l1, 2 * b + (1 - i));
            D.add_arc(l2, 2 * b + (1 - i));
        }
    }
    return D;
}

mt19937_64 rng(42);

Digraph random_digraph(int n, int max_d, bool oriented, bool allow_sinks, bool sinks_d1, int num_sinks) {
    Digraph D(n);
    int W = allow_sinks ? (n - num_sinks) : n;
    for (int i = 0; i < W; i++) D.add_arc(i, (i + 1) % W);
    for (int z = W; z < n; z++) {
        int k = sinks_d1 ? 1 : (1 + (rng() % 2));
        for (int t = 0; t < k; t++) {
            for (int tries = 0; tries < 20; tries++) {
                int u = rng() % W;
                if (!D.has_arc(u, z) && D.d_out(u) < max_d) {
                    D.add_arc(u, z);
                    break;
                }
            }
        }
    }
    int extra = W * (max_d - 1);
    for (int e = 0; e < extra; e++) {
        int u = rng() % W;
        int v = rng() % W;
        if (u == v || D.has_arc(u, v) || D.d_out(u) >= max_d) continue;
        if (oriented && D.has_arc(v, u)) continue;
        if (rng() % 3 == 0) D.add_arc(u, v);
    }
    return D;
}

void run_sa(const string& label, int n, int max_d, bool oriented, bool allow_sinks, bool sinks_d1, int num_sinks, int restarts, int steps, bool maximize_delta_star = false) {
    int best_all = 999, best_t1_t2arc = 999, best_t1 = 999;
    int max_ds_on_t1fail = -999;
    int t1_fail_cnt = 0;
    Digraph best_D(n);
    bool have_best = false;

    for (int r = 0; r < restarts; r++) {
        Digraph D = random_digraph(n, max_d, oriented, allow_sinks, sinks_d1, num_sinks);
        if (!D.source_free() || (!allow_sinks && !D.sink_free())) continue;
        auto cur = evaluate(D, !maximize_delta_star);
        auto score = [&](const EvalResult& e) -> int {
            if (maximize_delta_star) {
                if (e.max_t1 >= 0) return 100 + e.max_t1 * 10 - e.delta_star;
                return -10 * e.delta_star;
            }
            int m_all = max({e.max_t1, e.max_t2_arc, e.max_t2_is});
            int m_12a = max(e.max_t1, e.max_t2_arc);
            return m_all * 100 + m_12a * 10 + e.max_t1;
        };
        int cur_sc = score(cur);

        for (int st = 0; st < steps; st++) {
            int W = allow_sinks ? (n - num_sinks) : n;
            Digraph D2 = D;
            int op = rng() % 3;
            if (op == 0) {
                int u = rng() % W;
                int v = rng() % n;
                if (u == v || D2.has_arc(u, v) || D2.d_out(u) >= max_d) continue;
                if (oriented && D2.has_arc(v, u)) continue;
                if (allow_sinks && v >= W && sinks_d1 && D2.d_in(v) >= 1) continue;
                D2.add_arc(u, v);
            } else if (op == 1) {
                int u = rng() % W;
                if (D2.d_out(u) <= 1) continue;
                vector<int> nbrs;
                for (uint64_t m = D2.out[u]; m; m &= m - 1) nbrs.push_back(__builtin_ctzll(m));
                int v = nbrs[rng() % nbrs.size()];
                if (D2.d_in(v) <= 1) continue;
                D2.del_arc(u, v);
            } else {
                int u = rng() % W;
                if (D2.d_out(u) == 0) continue;
                vector<int> nbrs;
                for (uint64_t m = D2.out[u]; m; m &= m - 1) nbrs.push_back(__builtin_ctzll(m));
                int v = nbrs[rng() % nbrs.size()];
                if (D2.d_in(v) <= 1) continue;
                int v2 = rng() % n;
                if (v2 == u || v2 == v || D2.has_arc(u, v2)) continue;
                if (oriented && D2.has_arc(v2, u)) continue;
                if (allow_sinks && v2 >= W && sinks_d1 && D2.d_in(v2) >= 1) continue;
                D2.del_arc(u, v);
                D2.add_arc(u, v2);
            }
            if (!D2.source_free() || (!allow_sinks && !D2.sink_free())) continue;
            if (allow_sinks && sinks_d1 && !D2.sinks_d1()) continue;
            auto nxt = evaluate(D2, !maximize_delta_star);
            int nxt_sc = score(nxt);
            if (nxt.max_t1 < 0) {
                t1_fail_cnt++;
                if (nxt.delta_star > max_ds_on_t1fail) {
                    max_ds_on_t1fail = nxt.delta_star;
                    if (maximize_delta_star) { best_D = D2; have_best = true; }
                }
            }
            if (!maximize_delta_star) {
                int m_all = max({nxt.max_t1, nxt.max_t2_arc, nxt.max_t2_is});
                int m_12a = max(nxt.max_t1, nxt.max_t2_arc);
                if (m_all < best_all) { best_all = m_all; best_D = D2; have_best = true; }
                if (m_12a < best_t1_t2arc) best_t1_t2arc = m_12a;
                if (nxt.max_t1 < best_t1) best_t1 = nxt.max_t1;
            }
            double temp = 3.0 * (1.0 - (double)st / steps) + 0.2;
            if (nxt_sc <= cur_sc || exp((cur_sc - nxt_sc) / temp) > (double)(rng() % 10000) / 10000.0) {
                D = move(D2);
                cur = nxt;
                cur_sc = nxt_sc;
            }
        }
    }
    cout << "[" << label << "] ";
    if (maximize_delta_star) {
        cout << "t1_fails=" << t1_fail_cnt << " max_Delta*_on_t1fail=" << max_ds_on_t1fail << "\n";
    } else {
        cout << "t1_fails=" << t1_fail_cnt << " min_t1=" << best_t1
             << " min_max(t1,t2arc)=" << best_t1_t2arc
             << " min_all_t<=2=" << best_all << "\n";
    }
    if (have_best && ((!maximize_delta_star && best_all < 0) || (maximize_delta_star && max_ds_on_t1fail >= 1))) {
        cout << "  WITNESS (n=" << best_D.n << "):";
        for (int i = 0; i < best_D.n; i++) cout << " " << best_D.out[i];
        cout << "\n";
    }
}

int main() {
    auto C4 = build_C4_I3_2partner();
    auto eC4 = evaluate(C4, true);
    cout << "C4[I3]+2partner (n=36, ori sf, Delta+=5): max_t1=" << eC4.max_t1
         << " max_t2_arc=" << eC4.max_t2_arc << " max_t2_is=" << eC4.max_t2_is
         << " Delta*=" << eC4.delta_star << "\n";

    auto G18 = build_G18_dig2();
    auto eG18 = evaluate(G18, true);
    cout << "G18_dig2 (n=18, dig sf, 2<=d+<=4): max_t1=" << eG18.max_t1
         << " max_t2_arc=" << eG18.max_t2_arc << " max_t2_is=" << eG18.max_t2_is
         << " Delta*=" << eG18.delta_star << "\n";
    for (int u = 0; u < G18.n; u++) {
        int del = 0;
        int m1 = margin_t1(G18, u, &del);
        if (u == 0 || u == 6) {
            cout << "  v=" << u << " d+=" << G18.d_out(u) << " m1=" << m1 << " Delta=" << del << " arcs:";
            for (uint64_t m = G18.out[u]; m; m &= m - 1) {
                int v = __builtin_ctzll(m);
                cout << " (" << u << "->" << v << ":" << margin_t2_arc(G18, u, v) << ")";
            }
            cout << "\n";
        }
    }

    for (int ns : {1, 2, 4, 6}) {
        run_sa("Ori_Delta4_d1sinks_n" + to_string(12+ns) + "_s" + to_string(ns), 12+ns, 4, true, true, true, ns, 40, 400, false);
        run_sa("Dig_Delta4_anysinks_n" + to_string(12+ns) + "_s" + to_string(ns), 12+ns, 4, false, true, false, ns, 40, 400, false);
    }
    run_sa("Ori_Delta4_d1sinks_n21_s3", 21, 4, true, true, true, 3, 40, 400, false);
    run_sa("Ori_Delta4_d1sinks_n25_s5", 25, 4, true, true, true, 5, 40, 400, false);
    run_sa("Dig_Delta4_anysinks_n21_s4", 21, 4, false, true, false, 4, 40, 400, false);

    run_sa("Ori_Delta5_sf_n18_Delta*", 18, 5, true, false, false, 0, 60, 600, true);
    run_sa("Ori_Delta5_sf_n24_Delta*", 24, 5, true, false, false, 0, 60, 600, true);
    run_sa("Dig_Delta5_sf_n18_Delta*", 18, 5, false, false, false, 0, 60, 600, true);
    run_sa("Dig_Delta5_sf_n24_Delta*", 24, 5, false, false, false, 0, 60, 600, true);
    return 0;
}
