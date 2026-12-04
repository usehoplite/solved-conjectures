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
};

struct T1Info {
    uint64_t np, S, T, U;
    int a1, delta, margin;
};

T1Info eval_t1(const Digraph& D, int v) {
    uint64_t np = (1ULL << v) | D.out[v];
    uint64_t S = 0;
    for (int w = 0; w < D.n; w++) {
        if (!((np >> w) & 1ULL) && (D.in[w] & ~np) == 0) S |= (1ULL << w);
    }
    uint64_t nS = 0;
    for (uint64_t m = S; m; m &= m - 1) nS |= D.out[__builtin_ctzll(m)];
    uint64_t U = np | S | nS;
    uint64_t T = U & ~(np | S);
    int a1 = ((nS >> v) & 1ULL) ? 0 : 1;
    int s_cnt = __builtin_popcountll(S);
    int d_v = D.d_out(v);
    int delta = s_cnt - d_v;
    int margin = __builtin_popcountll(U) - 2 * (s_cnt + a1);
    return {np, S, T, U, a1, delta, margin};
}

struct T2ArcInfo {
    uint64_t np, S, T, U;
    int a_arc, margin;
};

T2ArcInfo eval_t2_arc(const Digraph& D, int u, int x) {
    uint64_t np = (1ULL << u) | (1ULL << x) | D.out[u] | D.out[x];
    uint64_t S = 0;
    for (int w = 0; w < D.n; w++) {
        if (!((np >> w) & 1ULL) && (D.in[w] & ~np) == 0) S |= (1ULL << w);
    }
    uint64_t nS = 0;
    for (uint64_t m = S; m; m &= m - 1) nS |= D.out[__builtin_ctzll(m)];
    uint64_t U = np | S | nS;
    uint64_t T = U & ~(np | S);
    int u_hit = (nS >> u) & 1ULL;
    int x_hit = (nS >> x) & 1ULL;
    int a_arc = (u_hit && x_hit) ? 0 : 1;
    int s_cnt = __builtin_popcountll(S);
    int margin = __builtin_popcountll(U) - 2 * (s_cnt + a_arc);
    return {np, S, T, U, a_arc, margin};
}

bool verify_sqk(const Digraph& D, uint64_t Q) {
    if (__builtin_popcountll(Q) > D.n / 2) return false;
    uint64_t nQ = 0;
    for (uint64_t m = Q; m; m &= m - 1) {
        int q = __builtin_ctzll(m);
        if (D.out[q] & Q) return false;
        nQ |= D.out[q];
    }
    uint64_t n2Q = 0;
    for (uint64_t m = nQ; m; m &= m - 1) n2Q |= D.out[__builtin_ctzll(m)];
    uint64_t all = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1ULL);
    return ((Q | nQ | n2Q) & all) == all;
}

Digraph induced_sub(const Digraph& D, uint64_t mask, vector<int>& orig) {
    orig.clear();
    for (int i = 0; i < D.n; i++) if ((mask >> i) & 1ULL) orig.push_back(i);
    int k = orig.size();
    vector<int> idx(D.n, -1);
    for (int i = 0; i < k; i++) idx[orig[i]] = i;
    Digraph H(k);
    for (int i = 0; i < k; i++) {
        uint64_t m = D.out[orig[i]] & mask;
        for (; m; m &= m - 1) H.add_arc(i, idx[__builtin_ctzll(m)]);
    }
    return H;
}

// Airtight CSC + recursion using mode: 0 = R1+R2+R3 (Lane 115), 1 = R1+R3-Universal
uint64_t solve_sqk(const Digraph& D, int mode, int& r1_cnt, int& r2_cnt, int& r3_cnt) {
    if (D.n == 0) return 0;
    assert(D.source_free() && D.max_dout() <= 4);

    auto run_csc_and_recurse = [&](uint64_t U) -> uint64_t {
        uint64_t all = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1ULL);
        uint64_t H = all & ~U;
        uint64_t Q_cur = 0;
        while (H) {
            int src = -1;
            for (uint64_t m = H; m; m &= m - 1) {
                int w = __builtin_ctzll(m);
                if ((D.in[w] & H) == 0) { src = w; break; }
            }
            if (src == -1) break;
            uint64_t outH = D.out[src] & H;
            if (outH == 0) {
                H &= ~(1ULL << src);
            } else {
                Q_cur |= (1ULL << src);
                H &= ~((1ULL << src) | outH);
            }
        }
        uint64_t Q_star = 0;
        if (H) {
            vector<int> orig;
            Digraph sub = induced_sub(D, H, orig);
            uint64_t subQ = solve_sqk(sub, mode, r1_cnt, r2_cnt, r3_cnt);
            for (uint64_t m = subQ; m; m &= m - 1) Q_star |= (1ULL << orig[__builtin_ctzll(m)]);
        }
        return Q_cur | Q_star;
    };

    for (int v = 0; v < D.n; v++) {
        T1Info info = eval_t1(D, v);
        if (info.margin >= 0) {
            r1_cnt++;
            uint64_t Q_rest = run_csc_and_recurse(info.U);
            uint64_t nQ_rest = 0;
            for (uint64_t m = Q_rest; m; m &= m - 1) nQ_rest |= D.out[__builtin_ctzll(m)];
            uint64_t Q0 = info.S;
            if (info.a1 == 1 && !((nQ_rest >> v) & 1ULL)) Q0 |= (1ULL << v);
            uint64_t Q = Q0 | Q_rest;
            assert(verify_sqk(D, Q));
            return Q;
        }
    }

    int min_delta = 999;
    vector<T1Info> infos(D.n);
    for (int v = 0; v < D.n; v++) {
        infos[v] = eval_t1(D, v);
        if (D.d_out(v) > 0) min_delta = min(min_delta, infos[v].delta);
    }
    assert(min_delta == 0);

    if (mode == 1) {
        for (int v = 0; v < D.n; v++) {
            if (D.d_out(v) > 0 && infos[v].delta == 0) {
                assert(infos[v].a1 == 1 && infos[v].T == 0);
                r3_cnt++;
                uint64_t all = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1ULL);
                uint64_t H0 = all & ~infos[v].U;
                for (uint64_t m = H0; m; m &= m - 1) {
                    int w = __builtin_ctzll(m);
                    assert((D.in[w] & H0) != 0);
                }
                uint64_t Q_rest = 0;
                if (H0) {
                    vector<int> orig;
                    Digraph sub = induced_sub(D, H0, orig);
                    uint64_t subQ = solve_sqk(sub, mode, r1_cnt, r2_cnt, r3_cnt);
                    for (uint64_t m = subQ; m; m &= m - 1) Q_rest |= (1ULL << orig[__builtin_ctzll(m)]);
                }
                uint64_t nQ_rest = 0;
                for (uint64_t m = Q_rest; m; m &= m - 1) nQ_rest |= D.out[__builtin_ctzll(m)];
                int s0 = __builtin_ctzll(infos[v].S);
                uint64_t Q0 = ((nQ_rest >> v) & 1ULL) ? infos[v].S : ((1ULL << v) | (infos[v].S & ~(1ULL << s0)));
                uint64_t Q = Q0 | Q_rest;
                assert(verify_sqk(D, Q));
                return Q;
            }
        }
        assert(false);
    }

    for (int u = 0; u < D.n; u++) {
        if (D.d_out(u) == 0 || infos[u].delta != 0) continue;
        for (uint64_t m = D.out[u]; m; m &= m - 1) {
            int x = __builtin_ctzll(m);
            int kx = __builtin_popcountll(D.out[x] & infos[u].S);
            if (kx == 2) {
                T2ArcInfo ainfo = eval_t2_arc(D, u, x);
                assert(ainfo.margin >= 1);
                r2_cnt++;
                uint64_t Q_rest = run_csc_and_recurse(ainfo.U);
                uint64_t nQ_rest = 0;
                for (uint64_t mm = Q_rest; mm; mm &= mm - 1) nQ_rest |= D.out[__builtin_ctzll(mm)];
                uint64_t nS = 0;
                for (uint64_t mm = ainfo.S; mm; mm &= mm - 1) nS |= D.out[__builtin_ctzll(mm)];
                bool u_hit = ((nQ_rest | nS) >> u) & 1ULL;
                bool x_hit = ((nQ_rest | nS) >> x) & 1ULL;
                uint64_t Q0 = ainfo.S;
                if (!u_hit) Q0 |= (1ULL << u);
                else if (!x_hit) Q0 |= (1ULL << x);
                uint64_t Q = Q0 | Q_rest;
                assert(verify_sqk(D, Q));
                return Q;
            }
        }
    }

    int v_star = -1;
    for (int v = 0; v < D.n; v++) {
        if (D.d_out(v) > 0 && infos[v].delta == 0) {
            if (v_star == -1 || D.d_out(v) < D.d_out(v_star)) v_star = v;
        }
    }
    assert(v_star != -1);
    int z0 = -1;
    for (uint64_t m = infos[v_star].S; m; m &= m - 1) {
        int s = __builtin_ctzll(m);
        if (D.d_out(s) == 0) { z0 = s; break; }
    }
    assert(z0 != -1);
    r3_cnt++;
    uint64_t Q_rest = run_csc_and_recurse(infos[v_star].U);
    uint64_t nQ_rest = 0;
    for (uint64_t m = Q_rest; m; m &= m - 1) nQ_rest |= D.out[__builtin_ctzll(m)];
    uint64_t Q0 = ((nQ_rest >> v_star) & 1ULL) ? infos[v_star].S : ((1ULL << v_star) | (infos[v_star].S & ~(1ULL << z0)));
    uint64_t Q = Q0 | Q_rest;
    assert(verify_sqk(D, Q));
    return Q;
}

struct AuditStats {
    long long total_graphs = 0;
    long long t1_fail_graphs = 0;
    long long kx2_pairs = 0;
    long long r3_only_graphs = 0;
    long long lem2_fail = 0, lem3_fail = 0, lem4_fail = 0, lem5_fail = 0;
    int min_t2arc_on_kx2 = 999;
    int r1_m0 = 0, r2_m0 = 0, r3_m0 = 0;
    int r1_m1 = 0, r2_m1 = 0, r3_m1 = 0;
};

void audit_graph(const Digraph& D, AuditStats& st, bool run_solvers = true) {
    if (!D.source_free() || D.max_dout() > 4) return;
    st.total_graphs++;

    vector<T1Info> infos(D.n);
    int max_t1 = -999;
    int min_delta_W = 999;
    for (int v = 0; v < D.n; v++) {
        infos[v] = eval_t1(D, v);
        max_t1 = max(max_t1, infos[v].margin);
        if (D.d_out(v) > 0) min_delta_W = min(min_delta_W, infos[v].delta);
    }

    if (max_t1 < 0) {
        st.t1_fail_graphs++;
        if (min_delta_W != 0) st.lem3_fail++;
        bool any_kx2 = false;
        int v_star = -1;
        for (int u = 0; u < D.n; u++) {
            if (D.d_out(u) == 0 || infos[u].delta != min_delta_W) continue;
            if (v_star == -1 || D.d_out(u) < D.d_out(v_star)) v_star = u;
            for (uint64_t m = D.out[u]; m; m &= m - 1) {
                int x = __builtin_ctzll(m);
                int kx = __builtin_popcountll(D.out[x] & infos[u].S);
                int bx = D.d_out(x) - kx;
                if (D.d_out(x) > 0) {
                    if (bx < 1 || kx > 2 || (kx == 2 && (D.d_out(x) != 4 || bx != 2))) st.lem2_fail++;
                }
                if (kx == 2) {
                    any_kx2 = true;
                    st.kx2_pairs++;
                    if (infos[x].delta != 0) st.lem3_fail++;
                    T2ArcInfo ainfo = eval_t2_arc(D, u, x);
                    st.min_t2arc_on_kx2 = min(st.min_t2arc_on_kx2, ainfo.margin);
                    if (ainfo.margin < 1) st.lem4_fail++;
                }
            }
        }
        if (!any_kx2) {
            st.r3_only_graphs++;
            bool has_sink = false;
            for (uint64_t m = infos[v_star].S; m; m &= m - 1) {
                if (D.d_out(__builtin_ctzll(m)) == 0) has_sink = true;
            }
            if (!has_sink) st.lem5_fail++;
        }
    }

    if (run_solvers) {
        solve_sqk(D, 0, st.r1_m0, st.r2_m0, st.r3_m0);
        solve_sqk(D, 1, st.r1_m1, st.r2_m1, st.r3_m1);
    }
}

Digraph build_ck_im_partner(int k, int m, int p, bool digon_partner) {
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
                if (digon_partner) D.add_arc(lf, u);
                else D.add_arc(lf, b * m + (i + 1 + (r % (m - 1))) % m);
            }
        }
    }
    return D;
}

Digraph random_delta4(int n, mt19937_64& rng, bool allow_digons, double sink_prob) {
    Digraph D(n);
    vector<bool> is_sink(n, false);
    int non_sinks = 0;
    for (int i = 0; i < n; i++) {
        if (uniform_real_distribution<double>(0, 1)(rng) < sink_prob) is_sink[i] = true;
        else non_sinks++;
    }
    if (non_sinks < 2) { is_sink[0] = false; is_sink[1] = false; }
    vector<int> ns;
    for (int i = 0; i < n; i++) if (!is_sink[i]) ns.push_back(i);
    while ((int)ns.size() * 4 < n) {
        for (int i = 0; i < n && (int)ns.size() * 4 < n; i++) {
            if (is_sink[i]) { is_sink[i] = false; ns.push_back(i); }
        }
    }
    for (int v = 0; v < n; v++) {
        vector<int> cand;
        for (int u : ns) if (u != v && D.d_out(u) < 4) cand.push_back(u);
        if (cand.empty()) return Digraph(0);
        int u = cand[rng() % cand.size()];
        D.add_arc(u, v);
    }
    for (int u : ns) {
        int target = 1 + (rng() % 4);
        for (int tries = 0; tries < 20 && D.d_out(u) < target; tries++) {
            int v = rng() % n;
            if (v == u || D.has_arc(u, v)) continue;
            if (!allow_digons && D.has_arc(v, u)) continue;
            D.add_arc(u, v);
        }
    }
    return D;
}

int main() {
    mt19937_64 rng(20261204ULL);
    AuditStats st;

    audit_graph(build_ck_im_partner(3, 2, 2, false), st);
    audit_graph(build_ck_im_partner(4, 2, 2, false), st);
    audit_graph(build_ck_im_partner(3, 2, 2, true), st);
    audit_graph(build_ck_im_partner(4, 2, 2, true), st);

    {
        Digraph D = build_ck_im_partner(3, 2, 2, false);
        for (int u = 0; u < 6; u++) {
            int z = 6 + u * 2;
            for (int v = 0; v < 18; v++) D.del_arc(z, v);
        }
        audit_graph(D, st);
    }

    for (int trial = 0; trial < 20000; trial++) {
        int n = 2 + (trial % 23);
        bool dig = (trial % 2 == 1);
        double sp = (trial % 3 == 0) ? 0.0 : ((trial % 3 == 1) ? 0.25 : 0.45);
        Digraph D = random_delta4(n, rng, dig, sp);
        if (D.n > 0) audit_graph(D, st, true);
    }

    for (int seed_idx = 0; seed_idx < 80; seed_idx++) {
        int n = 10 + (seed_idx % 15);
        bool allow_dig = (seed_idx % 2 == 0);
        double sp = (seed_idx % 4 == 0) ? 0.0 : (0.15 * (seed_idx % 4));
        Digraph D = (seed_idx < 10) ? build_ck_im_partner(3, 2, 2, allow_dig) : random_delta4(n, rng, allow_dig, sp);
        if (D.n == 0) continue;
        if (seed_idx < 10 && seed_idx >= 2) {
            for (int u = 6; u < D.n; u++) {
                if (rng() % 3 == 0) {
                    for (int v = 0; v < D.n; v++) D.del_arc(u, v);
                }
            }
        }
        auto score = [](const Digraph& G) -> int {
            int mx = -999, pos = 0;
            for (int v = 0; v < G.n; v++) {
                int m = eval_t1(G, v).margin;
                mx = max(mx, m);
                if (m >= 0) pos += (m + 1);
            }
            return pos * 10 + max(0, mx + 1);
        };
        int cur_s = score(D);
        for (int step = 0; step < 600; step++) {
            Digraph C = D;
            int op = rng() % 4;
            int u = rng() % C.n, v = rng() % C.n;
            if (u == v) continue;
            if (op == 0) {
                if (!C.has_arc(u, v) && C.d_out(u) < 4 && (allow_dig || !C.has_arc(v, u))) C.add_arc(u, v);
            } else if (op == 1) {
                if (C.has_arc(u, v) && C.d_in(v) > 1) C.del_arc(u, v);
            } else if (op == 2) {
                if (C.has_arc(u, v) && C.d_in(v) > 1) {
                    int w = rng() % C.n;
                    if (w != u && !C.has_arc(u, w) && (allow_dig || !C.has_arc(w, u))) {
                        C.del_arc(u, v); C.add_arc(u, w);
                    }
                }
            } else {
                bool ok = true;
                for (uint64_t m = C.out[u]; m; m &= m - 1) if (C.d_in(__builtin_ctzll(m)) <= 1) ok = false;
                if (ok && C.d_out(u) > 0) {
                    for (int w = 0; w < C.n; w++) C.del_arc(u, w);
                }
            }
            if (!C.source_free() || C.max_dout() > 4) continue;
            int ns = score(C);
            if (ns <= cur_s || (rng() % 100 < 5)) {
                D = C; cur_s = ns;
                if (cur_s == 0) audit_graph(D, st, true);
            }
        }
        audit_graph(D, st, true);
    }

    cout << "AUDIT_DELTA4_COMPLETE\n";
    cout << "total_graphs=" << st.total_graphs << "\n";
    cout << "t1_fail_graphs=" << st.t1_fail_graphs << "\n";
    cout << "kx2_pairs=" << st.kx2_pairs << "\n";
    cout << "r3_only_graphs=" << st.r3_only_graphs << "\n";
    cout << "lem2_fail=" << st.lem2_fail << " lem3_fail=" << st.lem3_fail
         << " lem4_fail=" << st.lem4_fail << " lem5_fail=" << st.lem5_fail << "\n";
    cout << "min_t2arc_on_kx2=" << st.min_t2arc_on_kx2 << "\n";
    cout << "mode0_R1_R2_R3=" << st.r1_m0 << "/" << st.r2_m0 << "/" << st.r3_m0 << "\n";
    cout << "mode1_R1_R3univ=" << st.r1_m1 << "/" << st.r3_m1 << "\n";
    return 0;
}
