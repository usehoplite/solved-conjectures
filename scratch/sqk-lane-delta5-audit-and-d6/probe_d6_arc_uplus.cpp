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
    int max_dout() const {
        int m = 0;
        for (int i = 0; i < n; i++) m = max(m, d_out(i));
        return m;
    }
};

// Single-vertex Theorem U+ margin: >= 0 iff fires (equals 1 + |T(v)| - Delta(v))
int single_uplus_margin(const Digraph& D, int v) {
    uint64_t np = (1ULL << v) | D.out[v];
    uint64_t S = 0;
    for (int w = 0; w < D.n; w++) {
        if (!((np >> w) & 1ULL) && (D.in[w] & ~np) == 0) S |= (1ULL << w);
    }
    uint64_t nS = 0;
    for (uint64_t m = S; m; m &= m - 1) nS |= D.out[__builtin_ctzll(m)];
    uint64_t T = nS & ~(np | S);
    int s_cnt = __builtin_popcountll(S);
    int d_v = D.d_out(v);
    int t_cnt = __builtin_popcountll(T);
    return 1 + t_cnt - (s_cnt - d_v);
}

// Greedy upper bound on minimum dominating set of T_rem from S_pool
int dom_set_size(const Digraph& D, uint64_t S_pool, uint64_t T_rem) {
    int cnt = 0;
    while (T_rem) {
        int best_s = -1, best_cov = -1;
        for (uint64_t m = S_pool; m; m &= m - 1) {
            int s = __builtin_ctzll(m);
            int cov = __builtin_popcountll(D.out[s] & T_rem);
            if (cov > best_cov) { best_cov = cov; best_s = s; }
        }
        if (best_cov <= 0) return 1000000;
        cnt++;
        T_rem &= ~D.out[best_s];
        S_pool &= ~(1ULL << best_s);
    }
    return cnt;
}

// Directed-Arc Theorem U+ margin for arc u -> x1:
// Returns min_{outcomes (b_u, b_x) in {0,1}^2} (|U| - 2|Q_0|).
// Fires unconditionally iff return value >= 0!
struct ArcUInfo {
    int margin;
    int m11, m10, m01, m00;
    int np_sz, s_sz, t_sz, s1_only, s2_only;
    int au, ax; // 1 iff NOT in N+(S)
};

ArcUInfo eval_arc_uplus(const Digraph& D, int u, int x1) {
    uint64_t np = (1ULL << u) | D.out[u] | D.out[x1]; // note x1 in D.out[u]
    uint64_t S = 0;
    for (int w = 0; w < D.n; w++) {
        if (!((np >> w) & 1ULL) && (D.in[w] & ~np) == 0) S |= (1ULL << w);
    }
    uint64_t nS = 0;
    for (uint64_t m = S; m; m &= m - 1) nS |= D.out[__builtin_ctzll(m)];
    uint64_t T = nS & ~(np | S);
    int np_sz = __builtin_popcountll(np);
    int s_sz = __builtin_popcountll(S);
    int t_sz = __builtin_popcountll(T);
    int U_sz = np_sz + s_sz + t_sz;

    int au = ((nS >> u) & 1ULL) ? 0 : 1;
    int ax = ((nS >> x1) & 1ULL) ? 0 : 1;

    uint64_t S1_only = 0; // in-neighbors disjoint from N+(x1)
    uint64_t S2_only = 0; // in-neighbors disjoint from N+(u)
    for (uint64_t m = S; m; m &= m - 1) {
        int s = __builtin_ctzll(m);
        if ((D.in[s] & D.out[x1]) == 0) S1_only |= (1ULL << s);
        if ((D.in[s] & D.out[u]) == 0) S2_only |= (1ULL << s);
    }
    uint64_t nS1 = 0, nS2 = 0;
    for (uint64_t m = S1_only; m; m &= m - 1) nS1 |= D.out[__builtin_ctzll(m)];
    for (uint64_t m = S2_only; m; m &= m - 1) nS2 |= D.out[__builtin_ctzll(m)];

    int q_S = s_sz;
    int q_u = 1 + __builtin_popcountll(S2_only) + dom_set_size(D, S & ~S2_only, T & ~nS2);
    int q_x = 1 + __builtin_popcountll(S1_only) + dom_set_size(D, S & ~S1_only, T & ~nS1);

    // Outcome (1, 1): Q0 = S
    int m11 = U_sz - 2 * q_S;
    // Outcome (1, 0): if ax == 0 -> S; else min(S? no, if ax==1 we can't use S! Wait: x1 is 2-dom by Q' via u->x1, NOT 1-dom, so N+(x1) not 2-dom by Q'!)
    // So for (1, 0): if ax == 0 -> Q0 = S; if ax == 1 -> Q0 = {x1} U S1_only U S_dom.
    int m10 = (ax == 0) ? (U_sz - 2 * q_S) : (U_sz - 2 * q_x);
    // Outcome (0, 1): if au == 0 -> Q0 = S; if au == 1 -> Q0 = {u} U S2_only U S_dom.
    int m01 = (au == 0) ? (U_sz - 2 * q_S) : (U_sz - 2 * q_u);
    // Outcome (0, 0):
    int m00;
    if (au == 1) {
        // Q0 = {u} U S2_only U S_dom works regardless of ax!
        m00 = U_sz - 2 * q_u;
    } else if (ax == 0) {
        // Both au == 0 and ax == 0 -> Q0 = S!
        m00 = U_sz - 2 * q_S;
    } else {
        // au == 0 and ax == 1: pick best s* in S & N-(u)
        uint64_t cands = S & D.in[u];
        int best_q = 1000000;
        for (uint64_t m = cands; m; m &= m - 1) {
            int ss = __builtin_ctzll(m);
            uint64_t base = S1_only | (1ULL << ss);
            uint64_t cov = nS1 | D.out[ss];
            int q = 1 + __builtin_popcountll(base) + dom_set_size(D, S & ~base, T & ~cov);
            best_q = min(best_q, q);
        }
        m00 = U_sz - 2 * best_q;
    }

    int mn = min({m11, m10, m01, m00});
    return {mn, m11, m10, m01, m00, np_sz, s_sz, t_sz,
            __builtin_popcountll(S1_only), __builtin_popcountll(S2_only), au, ax};
}

// Build SL-C_k[I_r] + q-partner (oriented SC sink-free, n = k * r * (1 + q))
// Hub vertices: (c, i) for c in [0..k-1], i in [0..r-1]
// Partners of (c, i): q vertices p(c, i, j) for j in [0..q-1]
// Arcs: (c, i) -> (c+1, i') for all i' in [0..r-1]
//       (c, i) -> p(c, i, j) for all j in [0..q-1]
//       p(c, i, j) -> (c, i') for all i' != i (if r >= 2) AND/OR -> (c-1, i')?
// Wait: in Lane 115/120 SL-C_k[I_r]+qp:
//   Hub u=(c,i) has d+(u) = r + q.
//   Partner p(c,i,j) has d-(p)=1 (only from (c,i)) and sends arcs to (c-1, 0..r-1) or (c+2, ...)?
//   Wait: if p(c,i,j) -> (c+2, i'), then for u=(c,i): N+(u) = V_{c+1} U L_u,
//   S(u) = L_{V_{c+1}} (size r*q), and T(u) = N+(S(u)) \ (N+[u] U S(u)).
//   If p(c+1, i', j) -> (c, i'') for ALL i'' in [0..r-1]:
//   Then for u=(c,i), p(c+1,i',j) -> u (so a1(u)=0? No! For u=(c,i), p(c+1,i',j) -> V_{c+3} = V_c for k=3!).
//   Let's check BOTH partner-arc conventions (to V_{c-1} vs to V_c \ {u})!
Digraph make_SL_Ck_Ir_qp(int k, int r, int q, bool to_prev_layer) {
    int n = k * r * (1 + q);
    Digraph D(n);
    auto hub = [&](int c, int i) { return (c % k) * r + i; };
    auto par = [&](int c, int i, int j) { return k * r + ((c % k) * r + i) * q + j; };
    for (int c = 0; c < k; c++) {
        for (int i = 0; i < r; i++) {
            int u = hub(c, i);
            for (int ip = 0; ip < r; ip++) D.add_arc(u, hub(c + 1, ip));
            for (int j = 0; j < q; j++) {
                int p = par(c, i, j);
                D.add_arc(u, p);
                if (to_prev_layer) {
                    // p(c,i,j) -> all hubs in layer (c - 1 + k) % k?
                    // Wait: if k=3, (c+1) partners -> c, which includes u!
                    // If partner of (c,i) sends arcs to layer (c+2)%k: for k=3 that's c-1!
                    // Wait: for partner p(c,i,j) to have T(u) = empty AND a1(u)=1:
                    // For u in V_c, S(u) = partners of V_{c+1}.
                    // If partners of V_{c+1} send arcs ONLY to V_{c+1} \ {parent} (same layer!), then N+(S(u)) subseteq V_{c+1} subseteq N+(u)!
                    // So T(u) = EMPTY and a1(u) = 1!!
                    for (int ip = 0; ip < r; ip++) {
                        if (ip != i) D.add_arc(p, hub(c, ip));
                    }
                } else {
                    // Partner of (c,i) sends arcs to V_{c+1} (Wait: then d+(p)=r, and for u in V_c, N+(S(u)) = V_{c+2}, T(u) = V_{c+2})
                    for (int ip = 0; ip < r; ip++) D.add_arc(p, hub(c + 1, ip));
                }
            }
        }
    }
    return D;
}

// Build SL-T_5[I_r] + q-partner (regular 5-tournament T_5: i -> i+1, i+2 mod 5)
Digraph make_SL_T5_Ir_qp(int r, int q) {
    int k = 5;
    int n = k * r * (1 + q);
    Digraph D(n);
    auto hub = [&](int c, int i) { return (c % k) * r + i; };
    auto par = [&](int c, int i, int j) { return k * r + ((c % k) * r + i) * q + j; };
    for (int c = 0; c < k; c++) {
        for (int i = 0; i < r; i++) {
            int u = hub(c, i);
            for (int step : {1, 2})
                for (int ip = 0; ip < r; ip++) D.add_arc(u, hub(c + step, ip));
            for (int j = 0; j < q; j++) {
                int p = par(c, i, j);
                D.add_arc(u, p);
                // Same-layer partner arcs: p(c,i,j) -> hub(c, ip) for ip != i
                for (int ip = 0; ip < r; ip++)
                    if (ip != i) D.add_arc(p, hub(c, ip));
            }
        }
    }
    return D;
}

void report_graph(const string& name, const Digraph& D) {
    int best_v_m = -1e9;
    for (int v = 0; v < D.n; v++) if (D.d_out(v) > 0) best_v_m = max(best_v_m, single_uplus_margin(D, v));
    int best_arc_m = -1e9;
    int best_u = -1, best_x = -1;
    ArcUInfo best_ai{};
    for (int u = 0; u < D.n; u++) {
        for (uint64_t m = D.out[u]; m; m &= m - 1) {
            int x = __builtin_ctzll(m);
            ArcUInfo ai = eval_arc_uplus(D, u, x);
            if (ai.margin > best_arc_m) {
                best_arc_m = ai.margin;
                best_u = u; best_x = x; best_ai = ai;
            }
        }
    }
    cout << left << setw(24) << name
         << " n=" << setw(2) << D.n
         << " D+=" << D.max_dout()
         << " best_single_U+=" << setw(3) << best_v_m
         << " best_arc_U+=" << setw(3) << best_arc_m
         << " (m11=" << best_ai.m11 << ",m10=" << best_ai.m10
         << ",m01=" << best_ai.m01 << ",m00=" << best_ai.m00
         << " np=" << best_ai.np_sz << " S=" << best_ai.s_sz << " T=" << best_ai.t_sz
         << " S1=" << best_ai.s1_only << " S2=" << best_ai.s2_only
         << " au=" << best_ai.au << " ax=" << best_ai.ax << ")\n";
}

int main() {
    cout << "=== Structured Delta^+(D) = 6 Blowups ===\n";
    report_graph("SL-C3[I2]+4p (same-L)", make_SL_Ck_Ir_qp(3, 2, 4, true));
    report_graph("SL-C4[I2]+4p (same-L)", make_SL_Ck_Ir_qp(4, 2, 4, true));
    report_graph("SL-C3[I3]+3p (same-L)", make_SL_Ck_Ir_qp(3, 3, 3, true));
    report_graph("SL-C4[I3]+3p (same-L)", make_SL_Ck_Ir_qp(4, 3, 3, true));
    report_graph("SL-C3[I4]+2p (same-L)", make_SL_Ck_Ir_qp(3, 4, 2, true));
    report_graph("SL-T5[I2]+2p (same-L)", make_SL_T5_Ir_qp(2, 2));
    report_graph("SL-T5[I1]+4p (same-L)", make_SL_T5_Ir_qp(1, 4));

    // Also check sink-bearing C3[I2]+4sinks, C3[I3]+3sinks, T5[I2]+2sinks!
    auto make_Ck_Ir_qsinks = [&](int k, int r, int q) {
        int n = k * r * (1 + q);
        Digraph D(n);
        auto hub = [&](int c, int i) { return (c % k) * r + i; };
        auto snk = [&](int c, int i, int j) { return k * r + ((c % k) * r + i) * q + j; };
        for (int c = 0; c < k; c++)
            for (int i = 0; i < r; i++) {
                int u = hub(c, i);
                for (int ip = 0; ip < r; ip++) D.add_arc(u, hub(c + 1, ip));
                for (int j = 0; j < q; j++) D.add_arc(u, snk(c, i, j));
            }
        return D;
    };
    report_graph("C3[I2]+4sinks", make_Ck_Ir_qsinks(3, 2, 4));
    report_graph("C3[I3]+3sinks", make_Ck_Ir_qsinks(3, 3, 3));
    report_graph("C3[I4]+2sinks", make_Ck_Ir_qsinks(3, 4, 2));

    // Deep SA on Delta^+(D) <= 6 trying to break BOTH single-vertex U+ AND Directed-Arc U+!
    cout << "\n=== Deep SA on Delta^+(D) <= 6 (seeking BOTH single_U+ < 0 AND arc_U+ < 0) ===\n";
    mt19937_64 rng(987654321ULL);
    for (int mode = 0; mode < 4; mode++) {
        string mname = (mode == 0 ? "ori_sf" : mode == 1 ? "dig_sf" : mode == 2 ? "dig_sinks" : "ori_sinks");
        int best_combined = 100;
        Digraph best_D;
        for (int restart = 0; restart < 120; restart++) {
            int n = 14 + (restart % 25);
            Digraph D(n);
            int num_sinks = (mode >= 2) ? (int)(rng() % (n / 3 + 1)) : 0;
            int W_sz = max(2, n - num_sinks);
            for (int v = 0; v < n; v++) {
                int u = rng() % W_sz;
                if (u == v) u = (u + 1) % W_sz;
                if (D.d_out(u) < 6) D.add_arc(u, v);
                else {
                    for (int t = 0; t < W_sz; t++) {
                        int c = (u + t) % W_sz;
                        if (c != v && D.d_out(c) < 6) { D.add_arc(c, v); break; }
                    }
                }
            }
            for (int u = 0; u < W_sz; u++) {
                int tgt = 2 + (rng() % 5);
                for (int t = 0; t < 30 && D.d_out(u) < tgt; t++) {
                    int v = rng() % n;
                    if (v == u || D.has_arc(u, v)) continue;
                    if ((mode == 0 || mode == 3) && D.has_arc(v, u)) continue;
                    D.add_arc(u, v);
                }
            }
            if (!D.source_free()) continue;

            auto eval_obj = [&](const Digraph& G) -> pair<int, double> {
                int mx_v = -100, cnt_v = 0;
                for (int v = 0; v < G.n; v++) {
                    if (G.d_out(v) == 0) continue;
                    int m = single_uplus_margin(G, v);
                    if (m > mx_v) { mx_v = m; cnt_v = 1; }
                    else if (m == mx_v) cnt_v++;
                }
                int mx_a = -100, cnt_a = 0;
                for (int u = 0; u < G.n; u++) {
                    for (uint64_t mm = G.out[u]; mm; mm &= mm - 1) {
                        int x = __builtin_ctzll(mm);
                        int m = eval_arc_uplus(G, u, x).margin;
                        if (m > mx_a) { mx_a = m; cnt_a = 1; }
                        else if (m == mx_a) cnt_a++;
                    }
                }
                int comb = max(mx_v, mx_a);
                double sc = comb * 100.0 + (mx_v == comb ? cnt_v : 0) * 0.5 + (mx_a == comb ? cnt_a : 0) * 0.1;
                return {comb, sc};
            };

            auto [cur_c, cur_sc] = eval_obj(D);
            if (cur_c < best_combined) { best_combined = cur_c; best_D = D; }
            for (int step = 0; step < 2500; step++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                bool had = D.has_arc(u, v);
                if (had) {
                    if (D.d_in(v) <= 1) continue;
                    if (mode < 2 && D.d_out(u) <= 1) continue;
                    D.del_arc(u, v);
                } else {
                    if (D.d_out(u) >= 6) continue;
                    if ((mode == 0 || mode == 3) && D.has_arc(v, u)) continue;
                    D.add_arc(u, v);
                }
                auto [nc, nsc] = eval_obj(D);
                if (nc < best_combined) { best_combined = nc; best_D = D; }
                double temp = 1.5 * (1.0 - (double)step / 2500.0) + 0.05;
                if (nsc <= cur_sc || exp((cur_sc - nsc) / temp) > (double)(rng() % 1000000) / 1e6) {
                    cur_c = nc; cur_sc = nsc;
                } else {
                    if (had) D.add_arc(u, v);
                    else D.del_arc(u, v);
                }
            }
        }
        cout << "Mode " << setw(10) << mname << ": min max(single_U+, arc_U+) = " << best_combined
             << " (n=" << best_D.n << ")\n";
    }
    return 0;
}
