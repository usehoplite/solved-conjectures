#include <bits/stdc++.h>
using namespace std;

using u32 = uint32_t;
using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u32> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_sf() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    bool is_acyclic(u32 mask) const {
        u32 rem = mask;
        while (rem) {
            u32 srcs = 0, m = rem;
            while (m) {
                int v = __builtin_ctz(m); m &= m - 1;
                if ((in[v] & rem) == 0) srcs |= (1u << v);
            }
            if (!srcs) return false;
            rem &= ~srcs;
        }
        return true;
    }
    vector<int> topo_order(u32 mask) const {
        vector<int> ord;
        u32 rem = mask;
        while (rem) {
            u32 srcs = 0, m = rem;
            while (m) {
                int v = __builtin_ctz(m); m &= m - 1;
                if ((in[v] & rem) == 0) srcs |= (1u << v);
            }
            if (!srcs) return {};
            u32 s = srcs;
            while (s) { int v = __builtin_ctz(s); s &= s - 1; ord.push_back(v); }
            rem &= ~srcs;
        }
        return ord;
    }
    u32 dag_kernel(u32 mask) const {
        u32 rem = mask, K = 0;
        while (rem) {
            u32 srcs = 0, m = rem;
            while (m) {
                int v = __builtin_ctz(m); m &= m - 1;
                if ((in[v] & rem) == 0) srcs |= (1u << v);
            }
            K |= srcs;
            u32 cov = srcs, s = srcs;
            while (s) { int v = __builtin_ctz(s); s &= s - 1; cov |= (out[v] & rem); }
            rem &= ~cov;
        }
        return K;
    }
    u32 Nplus_closed(u32 S) const {
        u32 res = S, m = S;
        while (m) { int v = __builtin_ctz(m); m &= m - 1; res |= out[v]; }
        return res;
    }
    u32 Nplus_le2(u32 S) const { return Nplus_closed(Nplus_closed(S)); }
    bool is_indep(u32 S) const {
        u32 m = S;
        while (m) { int v = __builtin_ctz(m); m &= m - 1; if (out[v] & S) return false; }
        return true;
    }
    bool is_qk(u32 S) const {
        u32 all = (1u << n) - 1;
        return is_indep(S) && Nplus_le2(S) == all;
    }
    bool is_strong_p(u32 Q1, u32 Q2) const {
        u32 all = (1u << n) - 1;
        return (Q1 & Q2) == 0 && is_qk(Q1) && is_qk(Q2) &&
               ((Nplus_closed(Q1) | Nplus_closed(Q2)) == all);
    }
    bool is_cross_in_covered(u32 V1, u32 V2) const {
        u32 m = V1;
        while (m) { int v = __builtin_ctz(m); m &= m - 1; if ((in[v] & V2) == 0) return false; }
        return true;
    }
    // mode 1: topo order; mode 4: non-K1 in REVERSE topo order first, then K1 in topo order
    pair<u32, u32> project(u32 V1, u32 V2, int mode = 1) const {
        auto ord = topo_order(V1);
        if (mode == 1) {
            for (int v : ord) {
                if ((in[v] & V2) == 0) { V1 &= ~(1u << v); V2 |= (1u << v); }
            }
            return {V1, V2};
        }
        // mode 4: move non-K1 in reverse topo order first
        u32 K1 = dag_kernel(V1);
        auto rord = ord;
        reverse(rord.begin(), rord.end());
        bool changed = true;
        while (changed) {
            changed = false;
            for (int v : rord) {
                if ((V1 & (1u << v)) && !(K1 & (1u << v)) && (in[v] & V2) == 0) {
                    V1 &= ~(1u << v); V2 |= (1u << v); changed = true;
                }
            }
            if (!changed) {
                for (int v : ord) {
                    if ((V1 & (1u << v)) && (in[v] & V2) == 0) {
                        V1 &= ~(1u << v); V2 |= (1u << v); changed = true; break;
                    }
                }
            }
        }
        return {V1, V2};
    }
    u32 compute_U(u32 V1, u32 V2) const {
        return V2 & ~Nplus_le2(dag_kernel(V1));
    }
    pair<u32, u32> grow(u32 V1, u32 V2) const {
        bool changed = true;
        while (changed) {
            changed = false;
            u32 m = V2;
            while (m) {
                int v = __builtin_ctz(m); m &= m - 1;
                if ((in[v] & (V2 & ~(1u << v))) == 0) continue;
                u32 nV1 = V1 | (1u << v), nV2 = V2 & ~(1u << v);
                if (is_cross_in_covered(nV1, nV2) && is_acyclic(nV1)) {
                    V1 = nV1; V2 = nV2; changed = true; break;
                }
            }
        }
        return {V1, V2};
    }
    pair<u32, u32> block_swap(u32 V1, u32 V2, int s) const {
        u32 S = 0, m = V1;
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            if ((in[v] & V2) == (1u << s)) S |= (1u << v);
        }
        return {(V1 & ~S) | (1u << s), (V2 & ~(1u << s)) | S};
    }
    void print_arcs() const {
        cout << "n=" << n << " arcs=[";
        bool first = true;
        for (int u = 0; u < n; u++)
            for (int v = 0; v < n; v++)
                if (has_arc(u, v)) {
                    if (!first) cout << ",";
                    cout << "(" << u << "," << v << ")";
                    first = false;
                }
        cout << "]\n";
    }
};

Digraph gen_2dicol_sparse(int n, mt19937_64& rng, bool oriented, int max_din = 0) {
    while (true) {
        Digraph D(n);
        int k = 1 + (rng() % (n - 1));
        uniform_real_distribution<double> U(0.0, 1.0);
        double p_intra = (max_din ? 0.25 : (0.15 + 0.45 * U(rng)));
        double p_inter = (max_din ? 0.22 : (0.15 + 0.40 * U(rng)));
        for (int i = 0; i < k; i++)
            for (int j = i + 1; j < k; j++)
                if (U(rng) < p_intra) D.add_arc(i, j);
        for (int i = k; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if (U(rng) < p_intra) D.add_arc(i, j);
        for (int i = 0; i < k; i++)
            for (int j = k; j < n; j++) {
                if (oriented) {
                    double r = U(rng);
                    if (r < p_inter * 0.5) D.add_arc(i, j);
                    else if (r < p_inter) D.add_arc(j, i);
                } else {
                    if (U(rng) < p_inter) D.add_arc(i, j);
                    if (U(rng) < p_inter) D.add_arc(j, i);
                }
            }
        for (int i = 0; i < k; i++) if (D.in[i] == 0) {
            int j = k + (rng() % (n - k));
            if (!oriented || !D.has_arc(i, j)) D.add_arc(j, i);
        }
        for (int j = k; j < n; j++) if (D.in[j] == 0) {
            int i = rng() % k;
            if (!oriented || !D.has_arc(j, i)) D.add_arc(i, j);
        }
        if (D.is_sf()) return D;
    }
}

struct TraceInfo {
    bool hit_U0 = false;
    bool hit_disj_K2_dqk = false;
    bool hit_disj_K2_sp = false;
    bool hit_sideswap_U0 = false;
    bool hit_sym_topo = false;
    bool hit_sym_revnonk = false;
    int cycle_len = 0;
    int steps = 0;
};

TraceInfo run_trace(const Digraph& D, u32 V1, u32 V2, bool do_grow) {
    TraceInfo info;
    auto p = D.project(V1, V2, 1);
    V1 = p.first; V2 = p.second;
    if (do_grow) { auto g = D.grow(V1, V2); V1 = g.first; V2 = g.second; }
    unordered_map<u32, int> seen;
    for (int step = 0; step < 120; step++) {
        info.steps = step;
        u32 U = D.compute_U(V1, V2);
        if (U == 0) { info.hit_U0 = true; return info; }
        u32 K2 = D.dag_kernel(V2);
        auto sp1 = D.project(V2, V1, 1);
        if (D.compute_U(sp1.first, sp1.second) == 0) info.hit_sideswap_U0 = true;
        if ((K2 & D.dag_kernel(sp1.second)) == 0) info.hit_sym_topo = true;
        auto sp4 = D.project(V2, V1, 4);
        if ((K2 & D.dag_kernel(sp4.second)) == 0) info.hit_sym_revnonk = true;

        if (seen.count(V1)) {
            info.cycle_len = step - seen[V1];
            return info;
        }
        seen[V1] = step;

        int chosen_s = __builtin_ctz(U);
        u32 m = U;
        while (m) {
            int s = __builtin_ctz(m); m &= m - 1;
            auto bs = D.block_swap(V1, V2, s);
            u32 K2p = D.dag_kernel(bs.second);
            if ((K2 & K2p) == 0) {
                info.hit_disj_K2_dqk = true;
                if (D.is_strong_p(K2, K2p)) info.hit_disj_K2_sp = true;
            }
        }
        auto bs = D.block_swap(V1, V2, chosen_s);
        V1 = bs.first; V2 = bs.second;
        if (do_grow) { auto g = D.grow(V1, V2); V1 = g.first; V2 = g.second; }
    }
    return info;
}

int main() {
    mt19937_64 rng(998244353);

    // Part 1: Compare SymProj mode 1 (topo) vs mode 4 (non-K2 reverse topo)
    int n_test = 0, fail_m1 = 0, fail_m4 = 0, m4_saves_m1 = 0, m1_saves_m4 = 0;
    int bs_cycles_grow = 0, fail_2A_dqk = 0, fail_2A_sp = 0, fail_2A_sym = 0;
    Digraph best_cycle_D;
    u32 best_cycle_V1 = 0;
    int best_cycle_n = 999;

    Digraph wit_2A_sp;
    u32 wit_2A_sp_V1 = 0;
    Digraph wit_2A_dqk;
    u32 wit_2A_dqk_V1 = 0;

    for (int n = 6; n <= 16; n++) {
        int trials = (n <= 12) ? 4000 : 2000;
        u32 all = (1u << n) - 1;
        for (int t = 0; t < trials; t++) {
            Digraph D = gen_2dicol_sparse(n, rng, (t % 3 != 0), (t % 5 == 0));
            n_test++;
            u32 V1 = 0, V2 = 0;
            for (int k = 1; k < n; k++) {
                u32 m1 = (1u << k) - 1;
                if (D.is_acyclic(m1) && D.is_acyclic(all ^ m1)) { V1 = m1; V2 = all ^ m1; break; }
            }
            auto pr = D.project(V1, V2, 1);
            V1 = pr.first; V2 = pr.second;
            u32 K2 = D.dag_kernel(V2);
            bool ok1 = ((K2 & D.dag_kernel(D.project(V2, V1, 1).second)) == 0);
            bool ok4 = ((K2 & D.dag_kernel(D.project(V2, V1, 4).second)) == 0);
            if (!ok1) fail_m1++;
            if (!ok4) fail_m4++;
            if (!ok1 && ok4) m4_saves_m1++;
            if (ok1 && !ok4) m1_saves_m4++;

            auto tr = run_trace(D, V1, V2, true);
            if (!tr.hit_U0) {
                bs_cycles_grow++;
                if (n < best_cycle_n) {
                    best_cycle_n = n;
                    best_cycle_D = D;
                    best_cycle_V1 = V1;
                }
                if (!tr.hit_disj_K2_sp && !tr.hit_sideswap_U0) {
                    fail_2A_sp++;
                    if (wit_2A_sp.n == 0 || n < wit_2A_sp.n) { wit_2A_sp = D; wit_2A_sp_V1 = V1; }
                }
                if (!tr.hit_disj_K2_dqk && !tr.hit_sideswap_U0) {
                    fail_2A_dqk++;
                    if (wit_2A_dqk.n == 0 || n < wit_2A_dqk.n) { wit_2A_dqk = D; wit_2A_dqk_V1 = V1; }
                }
                if (!tr.hit_disj_K2_dqk && !tr.hit_sideswap_U0 && !tr.hit_sym_topo && !tr.hit_sym_revnonk) {
                    fail_2A_sym++;
                }
            }
        }
    }
    cout << "=== Part 1: Random 2-dicolorable SF (n=6..16, total=" << n_test << ") ===\n";
    cout << "SymProj single-shot fails: topo=" << fail_m1 << " revNonK2=" << fail_m4
         << " (revNonK2 saves topo=" << m4_saves_m1 << ", topo saves revNonK2=" << m1_saves_m4 << ")\n";
    cout << "Grow+BS cycles (no U=0): " << bs_cycles_grow << " (min n=" << best_cycle_n << ")\n";
    cout << "fail_2A_dqk=" << fail_2A_dqk << " fail_2A_sp=" << fail_2A_sp << " fail_2A_sym=" << fail_2A_sym << "\n";
    if (best_cycle_D.n > 0) {
        cout << "Smallest Grow+BS cycle found: ";
        best_cycle_D.print_arcs();
        cout << "  start V1=" << best_cycle_V1 << "\n";
    }
    if (wit_2A_sp.n > 0) {
        cout << "Witness failing Grow+BS+DisjK2(SP)+SideSwap: ";
        wit_2A_sp.print_arcs();
        cout << "  start V1=" << wit_2A_sp_V1 << "\n";
    }
    if (wit_2A_dqk.n > 0) {
        cout << "Witness failing Grow+BS+DisjK2(DQK)+SideSwap: ";
        wit_2A_dqk.print_arcs();
        cout << "  start V1=" << wit_2A_dqk_V1 << "\n";
    }

    // Part 2: Adversarial SA specifically hunting Grow+BS cycles & Q2A failures on n=8..14
    cout << "\n=== Part 2: Adversarial SA for Grow+BS cycles & Q2A failures (n=8..14) ===\n";
    int sa_cycles = 0, sa_fail_2A_dqk = 0, sa_fail_2A_sp = 0, sa_fail_2A_sym = 0;
    int sa_min_cycle_n = 999;
    Digraph sa_min_D; u32 sa_min_V1 = 0;
    for (int n = 8; n <= 14; n++) {
        u32 all = (1u << n) - 1;
        for (int restart = 0; restart < 120; restart++) {
            int k = n / 2;
            Digraph D = gen_2dicol_sparse(n, rng, true, 0);
            u32 V1_0 = (1u << k) - 1;
            // Actually keep planted split fixed at k = n/2 so mutations preserve 2-dicolorability!
            Digraph cur(n);
            uniform_real_distribution<double> U(0.0, 1.0);
            for (int i = 0; i < k; i++)
                for (int j = i + 1; j < k; j++)
                    if (U(rng) < 0.35) cur.add_arc(i, j);
            for (int i = k; i < n; i++)
                for (int j = i + 1; j < n; j++)
                    if (U(rng) < 0.35) cur.add_arc(i, j);
            for (int i = 0; i < k; i++)
                for (int j = k; j < n; j++) {
                    double r = U(rng);
                    if (r < 0.15) cur.add_arc(i, j);
                    else if (r < 0.30) cur.add_arc(j, i);
                }
            for (int i = 0; i < k; i++) if (cur.in[i] == 0) cur.add_arc(k + (rng() % (n - k)), i);
            for (int j = k; j < n; j++) if (cur.in[j] == 0) cur.add_arc(rng() % k, j);

            auto score_fn = [&](const Digraph& G) -> int {
                auto tr = run_trace(G, V1_0, all ^ V1_0, true);
                int sc = tr.steps * 10;
                if (!tr.hit_U0) sc += 1000 + tr.cycle_len * 20;
                if (!tr.hit_U0 && !tr.hit_sideswap_U0) sc += 500;
                if (!tr.hit_U0 && !tr.hit_disj_K2_sp) sc += 500;
                if (!tr.hit_U0 && !tr.hit_disj_K2_dqk) sc += 500;
                if (!tr.hit_U0 && !tr.hit_sym_topo) sc += 500;
                return sc;
            };
            int cur_sc = score_fn(cur);
            for (int iter = 0; iter < 150; iter++) {
                Digraph nxt = cur;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                // preserve DAG within V1_0 and within V2_0
                if ((u < k && v < k && u > v) || (u >= k && v >= k && u > v)) swap(u, v);
                if (nxt.has_arc(u, v)) nxt.del_arc(u, v);
                else nxt.add_arc(u, v);
                if (!nxt.is_sf()) continue;
                int nxt_sc = score_fn(nxt);
                if (nxt_sc >= cur_sc || (rng() % 20 == 0)) {
                    cur = nxt; cur_sc = nxt_sc;
                }
                if (cur_sc >= 1000) {
                    auto tr = run_trace(cur, V1_0, all ^ V1_0, true);
                    if (!tr.hit_U0) {
                        sa_cycles++;
                        if (n < sa_min_cycle_n) { sa_min_cycle_n = n; sa_min_D = cur; sa_min_V1 = V1_0; }
                        if (!tr.hit_disj_K2_dqk && !tr.hit_sideswap_U0) sa_fail_2A_dqk++;
                        if (!tr.hit_disj_K2_sp && !tr.hit_sideswap_U0) sa_fail_2A_sp++;
                        if (!tr.hit_disj_K2_dqk && !tr.hit_sideswap_U0 && !tr.hit_sym_topo && !tr.hit_sym_revnonk) {
                            sa_fail_2A_sym++;
                            cout << "SA HIT FULL 2A+SYM FAIL at n=" << n << ": ";
                            cur.print_arcs();
                            cout << "  V1_0=" << V1_0 << "\n";
                        }
                        if (!tr.hit_disj_K2_dqk && !tr.hit_sideswap_U0 && wit_2A_dqk.n == 0) {
                            wit_2A_dqk = cur; wit_2A_dqk_V1 = V1_0;
                            cout << "SA HIT 2A_DQK FAIL at n=" << n << " (sym_topo=" << tr.hit_sym_topo
                                 << " sym_revnonk=" << tr.hit_sym_revnonk << "): ";
                            cur.print_arcs();
                            cout << "  V1_0=" << V1_0 << "\n";
                        }
                        if (!tr.hit_disj_K2_sp && !tr.hit_sideswap_U0 && wit_2A_sp.n == 0) {
                            wit_2A_sp = cur; wit_2A_sp_V1 = V1_0;
                            cout << "SA HIT 2A_SP FAIL at n=" << n << " (sym_topo=" << tr.hit_sym_topo << "): ";
                            cur.print_arcs();
                            cout << "  V1_0=" << V1_0 << "\n";
                        }
                        break;
                    }
                }
            }
        }
    }
    cout << "SA summary: cycles=" << sa_cycles << " (min n=" << sa_min_cycle_n << ")"
         << " fail_2A_dqk=" << sa_fail_2A_dqk
         << " fail_2A_sp=" << sa_fail_2A_sp
         << " fail_2A_sym=" << sa_fail_2A_sym << "\n";
    if (sa_min_D.n > 0) {
        cout << "SA smallest Grow+BS cycle (n=" << sa_min_cycle_n << "): ";
        sa_min_D.print_arcs();
        cout << "  V1_0=" << sa_min_V1 << "\n";
    }

    // Part 3: Check existence of K2 <= N^+(V1) and K2 = src(D[V2]) across all CIC 2-dicols on n=6..9
    cout << "\n=== Part 3: Existence of K2 <= N^+(V1) & K2 = src(D[V2]) across all CIC 2-dicols (n=6..9) ===\n";
    int p3_tot = 0, no_K2_in_NplusV1 = 0, no_K2_eq_srcV2 = 0, no_sym_topo = 0;
    Digraph wit_no_K2_NplusV1;
    for (int n = 6; n <= 9; n++) {
        u32 all = (1u << n) - 1;
        int trials = (n <= 8) ? 300 : 150;
        for (int t = 0; t < trials; t++) {
            Digraph D = gen_2dicol_sparse(n, rng, (t % 2 == 0), 0);
            p3_tot++;
            bool has_K2_NplusV1 = false, has_K2_src = false, has_sym = false;
            for (u32 V1 = 0; V1 < all; V1++) {
                u32 V2 = all ^ V1;
                if (!D.is_acyclic(V1) || !D.is_acyclic(V2) || !D.is_cross_in_covered(V1, V2)) continue;
                u32 K2 = D.dag_kernel(V2);
                u32 srcs2 = 0, m = V2;
                while (m) { int v = __builtin_ctz(m); m &= m - 1; if ((D.in[v] & V2) == 0) srcs2 |= (1u << v); }
                if (K2 == srcs2) has_K2_src = true;
                bool k2_cov = true;
                u32 mk = K2;
                while (mk) { int v = __builtin_ctz(mk); mk &= mk - 1; if ((D.in[v] & V1) == 0) { k2_cov = false; break; } }
                if (k2_cov) has_K2_NplusV1 = true;
                if ((K2 & D.dag_kernel(D.project(V2, V1, 1).second)) == 0) has_sym = true;
            }
            if (!has_K2_src) no_K2_eq_srcV2++;
            if (!has_K2_NplusV1) { no_K2_in_NplusV1++; if (wit_no_K2_NplusV1.n == 0) wit_no_K2_NplusV1 = D; }
            if (!has_sym) no_sym_topo++;
        }
    }
    cout << "p3_tot=" << p3_tot << " no_K2_eq_srcV2=" << no_K2_eq_srcV2
         << " no_K2_in_NplusV1=" << no_K2_in_NplusV1 << " no_sym_topo=" << no_sym_topo << "\n";
    return 0;
}
