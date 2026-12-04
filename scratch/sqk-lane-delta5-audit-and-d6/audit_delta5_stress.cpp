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

struct UInfo {
    uint64_t np, S, T, U;
    int a1, delta, t_sz, uplus_gap;
};

UInfo eval_v(const Digraph& D, int v) {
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
    int t_cnt = __builtin_popcountll(T);
    int delta = s_cnt - d_v;
    int uplus_gap = delta - t_cnt;
    return {np, S, T, U, a1, delta, t_cnt, uplus_gap};
}

// Verify (dagger) and all structural invariants on D
bool audit_dagger_invariants(const Digraph& D) {
    for (int u = 0; u < D.n; u++) {
        if (D.d_out(u) == 0) continue;
        UInfo ui = eval_v(D, u);
        for (uint64_t mx = D.out[u]; mx; mx &= mx - 1) {
            int x = __builtin_ctzll(mx);
            if (D.d_out(x) == 0) continue;
            UInfo xi = eval_v(D, x);
            uint64_t A_x = D.out[x] & ui.S;
            uint64_t B_x = D.out[x] & ~ui.S;
            uint64_t S_A = 0, S_B = 0;
            for (uint64_t mw = xi.S; mw; mw &= mw - 1) {
                int w = __builtin_ctzll(mw);
                if ((D.in[w] & ~A_x) == 0) S_A |= (1ULL << w);
                else S_B |= (1ULL << w);
            }
            // Check S_A \ {u} subseteq T(u)
            uint64_t S_A_no_u = S_A & ~(1ULL << u);
            if ((S_A_no_u & ~ui.T) != 0) return false;
            // Check S_B == union_{y in B_x} (N+(y) & S(x))
            uint64_t union_B = 0;
            int sum_cy = 0;
            for (uint64_t my = B_x; my; my &= my - 1) {
                int y = __builtin_ctzll(my);
                uint64_t Ay = D.out[y] & xi.S;
                union_B |= Ay;
                sum_cy += __builtin_popcountll(Ay);
            }
            if (S_B != union_B) return false;
            int lhs = __builtin_popcountll(xi.S);
            int rhs = ((S_A >> u) & 1ULL) + __builtin_popcountll(S_A_no_u) + sum_cy;
            if (lhs > rhs) return false;
        }
    }
    return true;
}

struct Stats {
    long long calls = 0;
    long long branch1 = 0;
    long long branch2 = 0;
    long long t_nonempty = 0;
    long long csc_iso = 0;
    long long csc_noniso = 0;
};

bool verify_qk(const Digraph& D, uint64_t Q) {
    int qsz = __builtin_popcountll(Q);
    if (2 * qsz > D.n) return false;
    // Independence
    uint64_t nQ = 0;
    for (uint64_t m = Q; m; m &= m - 1) {
        int q = __builtin_ctzll(m);
        if (D.out[q] & Q) return false;
        nQ |= D.out[q];
    }
    // 2-domination
    uint64_t n2Q = 0;
    for (uint64_t m = nQ; m; m &= m - 1) {
        n2Q |= D.out[__builtin_ctzll(m)];
    }
    uint64_t all = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1ULL);
    return ((Q | nQ | n2Q) & all) == all;
}

// Constructive Theorem U+ solver returning Q mask (or ~0ULL on failure)
uint64_t solve_uplus(const Digraph& D, Stats& st) {
    if (D.n == 0) return 0ULL;
    st.calls++;
    if (!D.source_free()) return ~0ULL;
    int best_v = -1, best_gap = 1e9;
    UInfo best_ui{};
    for (int v = 0; v < D.n; v++) {
        if (D.d_out(v) == 0) continue;
        UInfo ui = eval_v(D, v);
        if (ui.uplus_gap < best_gap) {
            best_gap = ui.uplus_gap;
            best_v = v;
            best_ui = ui;
        }
    }
    if (best_v == -1 || best_gap > 1) return ~0ULL;
    if (best_ui.t_sz > 0) st.t_nonempty++;

    uint64_t all = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1ULL);
    uint64_t H_mask = all & ~best_ui.U;

    // Airtight CSC on H_0
    uint64_t Q_cur = 0;
    while (true) {
        int src = -1;
        for (uint64_t m = H_mask; m; m &= m - 1) {
            int w = __builtin_ctzll(m);
            if ((D.in[w] & H_mask) == 0) { src = w; break; }
        }
        if (src == -1) break;
        uint64_t out_H = D.out[src] & H_mask;
        if (out_H == 0) {
            // Rule (i): isolated source in H -> delete without adding to Q_cur
            H_mask &= ~(1ULL << src);
            st.csc_iso++;
        } else {
            // Rule (ii): non-isolated source in H -> add to Q_cur, delete N+_H[src]
            Q_cur |= (1ULL << src);
            H_mask &= ~((1ULL << src) | out_H);
            st.csc_noniso++;
        }
    }

    // Build induced H*
    vector<int> verts;
    for (uint64_t m = H_mask; m; m &= m - 1) verts.push_back(__builtin_ctzll(m));
    Digraph Hstar(verts.size());
    vector<int> idx(D.n, -1);
    for (int i = 0; i < (int)verts.size(); i++) idx[verts[i]] = i;
    for (int i = 0; i < (int)verts.size(); i++) {
        uint64_t om = D.out[verts[i]] & H_mask;
        for (uint64_t m = om; m; m &= m - 1) {
            Hstar.add_arc(i, idx[__builtin_ctzll(m)]);
        }
    }
    uint64_t Qstar_sub = solve_uplus(Hstar, st);
    if (Qstar_sub == ~0ULL) return ~0ULL;
    uint64_t Qstar = 0;
    for (uint64_t m = Qstar_sub; m; m &= m - 1) Qstar |= (1ULL << verts[__builtin_ctzll(m)]);
    uint64_t Qp = Q_cur | Qstar;

    // Lift Q'
    bool v_in_nQp = (D.in[best_v] & Qp) != 0;
    uint64_t Q0 = 0;
    if (best_ui.a1 == 0 || v_in_nQp) {
        Q0 = best_ui.S;
        st.branch1++;
    } else {
        // Minimal S_dom subseteq S(v) dominating T(v)
        uint64_t S_dom = 0;
        uint64_t T_rem = best_ui.T;
        while (T_rem) {
            int t = __builtin_ctzll(T_rem);
            uint64_t cands = D.in[t] & best_ui.S;
            if (!cands) return ~0ULL; // should be impossible
            int s = __builtin_ctzll(cands);
            S_dom |= (1ULL << s);
            T_rem &= ~D.out[s];
        }
        Q0 = (1ULL << best_v) | S_dom;
        st.branch2++;
    }
    uint64_t Q = Q0 | Qp;
    if (!verify_qk(D, Q)) return ~0ULL;
    return Q;
}

Digraph random_delta5(mt19937_64& rng, int n, int mode) {
    // mode 0: oriented, sf
    // mode 1: digons heavy, sf
    // mode 2: digons + sinks
    // mode 3: oriented + sinks
    Digraph D(n);
    int num_sinks = (mode >= 2) ? (int)(rng() % (n / 3 + 1)) : 0;
    int W_sz = max(2, n - num_sinks);
    // First guarantee source-free: give every vertex an in-neighbor from [0..W_sz-1]
    for (int v = 0; v < n; v++) {
        int u = rng() % W_sz;
        if (u == v) u = (u + 1) % W_sz;
        if (D.d_out(u) < 5) D.add_arc(u, v);
        else {
            for (int t = 0; t < W_sz; t++) {
                int cand = (u + t) % W_sz;
                if (cand != v && D.d_out(cand) < 5) { D.add_arc(cand, v); break; }
            }
        }
    }
    // Add random extra arcs up to d+(u) <= 5 for u < W_sz
    for (int u = 0; u < W_sz; u++) {
        int target = 1 + (rng() % 5);
        int tries = 0;
        while (D.d_out(u) < target && tries < 30) {
            tries++;
            int v = rng() % n;
            if (v == u || D.has_arc(u, v)) continue;
            if ((mode == 0 || mode == 3) && D.has_arc(v, u)) continue;
            D.add_arc(u, v);
            if (mode == 1 && (rng() % 3 == 0) && v < W_sz && D.d_out(v) < 5 && !D.has_arc(v, u)) {
                D.add_arc(v, u);
            }
        }
    }
    return D;
}

int min_uplus_gap(const Digraph& D) {
    int best = 1e9;
    for (int v = 0; v < D.n; v++) {
        if (D.d_out(v) == 0) continue;
        best = min(best, eval_v(D, v).uplus_gap);
    }
    return best;
}

int main() {
    mt19937_64 rng(20261204ULL);
    Stats st;
    int total_tested = 0;
    int dagger_fails = 0;
    int solver_fails = 0;
    int max_gap_seen = -100;

    // 60,000 diverse random Delta^+ <= 5 digraphs (n = 2..60, even & odd, all 4 modes)
    for (int it = 0; it < 60000; it++) {
        int n = 2 + (rng() % 55);
        int mode = it % 4;
        Digraph D = random_delta5(rng, n, mode);
        if (!D.source_free() || D.max_dout() > 5) continue;
        total_tested++;
        if (it < 10000) {
            if (!audit_dagger_invariants(D)) dagger_fails++;
        }
        int g = min_uplus_gap(D);
        max_gap_seen = max(max_gap_seen, g);
        uint64_t Q = solve_uplus(D, st);
        if (Q == ~0ULL) solver_fails++;
    }
    cout << "Random Delta^+<=5 audit: tested=" << total_tested
         << " dagger_fails=" << dagger_fails
         << " solver_fails=" << solver_fails
         << " max_min_gap=" << max_gap_seen << "\n";
    cout << "Solver stats: calls=" << st.calls
         << " branch1=" << st.branch1 << " branch2=" << st.branch2
         << " t_nonempty=" << st.t_nonempty
         << " csc_iso=" << st.csc_iso << " csc_noniso=" << st.csc_noniso << "\n";

    // Adversarial SA trying to find ANY Delta^+ <= 5 digraph with min_uplus_gap >= 2
    long long sa_steps = 0;
    int sa_max_gap = -100;
    for (int restart = 0; restart < 200; restart++) {
        int n = 15 + (restart % 35);
        int mode = restart % 4;
        Digraph D = random_delta5(rng, n, mode);
        while (!D.source_free() || D.max_dout() > 5) D = random_delta5(rng, n, mode);
        auto score = [&](const Digraph& G) -> double {
            int mn = 1e9, cnt_min = 0;
            for (int v = 0; v < G.n; v++) {
                if (G.d_out(v) == 0) continue;
                int g = eval_v(G, v).uplus_gap;
                if (g < mn) { mn = g; cnt_min = 1; }
                else if (g == mn) cnt_min++;
            }
            return mn * 100.0 - cnt_min * 0.5;
        };
        double cur_sc = score(D);
        for (int step = 0; step < 5000; step++) {
            sa_steps++;
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            bool had = D.has_arc(u, v);
            if (had) {
                if (D.d_in(v) <= 1) continue;
                D.del_arc(u, v);
            } else {
                if (D.d_out(u) >= 5) continue;
                if ((mode == 0 || mode == 3) && D.has_arc(v, u)) continue;
                D.add_arc(u, v);
            }
            double nsc = score(D);
            int g = (int)floor((nsc + 50.0) / 100.0);
            if (g > sa_max_gap) sa_max_gap = g;
            if (g >= 2) {
                cout << "FOUND VIOLATION AT Delta+<=5! g=" << g << "\n";
                return 1;
            }
            double temp = 2.0 * (1.0 - (double)step / 5000.0) + 0.05;
            if (nsc >= cur_sc || exp((nsc - cur_sc) / temp) > (double)(rng() % 1000000) / 1e6) {
                cur_sc = nsc;
            } else {
                if (had) D.add_arc(u, v);
                else D.del_arc(u, v);
            }
        }
    }
    cout << "Adversarial SA Delta^+<=5: steps=" << sa_steps
         << " max_min_gap=" << sa_max_gap << " (0 violations of <= +1)\n";
    return (dagger_fails == 0 && solver_fails == 0 && sa_max_gap <= 1) ? 0 : 1;
}
