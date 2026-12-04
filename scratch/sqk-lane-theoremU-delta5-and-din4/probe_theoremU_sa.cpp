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

struct UInfo {
    uint64_t np, S, T, U;
    int a1, delta, t_sz, uplus_gap, r1_margin;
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
    int r1_margin = __builtin_popcountll(U) - 2 * (s_cnt + a1);
    return {np, S, T, U, a1, delta, t_cnt, uplus_gap, r1_margin};
}

bool verify_qk(const Digraph& D, uint64_t Q) {
    if (__builtin_popcountll(Q) > D.n / 2) return false;
    for (uint64_t m = Q; m; m &= m - 1) {
        int u = __builtin_ctzll(m);
        if (D.out[u] & Q) return false;
    }
    uint64_t dom1 = Q;
    for (uint64_t m = Q; m; m &= m - 1) {
        int u = __builtin_ctzll(m);
        dom1 |= D.out[u];
    }
    uint64_t dom2 = dom1;
    for (uint64_t m = dom1; m; m &= m - 1) {
        int u = __builtin_ctzll(m);
        dom2 |= D.out[u];
    }
    uint64_t all = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1ULL);
    return dom2 == all;
}

bool solve_theorem_uplus(const Digraph& D, uint64_t& Q_out, int& t_nonempty_steps) {
    if (D.n == 0) { Q_out = 0; return true; }
    int best_v = -1;
    UInfo best_info;
    for (int v = 0; v < D.n; v++) {
        if (D.out[v] == 0) continue;
        UInfo inf = eval_v(D, v);
        if (inf.uplus_gap <= 1) {
            if (best_v == -1 || inf.uplus_gap < best_info.uplus_gap) {
                best_v = v;
                best_info = inf;
            }
        }
    }
    if (best_v == -1) return false;
    if (best_info.t_sz > 0) t_nonempty_steps++;

    uint64_t all = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1ULL);
    uint64_t H = all & ~best_info.U;
    uint64_t Q_cur = 0;

    while (true) {
        int src = -1;
        for (uint64_t m = H; m; m &= m - 1) {
            int w = __builtin_ctzll(m);
            if ((D.in[w] & H) == 0) { src = w; break; }
        }
        if (src == -1) break;
        if ((D.out[src] & H) == 0) {
            H &= ~(1ULL << src);
        } else {
            Q_cur |= (1ULL << src);
            H &= ~((1ULL << src) | (D.out[src] & H));
        }
    }

    vector<int> verts;
    for (uint64_t m = H; m; m &= m - 1) verts.push_back(__builtin_ctzll(m));
    Digraph Hstar(verts.size());
    for (int i = 0; i < (int)verts.size(); i++) {
        for (int j = 0; j < (int)verts.size(); j++) {
            if (D.has_arc(verts[i], verts[j])) Hstar.add_arc(i, j);
        }
    }
    uint64_t Qstar_sub = 0;
    if (!solve_theorem_uplus(Hstar, Qstar_sub, t_nonempty_steps)) return false;
    uint64_t Qstar = 0;
    for (int i = 0; i < (int)verts.size(); i++) {
        if ((Qstar_sub >> i) & 1ULL) Qstar |= (1ULL << verts[i]);
    }
    uint64_t Qprime = Q_cur | Qstar;

    bool v_cov = (D.in[best_v] & Qprime) != 0;
    uint64_t Q0 = 0;
    if (best_info.a1 == 0 || v_cov) {
        Q0 = best_info.S;
    } else {
        uint64_t S_dom = 0;
        uint64_t remT = best_info.T;
        while (remT) {
            int t = __builtin_ctzll(remT);
            uint64_t cands = D.in[t] & best_info.S;
            int s = __builtin_ctzll(cands);
            S_dom |= (1ULL << s);
            remT &= ~D.out[s];
        }
        Q0 = (1ULL << best_v) | S_dom;
    }
    Q_out = Q0 | Qprime;
    return true;
}

struct Stats {
    int min_uplus_gap;
    int min_delta;
    int max_r1;
    int best_v_gap;
};

Stats get_stats(const Digraph& D) {
    int min_ug = 1e9, min_d = 1e9, max_r1 = -1e9, bv = -1;
    for (int v = 0; v < D.n; v++) {
        if (D.out[v] == 0) continue;
        UInfo inf = eval_v(D, v);
        if (inf.uplus_gap < min_ug) { min_ug = inf.uplus_gap; bv = v; }
        min_d = min(min_d, inf.delta);
        max_r1 = max(max_r1, inf.r1_margin);
    }
    return {min_ug, min_d, max_r1, bv};
}

Digraph rand_dout_digraph(int n, int Dmax, bool allow_digons, bool allow_sinks, mt19937_64& rng) {
    Digraph D(n);
    vector<int> perm(n);
    iota(perm.begin(), perm.end(), 0);
    shuffle(perm.begin(), perm.end(), rng);
    for (int i = 0; i < n; i++) D.add_arc(perm[i], perm[(i + 1) % n]);
    int extra = uniform_int_distribution<int>(0, n * Dmax)(rng);
    for (int e = 0; e < extra; e++) {
        int u = rng() % n, v = rng() % n;
        if (u == v || D.has_arc(u, v)) continue;
        if (!allow_digons && D.has_arc(v, u)) continue;
        if (D.d_out(u) >= Dmax) continue;
        D.add_arc(u, v);
    }
    if (allow_sinks) {
        int nsinks = rng() % max(1, n / 4);
        for (int s = 0; s < nsinks; s++) {
            int z = rng() % n;
            uint64_t outs = D.out[z];
            bool ok = true;
            for (uint64_t m = outs; m; m &= m - 1) {
                int w = __builtin_ctzll(m);
                if (D.d_in(w) <= 1) { ok = false; break; }
            }
            if (ok) {
                for (uint64_t m = outs; m; m &= m - 1) D.del_arc(z, __builtin_ctzll(m));
            }
        }
    }
    return D;
}

void run_sa_dout(int Dmax, bool allow_digons, bool allow_sinks, int trials, int steps, bool maximize_delta) {
    mt19937_64 rng(42 + Dmax * 100 + allow_digons * 10 + allow_sinks + maximize_delta * 1000);
    int global_best_ug = -1e9;
    int global_best_delta = -1e9;
    int global_best_delta_t1fail = -1e9;
    int t1_fail_cnt = 0;
    Digraph best_D;

    vector<int> sizes = {12, 15, 18, 20, 22, 24, 27, 30, 33, 36};
    for (int tr = 0; tr < trials; tr++) {
        int n = sizes[tr % sizes.size()];
        Digraph D = rand_dout_digraph(n, Dmax, allow_digons, allow_sinks, rng);
        auto score = [&](const Digraph& G) -> double {
            int min_ug = 1e9, min_d = 1e9, cnt_bad_ug = 0, cnt_bad_d = 0;
            int sum_ug = 0, sum_d = 0, wcnt = 0;
            for (int v = 0; v < G.n; v++) {
                if (G.out[v] == 0) continue;
                wcnt++;
                UInfo inf = eval_v(G, v);
                if (inf.uplus_gap < min_ug) { min_ug = inf.uplus_gap; cnt_bad_ug = 1; }
                else if (inf.uplus_gap == min_ug) cnt_bad_ug++;
                if (inf.delta < min_d) { min_d = inf.delta; cnt_bad_d = 1; }
                else if (inf.delta == min_d) cnt_bad_d++;
                sum_ug += min(inf.uplus_gap, 3);
                sum_d += min(inf.delta, 3);
            }
            if (wcnt == 0) return -1e9;
            if (!maximize_delta) {
                return min_ug * 1000.0 - cnt_bad_ug * 5.0 + sum_ug * 0.1;
            } else {
                return min_d * 1000.0 - cnt_bad_d * 5.0 + sum_d * 0.1;
            }
        };
        double cur_sc = score(D);
        for (int st = 0; st < steps; st++) {
            double temp = 15.0 * pow(0.02, (double)st / steps);
            int move = rng() % 3;
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            bool changed = false;
            int op_type = 0;
            if (move == 0 && !D.has_arc(u, v) && D.d_out(u) < Dmax && (allow_digons || !D.has_arc(v, u))) {
                D.add_arc(u, v); changed = true; op_type = 1;
            } else if (move == 1 && D.has_arc(u, v) && D.d_in(v) >= 2 && (allow_sinks || D.d_out(u) >= 2)) {
                D.del_arc(u, v); changed = true; op_type = 2;
            } else if (move == 2 && D.has_arc(u, v) && !D.has_arc(v, u) && D.d_out(v) < Dmax && D.d_in(v) >= 2 && (allow_sinks || D.d_out(u) >= 2)) {
                D.del_arc(u, v); D.add_arc(v, u); changed = true; op_type = 3;
            }
            if (!changed) continue;
            double ns = score(D);
            if (ns >= cur_sc || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((ns - cur_sc) / temp)) {
                cur_sc = ns;
            } else {
                if (op_type == 1) D.del_arc(u, v);
                else if (op_type == 2) D.add_arc(u, v);
                else if (op_type == 3) { D.del_arc(v, u); D.add_arc(u, v); }
            }
        }
        Stats s = get_stats(D);
        if (s.max_r1 < 0) {
            t1_fail_cnt++;
            if (s.min_delta > global_best_delta_t1fail) global_best_delta_t1fail = s.min_delta;
        }
        if (s.min_uplus_gap > global_best_ug) {
            global_best_ug = s.min_uplus_gap;
            best_D = D;
        }
        if (s.min_delta > global_best_delta) {
            global_best_delta = s.min_delta;
        }
    }
    cout << "[Delta^+ <= " << Dmax
         << " | digons=" << allow_digons
         << " | sinks=" << allow_sinks
         << " | obj=" << (maximize_delta ? "Delta*_W" : "U+_gap")
         << "] max(min U+_gap)=" << global_best_ug
         << ", max(Delta*_W)=" << global_best_delta
         << ", max(Delta*_W on t1-fail)=" << global_best_delta_t1fail
         << " (t1-fails=" << t1_fail_cnt << "/" << trials << ")\n";
    if (global_best_ug >= 2) {
        cout << "  !!! FOUND U+ FAILURE WITNESS (n=" << best_D.n << ", max_dout=" << best_D.max_dout() << ", max_din=" << best_D.max_din() << ") !!!\n";
    }
}

void run_sa_din4(bool allow_d1_sinks, int trials, int steps) {
    mt19937_64 rng(777 + allow_d1_sinks * 100);
    int global_best_ug = -1e9, global_best_delta = -1e9, t1_fails = 0;
    Digraph best_D;
    vector<int> sizes = {12, 15, 18, 21, 24, 27, 30};
    for (int tr = 0; tr < trials; tr++) {
        int n = sizes[tr % sizes.size()];
        Digraph D(n);
        for (int i = 0; i < n; i++) D.add_arc(i, (i + 1) % n);
        int extra = rng() % (3 * n);
        for (int e = 0; e < extra; e++) {
            int u = rng() % n, v = rng() % n;
            if (u == v || D.has_arc(u, v) || D.has_arc(v, u) || D.d_in(v) >= 4) continue;
            D.add_arc(u, v);
        }
        auto valid_sink_cond = [&](const Digraph& G, int v) {
            if (G.d_out(v) > 0) return true;
            if (!allow_d1_sinks) return false;
            return G.d_in(v) == 1;
        };
        auto score = [&](const Digraph& G) -> double {
            int min_ug = 1e9, cnt_bad = 0, sum_ug = 0, wcnt = 0;
            for (int v = 0; v < G.n; v++) {
                if (G.out[v] == 0) continue;
                wcnt++;
                UInfo inf = eval_v(G, v);
                if (inf.uplus_gap < min_ug) { min_ug = inf.uplus_gap; cnt_bad = 1; }
                else if (inf.uplus_gap == min_ug) cnt_bad++;
                sum_ug += min(inf.uplus_gap, 3);
            }
            if (wcnt == 0) return -1e9;
            return min_ug * 1000.0 - cnt_bad * 5.0 + sum_ug * 0.1;
        };
        double cur_sc = score(D);
        for (int st = 0; st < steps; st++) {
            double temp = 15.0 * pow(0.02, (double)st / steps);
            int move = rng() % 3;
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            bool changed = false;
            int op_type = 0;
            if (move == 0 && !D.has_arc(u, v) && !D.has_arc(v, u) && D.d_in(v) < 4) {
                if (D.d_out(v) == 0 && allow_d1_sinks) continue;
                D.add_arc(u, v); changed = true; op_type = 1;
            } else if (move == 1 && D.has_arc(u, v) && D.d_in(v) >= 2) {
                D.del_arc(u, v);
                if (valid_sink_cond(D, u)) { changed = true; op_type = 2; }
                else D.add_arc(u, v);
            } else if (move == 2 && D.has_arc(u, v) && !D.has_arc(v, u) && D.d_in(u) < 4 && D.d_in(v) >= 2) {
                if (D.d_out(u) == 0 && allow_d1_sinks) continue;
                D.del_arc(u, v); D.add_arc(v, u);
                if (valid_sink_cond(D, u) && valid_sink_cond(D, v)) { changed = true; op_type = 3; }
                else { D.del_arc(v, u); D.add_arc(u, v); }
            }
            if (!changed) continue;
            double ns = score(D);
            if (ns >= cur_sc || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((ns - cur_sc) / temp)) {
                cur_sc = ns;
            } else {
                if (op_type == 1) D.del_arc(u, v);
                else if (op_type == 2) D.add_arc(u, v);
                else if (op_type == 3) { D.del_arc(v, u); D.add_arc(u, v); }
            }
        }
        Stats s = get_stats(D);
        if (s.max_r1 < 0) t1_fails++;
        if (s.min_uplus_gap > global_best_ug) { global_best_ug = s.min_uplus_gap; best_D = D; }
        if (s.min_delta > global_best_delta) global_best_delta = s.min_delta;
    }
    cout << "[Oriented Delta^- <= 4 | d1_sinks=" << allow_d1_sinks
         << "] max(min U+_gap)=" << global_best_ug
         << ", max(Delta*_W)=" << global_best_delta
         << " (t1-fails=" << t1_fails << "/" << trials << ")\n";
    if (global_best_ug >= 2) {
        cout << "  !!! FOUND Delta^-<=4 U+ FAILURE WITNESS (n=" << best_D.n << ") !!!\n";
    }
}

int main() {
    mt19937_64 rng(12345);
    int tested = 0, solved = 0, verified_ok = 0, stuck = 0, t_nonempty_steps = 0;
    for (int i = 0; i < 5000; i++) {
        int n = 4 + (rng() % 35);
        Digraph D = rand_dout_digraph(n, 5, true, true, rng);
        tested++;
        uint64_t Q = 0;
        if (solve_theorem_uplus(D, Q, t_nonempty_steps)) {
            solved++;
            if (verify_qk(D, Q)) verified_ok++;
            else { cout << "CRITICAL BUG: invalid QK produced!\n"; return 1; }
        } else {
            stuck++;
        }
    }
    cout << "Constructive Theorem U+ on 5000 random Delta^+<=5 (digons & sinks): "
         << "solved=" << solved << "/" << tested
         << ", verified_ok=" << verified_ok
         << ", stuck=" << stuck
         << ", t_nonempty_steps=" << t_nonempty_steps << "\n\n";

    run_sa_dout(5, false, false, 60, 2000, false);
    run_sa_dout(5, true,  false, 60, 2000, false);
    run_sa_dout(5, true,  true,  60, 2000, false);
    run_sa_dout(5, true,  true,  60, 2000, true);

    run_sa_dout(6, false, false, 60, 2000, false);
    run_sa_dout(6, true,  true,  60, 2000, false);

    run_sa_din4(false, 60, 2000);
    run_sa_din4(true,  60, 2000);

    return 0;
}
