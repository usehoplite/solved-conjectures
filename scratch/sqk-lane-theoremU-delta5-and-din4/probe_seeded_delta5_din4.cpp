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
    int max_dout() const { int m = 0; for (int i = 0; i < n; i++) m = max(m, d_out(i)); return m; }
    int max_din() const { int m = 0; for (int i = 0; i < n; i++) m = max(m, d_in(i)); return m; }
    bool source_free() const { for (int i = 0; i < n; i++) if (!in[i]) return false; return true; }
    bool sink_free() const { for (int i = 0; i < n; i++) if (!out[i]) return false; return true; }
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

// Build SL-C_k[I_r] + q-partners + s-sinks
Digraph build_sl_ck(int k, int r, int q, int s_sinks) {
    int hubs = k * r;
    int parts = hubs * q;
    int sinks = hubs * s_sinks;
    int n = hubs + parts + sinks;
    Digraph D(n);
    auto hub = [&](int layer, int idx) { return layer * r + idx; };
    auto part = [&](int h, int j) { return hubs + h * q + j; };
    auto snk = [&](int h, int j) { return hubs + parts + h * s_sinks + j; };
    for (int c = 0; c < k; c++) {
        int nc = (c + 1) % k;
        for (int i = 0; i < r; i++) {
            int u = hub(c, i);
            for (int j = 0; j < r; j++) D.add_arc(u, hub(nc, j));
            for (int p = 0; p < q; p++) {
                int pv = part(u, p);
                D.add_arc(u, pv);
                for (int i2 = 0; i2 < r; i2++) if (i2 != i) D.add_arc(pv, hub(c, i2));
            }
            for (int s = 0; s < s_sinks; s++) D.add_arc(u, snk(u, s));
        }
    }
    return D;
}

void report_graph(const string& name, const Digraph& D) {
    int min_ug = 1e9, min_d = 1e9, max_r1 = -1e9;
    for (int v = 0; v < D.n; v++) {
        if (D.out[v] == 0) continue;
        UInfo inf = eval_v(D, v);
        min_ug = min(min_ug, inf.uplus_gap);
        min_d = min(min_d, inf.delta);
        max_r1 = max(max_r1, inf.r1_margin);
    }
    cout << name << ": n=" << D.n
         << ", Delta+=" << D.max_dout()
         << ", Delta-=" << D.max_din()
         << ", sf=" << D.source_free()
         << ", snkf=" << D.sink_free()
         << ", min_U+_gap=" << min_ug
         << ", Delta*_W=" << min_d
         << ", max_R1=" << max_r1 << "\n";
}

// Aggressive SA seeded from blowups + random graphs with Delta^+ <= 5
void run_seeded_sa_d5(bool allow_digons, bool allow_sinks, int trials, int steps) {
    mt19937_64 rng(2026 + allow_digons * 17 + allow_sinks * 31);
    vector<Digraph> seeds;
    seeds.push_back(build_sl_ck(3, 3, 2, 0)); // n=27, Delta+=5, U+_gap=1
    seeds.push_back(build_sl_ck(3, 2, 3, 0)); // n=24, Delta+=5, U+_gap=1
    seeds.push_back(build_sl_ck(4, 3, 2, 0)); // n=36, Delta+=5, U+_gap=1
    seeds.push_back(build_sl_ck(4, 2, 3, 0)); // n=32, Delta+=5, U+_gap=1
    if (allow_sinks) {
        seeds.push_back(build_sl_ck(3, 3, 0, 2)); // n=27, sinks
        seeds.push_back(build_sl_ck(3, 2, 0, 3)); // n=24, sinks
        seeds.push_back(build_sl_ck(3, 3, 1, 1)); // n=27, mixed
    }

    int best_ug = -1e9, best_delta = -1e9;
    int best_ug_n = 0;
    int hit_ge1 = 0, hit_ge2 = 0;

    for (int tr = 0; tr < trials; tr++) {
        Digraph D;
        if (tr % 2 == 0) {
            D = seeds[(tr / 2) % seeds.size()];
            // Perturb slightly
            int pert = 1 + (rng() % 12);
            for (int k = 0; k < pert; k++) {
                int u = rng() % D.n, v = rng() % D.n;
                if (u == v) continue;
                if (rng() % 2 == 0) {
                    if (!D.has_arc(u, v) && D.d_out(u) < 5 && (allow_digons || !D.has_arc(v, u))) D.add_arc(u, v);
                } else {
                    if (D.has_arc(u, v) && D.d_in(v) >= 2 && (allow_sinks || D.d_out(u) >= 2)) D.del_arc(u, v);
                }
            }
        } else {
            // Random d_out-heavy graph (size 14..36)
            int n = 14 + (rng() % 23);
            D = Digraph(n);
            for (int i = 0; i < n; i++) D.add_arc(i, (i + 1) % n);
            // Give random hubs high out-degree, others low
            for (int u = 0; u < n; u++) {
                int target = (rng() % 3 == 0) ? 5 : (allow_sinks ? (rng() % 3) : (1 + rng() % 3));
                for (int tries = 0; tries < 20 && D.d_out(u) < target; tries++) {
                    int v = rng() % n;
                    if (u != v && !D.has_arc(u, v) && (allow_digons || !D.has_arc(v, u))) D.add_arc(u, v);
                }
            }
        }
        int n = D.n;
        auto score = [&](const Digraph& G) -> double {
            int min_ug = 1e9, cnt_min = 0, sum_ug = 0, wcnt = 0;
            for (int v = 0; v < G.n; v++) {
                if (G.out[v] == 0) continue;
                wcnt++;
                UInfo inf = eval_v(G, v);
                if (inf.uplus_gap < min_ug) { min_ug = inf.uplus_gap; cnt_min = 1; }
                else if (inf.uplus_gap == min_ug) cnt_min++;
                sum_ug += min(inf.uplus_gap, 4);
            }
            if (wcnt == 0) return -1e9;
            return min_ug * 1000.0 - cnt_min * 4.0 + sum_ug * 0.2;
        };
        double cur_sc = score(D);
        for (int st = 0; st < steps; st++) {
            double temp = 12.0 * pow(0.01, (double)st / steps);
            int move = rng() % 4;
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            bool changed = false;
            int op_type = 0;
            int w = rng() % n;
            if (move == 0 && !D.has_arc(u, v) && D.d_out(u) < 5 && (allow_digons || !D.has_arc(v, u))) {
                D.add_arc(u, v); changed = true; op_type = 1;
            } else if (move == 1 && D.has_arc(u, v) && D.d_in(v) >= 2 && (allow_sinks || D.d_out(u) >= 2)) {
                D.del_arc(u, v); changed = true; op_type = 2;
            } else if (move == 2 && D.has_arc(u, v) && !D.has_arc(v, u) && D.d_out(v) < 5 && D.d_in(v) >= 2 && (allow_sinks || D.d_out(u) >= 2)) {
                D.del_arc(u, v); D.add_arc(v, u); changed = true; op_type = 3;
            } else if (move == 3 && w != u && w != v && D.has_arc(u, v) && !D.has_arc(u, w) && D.d_in(v) >= 2 && (allow_digons || !D.has_arc(w, u))) {
                // Rewire u->v to u->w
                D.del_arc(u, v); D.add_arc(u, w); changed = true; op_type = 4;
            }
            if (!changed) continue;
            double ns = score(D);
            if (ns >= cur_sc || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((ns - cur_sc) / temp)) {
                cur_sc = ns;
            } else {
                if (op_type == 1) D.del_arc(u, v);
                else if (op_type == 2) D.add_arc(u, v);
                else if (op_type == 3) { D.del_arc(v, u); D.add_arc(u, v); }
                else if (op_type == 4) { D.del_arc(u, w); D.add_arc(u, v); }
            }
            // Track best anytime during SA
            int cur_min_ug = (int)floor((cur_sc + 500.0) / 1000.0);
            if (cur_min_ug >= 2) {
                int exact_ug = 1e9;
                for (int x = 0; x < D.n; x++) if (D.out[x]) exact_ug = min(exact_ug, eval_v(D, x).uplus_gap);
                if (exact_ug >= 2) {
                    hit_ge2++;
                    cout << "!!! FOUND Delta^+<=5 U+_gap >= 2 (exact=" << exact_ug << ", n=" << D.n << ") !!!\n";
                    return;
                }
            }
        }
        int min_ug = 1e9, min_d = 1e9;
        for (int x = 0; x < D.n; x++) if (D.out[x]) {
            UInfo inf = eval_v(D, x);
            min_ug = min(min_ug, inf.uplus_gap);
            min_d = min(min_d, inf.delta);
        }
        if (min_ug >= 1) hit_ge1++;
        if (min_ug > best_ug) { best_ug = min_ug; best_ug_n = D.n; }
        if (min_d > best_delta) best_delta = min_d;
    }
    cout << "[Seeded SA Delta^+<=5 | digons=" << allow_digons << " | sinks=" << allow_sinks
         << "] max(min U+_gap)=" << best_ug << " (n=" << best_ug_n
         << "), max(Delta*_W)=" << best_delta
         << ", hit(>=1)=" << hit_ge1 << "/" << trials
         << ", hit(>=2)=" << hit_ge2 << "\n";
}

int main() {
    cout << "=== Structured Blowups ===\n";
    report_graph("SL-C3[I3]+2p (Delta+=5)", build_sl_ck(3, 3, 2, 0));
    report_graph("SL-C3[I2]+3p (Delta+=5)", build_sl_ck(3, 2, 3, 0));
    report_graph("C3[I3]+2sinks (Delta+=5)", build_sl_ck(3, 3, 0, 2));
    report_graph("SL-C3[I3]+3p (Delta+=6)", build_sl_ck(3, 3, 3, 0));
    report_graph("C3[I3]+3sinks (Delta+=6)", build_sl_ck(3, 3, 0, 3));
    report_graph("SL-C3[I2]+4p (Delta+=6)", build_sl_ck(3, 2, 4, 0));
    report_graph("C3[I2]+2p+1sink (Delta-=4)", build_sl_ck(3, 2, 2, 1));
    report_graph("C3[I2]+2p+2sinks (Delta-=4)", build_sl_ck(3, 2, 2, 2));
    cout << "\n=== Aggressive Seeded SA on Delta^+<=5 ===\n";
    run_seeded_sa_d5(false, false, 120, 3000);
    run_seeded_sa_d5(true,  false, 120, 3000);
    run_seeded_sa_d5(true,  true,  120, 3000);
    return 0;
}
