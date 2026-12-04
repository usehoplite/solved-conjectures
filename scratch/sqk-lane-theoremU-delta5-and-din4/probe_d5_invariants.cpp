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
    return {np, S, T, U, a1, s_cnt - d_v, t_cnt, (s_cnt - d_v) - t_cnt};
}

// Build SL-C_k[I_r] + q-partners
Digraph build_sl_ck(int k, int r, int q) {
    int hubs = k * r;
    int n = hubs * (1 + q);
    Digraph D(n);
    auto hub = [&](int layer, int idx) { return layer * r + idx; };
    auto part = [&](int h, int j) { return hubs + h * q + j; };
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
        }
    }
    return D;
}

// Test back-arc / digon variants of C_k[I_r]+qp at Delta^+ <= 5
void test_a1_zero_constructions() {
    cout << "=== Testing a1=0 / digon variants at Delta^+ <= 5 ===\n";
    // Variant 1: C_3[I_2]+3p with partners sending arcs to previous layer + same layer
    for (int k : {2, 3, 4}) {
        for (auto [r, q] : vector<pair<int,int>>{{3,2}, {2,3}}) {
            Digraph D = build_sl_ck(k, r, q);
            int hubs = k * r;
            // Add back-arcs from each partner of x in V_{c+1} to hubs in V_c (up to d_out <= 5)
            for (int c = 0; c < k; c++) {
                int pc = (c + k - 1) % k;
                for (int i = 0; i < r; i++) {
                    int x = c * r + i;
                    for (int p = 0; p < q; p++) {
                        int pv = hubs + x * q + p;
                        for (int j = 0; j < r; j++) {
                            if (D.d_out(pv) < 5) D.add_arc(pv, pc * r + j);
                        }
                    }
                }
            }
            int min_ug = 1e9, min_d = 1e9, a1_zero_cnt = 0, wcnt = 0;
            for (int v = 0; v < D.n; v++) {
                if (!D.out[v]) continue;
                wcnt++;
                UInfo inf = eval_v(D, v);
                min_ug = min(min_ug, inf.uplus_gap);
                min_d = min(min_d, inf.delta);
                if (inf.a1 == 0) a1_zero_cnt++;
            }
            cout << "BackArc C_" << k << "[I_" << r << "]+" << q << "p: n=" << D.n
                 << ", min_U+_gap=" << min_ug << ", Delta*_W=" << min_d
                 << ", a1==0: " << a1_zero_cnt << "/" << wcnt << "\n";
        }
    }
}

// Intensive SA specifically rewarding uplus_gap AND a1==0 on Delta^+ <= 5 (digons & sinks)
void sa_attack_d5_a1zero(int trials, int steps) {
    mt19937_64 rng(999111);
    int best_ug = -1e9, best_ug_a1zero_all = -1e9;
    int hit_ge2 = 0, hit_ge1 = 0;
    vector<int> sizes = {8, 10, 12, 14, 16, 18, 20, 24, 27, 30};
    for (int tr = 0; tr < trials; tr++) {
        Digraph D;
        if (tr % 3 == 0) {
            D = build_sl_ck(3, 2, 3);
        } else if (tr % 3 == 1) {
            D = build_sl_ck(3, 3, 2);
        } else {
            int n = sizes[tr % sizes.size()];
            D = Digraph(n);
            for (int i = 0; i < n; i++) D.add_arc(i, (i + 1) % n);
            for (int u = 0; u < n; u++) {
                int tgt = 1 + (rng() % 5);
                for (int t = 0; t < 15 && D.d_out(u) < tgt; t++) {
                    int v = rng() % n;
                    if (u != v && !D.has_arc(u, v)) D.add_arc(u, v);
                }
            }
        }
        int n = D.n;
        auto score = [&](const Digraph& G) -> double {
            int min_ug = 1e9, cnt_min = 0, sum_ug = 0, a1_0 = 0, wcnt = 0;
            for (int v = 0; v < G.n; v++) {
                if (!G.out[v]) continue;
                wcnt++;
                UInfo inf = eval_v(G, v);
                if (inf.uplus_gap < min_ug) { min_ug = inf.uplus_gap; cnt_min = 1; }
                else if (inf.uplus_gap == min_ug) cnt_min++;
                sum_ug += min(inf.uplus_gap, 4);
                if (inf.a1 == 0) a1_0++;
            }
            if (!wcnt) return -1e9;
            return min_ug * 1000.0 - cnt_min * 4.0 + sum_ug * 0.2 + a1_0 * 0.5;
        };
        double cur = score(D);
        for (int st = 0; st < steps; st++) {
            double temp = 12.0 * pow(0.01, (double)st / steps);
            int mv = rng() % 4;
            int u = rng() % n, v = rng() % n, w = rng() % n;
            if (u == v) continue;
            int op = 0;
            if (mv == 0 && !D.has_arc(u, v) && D.d_out(u) < 5) { D.add_arc(u, v); op = 1; }
            else if (mv == 1 && D.has_arc(u, v) && D.d_in(v) >= 2) { D.del_arc(u, v); op = 2; }
            else if (mv == 2 && D.has_arc(u, v) && !D.has_arc(v, u) && D.d_out(v) < 5 && D.d_in(v) >= 2) { D.del_arc(u, v); D.add_arc(v, u); op = 3; }
            else if (mv == 3 && w != u && w != v && D.has_arc(u, v) && !D.has_arc(u, w) && D.d_in(v) >= 2) { D.del_arc(u, v); D.add_arc(u, w); op = 4; }
            if (!op) continue;
            double ns = score(D);
            if (ns >= cur || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((ns - cur) / temp)) {
                cur = ns;
            } else {
                if (op == 1) D.del_arc(u, v);
                else if (op == 2) D.add_arc(u, v);
                else if (op == 3) { D.del_arc(v, u); D.add_arc(u, v); }
                else if (op == 4) { D.del_arc(u, w); D.add_arc(u, v); }
            }
            if (cur >= 1500.0) {
                int exact_ug = 1e9;
                for (int x = 0; x < n; x++) if (D.out[x]) exact_ug = min(exact_ug, eval_v(D, x).uplus_gap);
                if (exact_ug >= 2) {
                    hit_ge2++;
                    cout << "!!! FOUND Delta^+<=5 U+_gap >= 2 (exact=" << exact_ug << ", n=" << n << ") !!!\n";
                    return;
                }
            }
        }
        int min_ug = 1e9;
        bool all_a1_zero = true;
        for (int x = 0; x < n; x++) if (D.out[x]) {
            UInfo inf = eval_v(D, x);
            min_ug = min(min_ug, inf.uplus_gap);
            if (inf.a1 != 0) all_a1_zero = false;
        }
        if (min_ug >= 1) hit_ge1++;
        best_ug = max(best_ug, min_ug);
        if (all_a1_zero) best_ug_a1zero_all = max(best_ug_a1zero_all, min_ug);
    }
    cout << "[a1=0-biased SA Delta^+<=5 digons+sinks] max(min_U+_gap)=" << best_ug
         << ", max(all a1=0 min_U+_gap)=" << best_ug_a1zero_all
         << ", hit(>=1)=" << hit_ge1 << "/" << trials
         << ", hit(>=2)=" << hit_ge2 << "\n";
}

// Intensive seeded SA on oriented sink-free Delta^- <= 4 trying to beat Delta*_W = 0
void sa_attack_din4_sf(int trials, int steps) {
    mt19937_64 rng(555333);
    int best_ug = -1e9, best_delta = -1e9, hit_delta_ge1 = 0, hit_ug_ge1 = 0;
    Digraph seed18 = build_sl_ck(3, 2, 2); // n=18, ori sf, Delta-=4, Delta*=0
    Digraph seed24 = build_sl_ck(4, 2, 2); // n=24, ori sf, Delta-=4, Delta*=0
    for (int tr = 0; tr < trials; tr++) {
        Digraph D = (tr % 3 == 0) ? seed18 : ((tr % 3 == 1) ? seed24 : Digraph(12 + (tr % 15)));
        if (tr % 3 == 2) {
            for (int i = 0; i < D.n; i++) D.add_arc(i, (i + 1) % D.n);
            for (int e = 0; e < 2 * D.n; e++) {
                int u = rng() % D.n, v = rng() % D.n;
                if (u != v && !D.has_arc(u, v) && !D.has_arc(v, u) && D.d_in(v) < 4) D.add_arc(u, v);
            }
        }
        int n = D.n;
        auto score = [&](const Digraph& G) -> double {
            int min_d = 1e9, cnt_min = 0, sum_d = 0;
            for (int v = 0; v < G.n; v++) {
                UInfo inf = eval_v(G, v);
                if (inf.delta < min_d) { min_d = inf.delta; cnt_min = 1; }
                else if (inf.delta == min_d) cnt_min++;
                sum_d += min(inf.delta, 3);
            }
            return min_d * 1000.0 - cnt_min * 5.0 + sum_d * 0.2;
        };
        double cur = score(D);
        for (int st = 0; st < steps; st++) {
            double temp = 12.0 * pow(0.01, (double)st / steps);
            int mv = rng() % 4;
            int u = rng() % n, v = rng() % n, w = rng() % n;
            if (u == v) continue;
            int op = 0;
            if (mv == 0 && !D.has_arc(u, v) && !D.has_arc(v, u) && D.d_in(v) < 4) { D.add_arc(u, v); op = 1; }
            else if (mv == 1 && D.has_arc(u, v) && D.d_in(v) >= 2 && D.d_out(u) >= 2) { D.del_arc(u, v); op = 2; }
            else if (mv == 2 && D.has_arc(u, v) && !D.has_arc(v, u) && D.d_in(u) < 4 && D.d_in(v) >= 2 && D.d_out(u) >= 2) { D.del_arc(u, v); D.add_arc(v, u); op = 3; }
            else if (mv == 3 && w != u && w != v && D.has_arc(u, v) && !D.has_arc(u, w) && !D.has_arc(w, u) && D.d_in(v) >= 2 && D.d_in(w) < 4) { D.del_arc(u, v); D.add_arc(u, w); op = 4; }
            if (!op) continue;
            double ns = score(D);
            if (ns >= cur || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((ns - cur) / temp)) cur = ns;
            else {
                if (op == 1) D.del_arc(u, v);
                else if (op == 2) D.add_arc(u, v);
                else if (op == 3) { D.del_arc(v, u); D.add_arc(u, v); }
                else if (op == 4) { D.del_arc(u, w); D.add_arc(u, v); }
            }
            if (cur >= 500.0) {
                int exact_d = 1e9, exact_ug = 1e9;
                for (int x = 0; x < n; x++) {
                    UInfo inf = eval_v(D, x);
                    exact_d = min(exact_d, inf.delta);
                    exact_ug = min(exact_ug, inf.uplus_gap);
                }
                if (exact_d >= 1) {
                    hit_delta_ge1++;
                    if (exact_ug >= 1) hit_ug_ge1++;
                    cout << "!!! FOUND Ori SF Delta^-<=4 with Delta*_W=" << exact_d << ", min_U+_gap=" << exact_ug << " (n=" << n << ") !!!\n";
                    return;
                }
            }
        }
        int min_d = 1e9, min_ug = 1e9;
        for (int x = 0; x < n; x++) {
            UInfo inf = eval_v(D, x);
            min_d = min(min_d, inf.delta);
            min_ug = min(min_ug, inf.uplus_gap);
        }
        best_delta = max(best_delta, min_d);
        best_ug = max(best_ug, min_ug);
    }
    cout << "[Seeded SA Ori SF Delta^-<=4] max(Delta*_W)=" << best_delta
         << ", max(min_U+_gap)=" << best_ug
         << ", hit(Delta>=1)=" << hit_delta_ge1
         << ", hit(U+_gap>=1)=" << hit_ug_ge1 << "\n";
}

int main() {
    test_a1_zero_constructions();
    cout << "\n";
    sa_attack_d5_a1zero(150, 3000);
    sa_attack_din4_sf(150, 3000);
    return 0;
}
