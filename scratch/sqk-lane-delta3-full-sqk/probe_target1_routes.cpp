#include <bits/stdc++.h>
using namespace std;

using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    void rem_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
    int d_out(int u) const { return __builtin_popcountll(out[u]); }
    int d_in(int u) const { return __builtin_popcountll(in[u]); }
};

struct ClowInfo {
    u64 S_mask, E_mask;
    int s_cnt, e_cnt;
    bool v_in_NS;
    int margin_t1;
};

ClowInfo clow_info(const Digraph& D, int v) {
    u64 all = (1ULL << D.n) - 1;
    u64 rem = all & ~(D.out[v] | (1ULL << v));
    u64 S = 0, tmp = rem;
    while (tmp) {
        int u = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        if ((D.in[u] & rem) == 0) S |= (1ULL << u);
    }
    u64 NS = 0;
    tmp = S;
    while (tmp) {
        int u = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        NS |= D.out[u];
    }
    u64 E = D.out[v] | NS;
    int sc = __builtin_popcountll(S);
    int ec = __builtin_popcountll(E);
    bool vin = (NS >> v) & 1ULL;
    return {S, E, sc, ec, vin, ec - sc - (vin ? 0 : 1)};
}

// Algorithm 1 generalization for an independent set I (instead of single vertex v):
// Delete N^+[I] u N^+[S(I)], put S(I) into K, peel loop, then add I_unhit = I \ N^+(K u R).
// Worst-case t=1 criterion for an IS I:
// Let S = sources of D - N^+[I], E = N^+(I) u N^+(S).
// Let I_hit = I & N^+(S). (Vertices in I_hit are GUARANTEED evicted by S(I)!)
// Notice V_deleted = (I \ I_hit) u S u E (disjoint? Wait: S is disjoint from N^+[I] and from N^+(S),
// and (I \ I_hit) is disjoint from N^+(I) (I is IS) and from N^+(S) (by def of I_hit)!).
// So |V_deleted| = |I \ I_hit| + |S| + |E|, and we add at most |S| + |I \ I_hit| vertices!
// For 2(|S| + |I \ I_hit|) <= |I \ I_hit| + |S| + |E|, we need:
//   |E| >= |S| + |I \ I_hit|  <==>  margin_IS(I) = |E| - |S| - |I \ I_hit| >= 0 !!
int clow_is_margin(const Digraph& D, u64 I) {
    u64 all = (1ULL << D.n) - 1;
    u64 NpI = 0, tmp = I;
    while (tmp) {
        int v = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        NpI |= D.out[v];
    }
    u64 rem = all & ~(I | NpI);
    u64 S = 0;
    tmp = rem;
    while (tmp) {
        int u = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        if ((D.in[u] & rem) == 0) S |= (1ULL << u);
    }
    u64 NS = 0;
    tmp = S;
    while (tmp) {
        int u = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        NS |= D.out[u];
    }
    u64 E = NpI | NS;
    u64 I_unhit = I & ~NS;
    return __builtin_popcountll(E) - __builtin_popcountll(S) - __builtin_popcountll(I_unhit);
}

int main() {
    // 0. Verify G_24 (oriented, SC, sink-free, Delta^+ = 3, |S(v)| >= d^+(v) + 1 for ALL v)
    {
        Digraph G(24);
        // Per i in {0, 1}: 12 vertices:
        // h_i = 12*i + 0
        // a_i, b_i, c_i = 12*i + 1, 2, 3
        // u_{i,0..3} = 12*i + 4, 5, 6, 7
        // w_{i,0..3} = 12*i + 8, 9, 10, 11
        for (int i = 0; i < 2; ++i) {
            int b = 12 * i, nb = 12 * ((i + 1) % 2);
            int h = b + 0, nh = nb + 0;
            int a = b + 1, bb = b + 2, c = b + 3;
            G.add_arc(h, a); G.add_arc(h, bb); G.add_arc(h, c);
            G.add_arc(a, b + 4); G.add_arc(a, b + 5); G.add_arc(a, nh);
            G.add_arc(bb, b + 6); G.add_arc(bb, b + 7); G.add_arc(bb, nh);
            G.add_arc(c, b + 4); G.add_arc(c, b + 6); G.add_arc(c, nh);
            for (int j = 0; j < 4; ++j) {
                G.add_arc(b + 4 + j, nh);
                G.add_arc(b + 4 + j, b + 8 + j);
                G.add_arc(b + 8 + j, nh);
            }
        }
        int min_sd = 100, min_m = 100, max_dout = 0;
        bool oriented = true;
        for (int u = 0; u < 24; ++u) {
            max_dout = max(max_dout, G.d_out(u));
            for (int v = u + 1; v < 24; ++v) if (G.has_arc(u, v) && G.has_arc(v, u)) oriented = false;
            auto ci = clow_info(G, u);
            min_sd = min(min_sd, ci.s_cnt - G.d_out(u));
            min_m = min(min_m, ci.margin_t1);
        }
        cout << "=== G_24 VERIFICATION ===" << endl;
        cout << "n=24 oriented=" << oriented << " max_dout=" << max_dout
             << " min_v(|S(v)| - d^+(v))=" << min_sd << " min_v(margin_t1)=" << min_m << endl;
    }

    // 1. Check T7 + 2 sinks/vertex for Clow-IS (size <= 2) AND general Delta^- <= 3 with sinks!
    {
        // Build T7 + 2 sinks/vertex (n=21)
        Digraph T(21);
        for (int i = 0; i < 7; ++i) {
            for (int d : {1, 2, 4}) T.add_arc(i, (i + d) % 7);
            T.add_arc(i, 7 + 2 * i);
            T.add_arc(i, 7 + 2 * i + 1);
        }
        int best_m1 = -100, best_m2 = -100;
        for (int v = 0; v < 7; ++v) best_m1 = max(best_m1, clow_info(T, v).margin_t1);
        for (int u = 0; u < 21; ++u) {
            for (int v = u + 1; v < 21; ++v) {
                if (T.has_arc(u, v) || T.has_arc(v, u)) continue;
                best_m2 = max(best_m2, clow_is_margin(T, (1ULL << u) | (1ULL << v)));
            }
        }
        cout << "\n=== T7 + 2 sinks/vertex (n=21, Delta^-=3) ===" << endl;
        cout << "best Clow t=1 (size 1, non-sinks) = " << best_m1 << ", best Clow-IS (size 2, any IS) = " << best_m2 << endl;
    }

    // 2. Test Delta^-(D) <= 3 with |Z| = 1: can min_{v in W} (|S(v)| - d^+(v)) EVER be >= 1?
    cout << "\n=== Target 1B: SA on Delta^-(D) <= 3 with |Z| = 1 (maximize min_{v in W} (|S(v)| - d^+(v))) ===" << endl;
    mt19937_64 rng(2026);
    for (int n : {7, 9, 11, 13, 15}) {
        int best_min_sd = -100;
        int best_max_m = 100;
        for (int restart = 0; restart < 30; ++restart) {
            Digraph D(n);
            for (int i = 0; i < n - 1; ++i) D.add_arc(i, (i + 1) % (n - 1));
            D.add_arc(0, n - 1);
            auto eval = [&](const Digraph& G) -> double {
                int mn_sd = 100, mx_m = -100;
                double sum_sd = 0;
                for (int v = 0; v < G.n - 1; ++v) {
                    auto ci = clow_info(G, v);
                    int sd = ci.s_cnt - G.d_out(v);
                    mn_sd = min(mn_sd, sd);
                    mx_m = max(mx_m, ci.margin_t1);
                    sum_sd += sd;
                }
                return (restart % 2 == 0) ? (mn_sd * 100.0 + sum_sd) : (-mx_m * 100.0 + sum_sd);
            };
            double cur = eval(D);
            for (int step = 0; step < 4000; ++step) {
                Digraph cand = D;
                int op = rng() % 3;
                if (op == 0) {
                    int u = rng() % (n - 1), v = rng() % n;
                    if (u == v || cand.has_arc(u, v) || cand.d_in(v) >= 3) continue;
                    cand.add_arc(u, v);
                } else if (op == 1) {
                    int u = rng() % (n - 1), v = rng() % n;
                    if (!cand.has_arc(u, v) || cand.d_in(v) <= 1) continue;
                    cand.rem_arc(u, v);
                    if ((cand.out[u] & ((1ULL << (n - 1)) - 1)) == 0) continue;
                } else {
                    int v = rng() % n;
                    vector<int> ins;
                    for (int u = 0; u < n - 1; ++u) if (cand.has_arc(u, v)) ins.push_back(u);
                    int u_old = ins[rng() % ins.size()];
                    int u_new = rng() % (n - 1);
                    if (u_new == v || cand.has_arc(u_new, v)) continue;
                    cand.rem_arc(u_old, v);
                    cand.add_arc(u_new, v);
                    if ((cand.out[u_old] & ((1ULL << (n - 1)) - 1)) == 0) continue;
                }
                double nc = eval(cand);
                double temp = 5.0 * (1.0 - step / 4000.0) + 0.05;
                if (nc >= cur || exp((nc - cur) / temp) > (rng() % 10000) / 10000.0) {
                    D = cand;
                    cur = nc;
                    int mn_sd = 100, mx_m = -100;
                    for (int v = 0; v < n - 1; ++v) {
                        auto ci = clow_info(D, v);
                        mn_sd = min(mn_sd, ci.s_cnt - D.d_out(v));
                        mx_m = max(mx_m, ci.margin_t1);
                    }
                    best_min_sd = max(best_min_sd, mn_sd);
                    best_max_m = min(best_max_m, mx_m);
                }
            }
        }
        cout << "n=" << n << " (|Z|=1): max(min_v(|S|-d+))=" << best_min_sd
             << ", min(max_v margin_t1)=" << best_max_m << endl;
    }
    return 0;
}
