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
    int margin_strict;
};

ClowInfo clow_info(const Digraph& D, int v) {
    u64 all = (1ULL << D.n) - 1;
    u64 rem = all & ~(D.out[v] | (1ULL << v));
    u64 S = 0, tmp = rem;
    while (tmp) {
        int u = __builtin_ctzll(tmp); tmp &= tmp - 1;
        if ((D.in[u] & rem) == 0) S |= (1ULL << u);
    }
    u64 NS = 0;
    tmp = S;
    while (tmp) {
        int u = __builtin_ctzll(tmp); tmp &= tmp - 1;
        NS |= D.out[u];
    }
    u64 E = D.out[v] | NS;
    int sc = __builtin_popcountll(S);
    int ec = __builtin_popcountll(E);
    bool vin = (NS >> v) & 1ULL;
    return {S, E, sc, ec, vin, ec - sc - (vin ? 0 : 1), ec - sc - 1};
}

void print_graph(const Digraph& D, const string& label) {
    cout << "--- " << label << " (n=" << D.n << ") ---" << endl;
    for (int v = 0; v < D.n; ++v) {
        auto ci = clow_info(D, v);
        cout << "  v=" << v << " (d-=" << D.d_in(v) << ", d+=" << D.d_out(v)
             << ", |S|=" << ci.s_cnt << ", |E|=" << ci.e_cnt
             << ", vin=" << ci.v_in_NS << ", m=" << ci.margin_t1
             << ", ms=" << ci.margin_strict << ") -> {";
        bool first = true;
        for (int u = 0; u < D.n; ++u) if (D.has_arc(v, u)) {
            if (!first) cout << ",";
            cout << u; first = false;
        }
        cout << "}" << endl;
    }
}

int main() {
    mt19937_64 rng(5555);

    // 1. Find neg-sum oriented delta^+ >= 2, Delta^+ <= 3 graph at n=8
    {
        int n = 8, best_s = 1000;
        Digraph best_D(n);
        for (int restart = 0; restart < 30; ++restart) {
            Digraph D(n);
            for (int i = 0; i < n; ++i) { D.add_arc(i, (i+1)%n); D.add_arc(i, (i+2)%n); }
            auto eval = [&](const Digraph& G) {
                int s = 0;
                for (int v = 0; v < n; ++v) s += clow_info(G, v).margin_t1;
                return s;
            };
            int cur = eval(D);
            for (int step = 0; step < 4000; ++step) {
                Digraph cand = D;
                int op = rng() % 3;
                if (op == 0) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v || cand.has_arc(u, v) || cand.has_arc(v, u) || cand.d_out(u) >= 3) continue;
                    cand.add_arc(u, v);
                } else if (op == 1) {
                    int u = rng() % n, v = rng() % n;
                    if (!cand.has_arc(u, v) || cand.d_out(u) <= 2 || cand.d_in(v) <= 1) continue;
                    cand.rem_arc(u, v);
                } else {
                    int u = rng() % n;
                    vector<int> outs;
                    for (int v = 0; v < n; ++v) if (cand.has_arc(u, v)) outs.push_back(v);
                    int v_old = outs[rng() % outs.size()];
                    int v_new = rng() % n;
                    if (v_new == u || cand.has_arc(u, v_new) || cand.has_arc(v_new, u) || cand.d_in(v_old) <= 1) continue;
                    cand.rem_arc(u, v_old); cand.add_arc(u, v_new);
                }
                int nc = eval(cand);
                double temp = 3.0 * (1.0 - step / 4000.0) + 0.05;
                if (nc <= cur || exp((cur - nc) / temp) > (rng() % 10000) / 10000.0) {
                    D = cand; cur = nc;
                    if (nc < best_s) { best_s = nc; best_D = D; }
                }
            }
        }
        print_graph(best_D, "Oriented delta^+>=2, Delta^+<=3 min sum=" + to_string(best_s));
    }

    // 2. Test local d^+(s)=1 closure with DIGONS:
    // Given s with d^+(s)=1 (N^+(s)={x}), can s, x, AND all y in S(s) AND all z in N^+(x) ALL have margin_t1 < 0?
    cout << "\n=== 2: Test local d^+(s)=1 closure with DIGONS (sink-free Delta^+ <= 3) ===" << endl;
    {
        int min_local_max = 100;
        Digraph best_D;
        for (int n : {6, 7, 8, 9, 10, 12}) {
            for (int restart = 0; restart < 20; ++restart) {
                Digraph D(n);
                // Fix v=0 to have d^+(0) = 1 -> {1}
                D.add_arc(0, 1);
                for (int i = 1; i < n; ++i) D.add_arc(i, (i + 1) % n);
                auto eval = [&](const Digraph& G) -> double {
                    // Local set: {0, 1} u S(0) u N^+(1)
                    auto ci0 = clow_info(G, 0);
                    u64 loc = 1ULL | G.out[0] | ci0.S_mask | G.out[1];
                    int mx = -100, s = 0;
                    u64 tmp = loc;
                    while (tmp) {
                        int u = __builtin_ctzll(tmp); tmp &= tmp - 1;
                        int m = clow_info(G, u).margin_t1;
                        mx = max(mx, m); s += m;
                    }
                    return mx * 100.0 + s;
                };
                double cur = eval(D);
                for (int step = 0; step < 3000; ++step) {
                    Digraph cand = D;
                    int op = rng() % 3;
                    if (op == 0) {
                        int u = 1 + rng() % (n - 1), v = rng() % n;
                        if (u == v || cand.has_arc(u, v) || cand.d_out(u) >= 3) continue;
                        cand.add_arc(u, v);
                    } else if (op == 1) {
                        int u = 1 + rng() % (n - 1), v = rng() % n;
                        if (!cand.has_arc(u, v) || cand.d_out(u) <= 1 || cand.d_in(v) <= 1) continue;
                        cand.rem_arc(u, v);
                    } else {
                        int u = 1 + rng() % (n - 1);
                        vector<int> outs;
                        for (int v = 0; v < n; ++v) if (cand.has_arc(u, v)) outs.push_back(v);
                        int v_old = outs[rng() % outs.size()];
                        int v_new = rng() % n;
                        if (v_new == u || cand.has_arc(u, v_new) || cand.d_in(v_old) <= 1) continue;
                        cand.rem_arc(u, v_old); cand.add_arc(u, v_new);
                    }
                    double nc = eval(cand);
                    double temp = 4.0 * (1.0 - step / 3000.0) + 0.05;
                    if (nc <= cur || exp((cur - nc) / temp) > (rng() % 10000) / 10000.0) {
                        D = cand; cur = nc;
                        auto ci0 = clow_info(D, 0);
                        u64 loc = 1ULL | D.out[0] | ci0.S_mask | D.out[1];
                        int mx = -100;
                        u64 tmp = loc;
                        while (tmp) {
                            int u = __builtin_ctzll(tmp); tmp &= tmp - 1;
                            mx = max(mx, clow_info(D, u).margin_t1);
                        }
                        if (mx < min_local_max) { min_local_max = mx; best_D = D; }
                    }
                }
            }
        }
        cout << "DIGONS d^+(0)=1 local max margin over {0, x} u S(0) u N^+(x) = " << min_local_max << endl;
        if (min_local_max < 0) print_graph(best_D, "Digon d^+(0)=1 local fail");
    }

    // 3. Test Delta^-(D) <= 3 with |Z| = 2: can EVERY non-sink have |S(r)| >= d^+(r) + 1?
    cout << "\n=== 3: SA on Delta^-(D) <= 3 with |Z| = 2 (maximize min_{v in W}(|S(v)| - d^+(v))) ===" << endl;
    for (int n : {7, 9, 11, 13}) {
        int best_min_sd = -100;
        Digraph best_D;
        for (int restart = 0; restart < 25; ++restart) {
            Digraph D(n);
            int nw = n - 2;
            for (int i = 0; i < nw; ++i) D.add_arc(i, (i + 1) % nw);
            D.add_arc(0, nw); D.add_arc(0, nw + 1);
            auto eval = [&](const Digraph& G) -> double {
                int mn = 100; double s = 0;
                for (int v = 0; v < nw; ++v) {
                    int sd = clow_info(G, v).s_cnt - G.d_out(v);
                    mn = min(mn, sd); s += sd;
                }
                return mn * 100.0 + s;
            };
            double cur = eval(D);
            for (int step = 0; step < 3000; ++step) {
                Digraph cand = D;
                int op = rng() % 3;
                if (op == 0) {
                    int u = rng() % nw, v = rng() % n;
                    if (u == v || cand.has_arc(u, v) || cand.d_in(v) >= 3) continue;
                    cand.add_arc(u, v);
                } else if (op == 1) {
                    int u = rng() % nw, v = rng() % n;
                    if (!cand.has_arc(u, v) || cand.d_in(v) <= 1) continue;
                    cand.rem_arc(u, v);
                    if ((cand.out[u] & ((1ULL << nw) - 1)) == 0) continue;
                } else {
                    int v = rng() % n;
                    vector<int> ins;
                    for (int u = 0; u < nw; ++u) if (cand.has_arc(u, v)) ins.push_back(u);
                    int u_old = ins[rng() % ins.size()];
                    int u_new = rng() % nw;
                    if (u_new == v || cand.has_arc(u_new, v)) continue;
                    cand.rem_arc(u_old, v); cand.add_arc(u_new, v);
                    if ((cand.out[u_old] & ((1ULL << nw) - 1)) == 0) continue;
                }
                double nc = eval(cand);
                double temp = 4.0 * (1.0 - step / 3000.0) + 0.05;
                if (nc >= cur || exp((nc - cur) / temp) > (rng() % 10000) / 10000.0) {
                    D = cand; cur = nc;
                    int mn = 100;
                    for (int v = 0; v < nw; ++v) mn = min(mn, clow_info(D, v).s_cnt - D.d_out(v));
                    if (mn > best_min_sd) { best_min_sd = mn; best_D = D; }
                }
            }
        }
        cout << "n=" << n << " (|Z|=2): max(min_{v in W}(|S|-d+)) = " << best_min_sd << endl;
    }
    return 0;
}
