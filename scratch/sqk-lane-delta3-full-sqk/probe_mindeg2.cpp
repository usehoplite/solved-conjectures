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
    return {sc, ec, vin, ec - sc - (vin ? 0 : 1), ec - sc - 1};
}

int main() {
    mt19937_64 rng(4242);
    for (int dig = 0; dig <= 1; ++dig) {
        cout << "\n=== " << (dig ? "DIGONS" : "ORIENTED") << " delta^+ >= 2, Delta^+ <= 3 ===" << endl;
        int min_sum = 1000, min_max_m = 1000, min_max_ms = 1000;
        int best_min_sd = -100;
        Digraph best_sum_D, best_max_D;
        for (int n : {5, 6, 7, 8, 9, 10, 12, 14}) {
            for (int restart = 0; restart < 20; ++restart) {
                Digraph D(n);
                for (int i = 0; i < n; ++i) {
                    D.add_arc(i, (i + 1) % n);
                    D.add_arc(i, (i + 2) % n);
                }
                int mode = restart % 3;
                auto eval = [&](const Digraph& G) -> double {
                    int s = 0, mx = -100, mxs = -100, mn_sd = 100;
                    for (int v = 0; v < G.n; ++v) {
                        auto ci = clow_info(G, v);
                        s += ci.margin_t1;
                        mx = max(mx, ci.margin_t1);
                        mxs = max(mxs, ci.margin_strict);
                        mn_sd = min(mn_sd, ci.s_cnt - G.d_out(v));
                    }
                    if (mode == 0) return s;
                    if (mode == 1) return mx * 100.0 + s * 0.5;
                    return -mn_sd * 100.0 + s * 0.5;
                };
                double cur = eval(D);
                for (int step = 0; step < 3000; ++step) {
                    Digraph cand = D;
                    int op = rng() % 3;
                    if (op == 0) {
                        int u = rng() % n, v = rng() % n;
                        if (u == v || cand.has_arc(u, v) || cand.d_out(u) >= 3) continue;
                        if (!dig && cand.has_arc(v, u)) continue;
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
                        if (v_new == u || cand.has_arc(u, v_new)) continue;
                        if (!dig && cand.has_arc(v_new, u)) continue;
                        if (cand.d_in(v_old) <= 1) continue;
                        cand.rem_arc(u, v_old);
                        cand.add_arc(u, v_new);
                    }
                    double nc = eval(cand);
                    double temp = 4.0 * (1.0 - step / 3000.0) + 0.05;
                    if (nc <= cur || exp((cur - nc) / temp) > (rng() % 10000) / 10000.0) {
                        D = cand; cur = nc;
                        int s = 0, mx = -100, mxs = -100, mn_sd = 100;
                        for (int v = 0; v < n; ++v) {
                            auto ci = clow_info(D, v);
                            s += ci.margin_t1;
                            mx = max(mx, ci.margin_t1);
                            mxs = max(mxs, ci.margin_strict);
                            mn_sd = min(mn_sd, ci.s_cnt - D.d_out(v));
                        }
                        if (s < min_sum) { min_sum = s; best_sum_D = D; }
                        if (mx < min_max_m) { min_max_m = mx; best_max_D = D; }
                        if (mxs < min_max_ms) min_max_ms = mxs;
                        if (mn_sd > best_min_sd) best_min_sd = mn_sd;
                    }
                }
            }
        }
        cout << "  min unweighted sum = " << min_sum << " (n=" << best_sum_D.n << ")" << endl;
        cout << "  min max_v margin_t1 = " << min_max_m << " (n=" << best_max_D.n << ")" << endl;
        cout << "  min max_v margin_strict = " << min_max_ms << endl;
        cout << "  max min_v (|S|-d+) = " << best_min_sd << endl;
        if (min_sum < 0) {
            cout << "  Neg-sum graph (n=" << best_sum_D.n << "):" << endl;
            for (int v = 0; v < best_sum_D.n; ++v) {
                auto ci = clow_info(best_sum_D, v);
                cout << "    v=" << v << " d-=" << best_sum_D.d_in(v) << " d+=" << best_sum_D.d_out(v)
                     << " |S|=" << ci.s_cnt << " |E|=" << ci.e_cnt << " m=" << ci.margin_t1 << endl;
            }
        }
    }
    return 0;
}
