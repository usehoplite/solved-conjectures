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
    mt19937_64 rng(7777);

    for (int dig = 0; dig <= 1; ++dig) {
        cout << "\n=== " << (dig ? "DIGONS" : "ORIENTED") << " delta^+ >= 2, Delta^+ <= 3 Rules ===" << endl;
        int fail_argmax_din = 0;
        int fail_heavy_exists = 0;
        int fail_sum_din2 = 0;
        int fail_sum_heavy = 0;
        int fail_argmin_S = 0;
        int min_heavy_max = 100;
        for (int n : {6, 8, 10, 12, 14, 16}) {
            for (int restart = 0; restart < 20; ++restart) {
                Digraph D(n);
                for (int i = 0; i < n; ++i) { D.add_arc(i, (i+1)%n); D.add_arc(i, (i+2)%n); }
                int mode = restart % 5;
                auto eval = [&](const Digraph& G) -> double {
                    vector<ClowInfo> ci(G.n);
                    int mx_din = 0, mn_S = 100;
                    for (int v = 0; v < G.n; ++v) {
                        ci[v] = clow_info(G, v);
                        mx_din = max(mx_din, G.d_in(v));
                        mn_S = min(mn_S, ci[v].s_cnt);
                    }
                    if (mode == 0) {
                        int b = -100;
                        for (int v = 0; v < G.n; ++v) if (G.d_in(v) == mx_din) b = max(b, ci[v].margin_t1);
                        return b * 100.0;
                    } else if (mode == 1) {
                        int b = -100; bool hasH = false;
                        for (int v = 0; v < G.n; ++v) if (G.d_in(v) >= 4) { hasH = true; b = max(b, ci[v].margin_t1); }
                        return hasH ? b * 100.0 : 500.0;
                    } else if (mode == 2) {
                        double s = 0;
                        for (int v = 0; v < G.n; ++v) s += (double)G.d_in(v) * G.d_in(v) * ci[v].margin_t1;
                        return s;
                    } else if (mode == 3) {
                        double s = 0; bool hasH = false;
                        for (int v = 0; v < G.n; ++v) if (G.d_in(v) >= 4) { hasH = true; s += (G.d_in(v) - 3) * ci[v].margin_t1; }
                        return hasH ? s : 500.0;
                    } else {
                        int b = -100;
                        for (int v = 0; v < G.n; ++v) if (ci[v].s_cnt == mn_S) b = max(b, ci[v].margin_t1);
                        return b * 100.0;
                    }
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
                        cand.rem_arc(u, v_old); cand.add_arc(u, v_new);
                    }
                    double nc = eval(cand);
                    double temp = 5.0 * (1.0 - step / 3000.0) + 0.05;
                    if (nc <= cur || exp((cur - nc) / temp) > (rng() % 10000) / 10000.0) {
                        D = cand; cur = nc;
                        vector<ClowInfo> ci(n);
                        int mx_din = 0, mn_S = 100;
                        for (int v = 0; v < n; ++v) {
                            ci[v] = clow_info(D, v);
                            mx_din = max(mx_din, D.d_in(v));
                            mn_S = min(mn_S, ci[v].s_cnt);
                        }
                        int b0 = -100, b1 = -100, b4 = -100;
                        double s2 = 0, s3 = 0; bool hasH = false;
                        for (int v = 0; v < n; ++v) {
                            if (D.d_in(v) == mx_din) b0 = max(b0, ci[v].margin_t1);
                            if (D.d_in(v) >= 4) { hasH = true; b1 = max(b1, ci[v].margin_t1); s3 += (D.d_in(v) - 3) * ci[v].margin_t1; }
                            s2 += (double)D.d_in(v) * D.d_in(v) * ci[v].margin_t1;
                            if (ci[v].s_cnt == mn_S) b4 = max(b4, ci[v].margin_t1);
                        }
                        if (b0 < 0) fail_argmax_din++;
                        if (hasH && b1 < 0) fail_heavy_exists++;
                        if (hasH) min_heavy_max = min(min_heavy_max, b1);
                        if (s2 < -1e-9) fail_sum_din2++;
                        if (hasH && s3 < -1e-9) fail_sum_heavy++;
                        if (b4 < 0) fail_argmin_S++;
                    }
                }
            }
        }
        cout << "  fail_argmax_din   = " << fail_argmax_din << endl;
        cout << "  fail_heavy_exists = " << fail_heavy_exists << " (min max_{v in H} m = " << min_heavy_max << ")" << endl;
        cout << "  fail_sum_din2     = " << fail_sum_din2 << endl;
        cout << "  fail_sum_heavy    = " << fail_sum_heavy << endl;
        cout << "  fail_argmin_S     = " << fail_argmin_S << endl;
    }

    cout << "\n=== 2: Minimum |Z| to violate |S_D(r)| <= d^+_D(r) in Delta^-(D) <= 3 ===" << endl;
    for (int nz : {1, 2, 3, 4, 5, 6}) {
        int best_min_sd = -100;
        int best_nw = -1;
        for (int nw : {4, 5, 6, 7, 8}) {
            int n = nw + nz;
            for (int restart = 0; restart < 15; ++restart) {
                Digraph D(n);
                for (int i = 0; i < nw; ++i) D.add_arc(i, (i + 1) % nw);
                for (int z = 0; z < nz; ++z) D.add_arc(z % nw, nw + z);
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
                        if (mn > best_min_sd) { best_min_sd = mn; best_nw = nw; }
                    }
                }
            }
        }
        cout << "  |Z|=" << nz << ": max(min_{v in W}(|S|-d+)) = " << best_min_sd << " (at |W|=" << best_nw << ")" << endl;
    }
    return 0;
}
