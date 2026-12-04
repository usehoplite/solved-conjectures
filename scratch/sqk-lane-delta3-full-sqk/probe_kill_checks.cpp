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
    mt19937_64 rng(20261204);

    // 1. Stress-test sum d^-(v)^2 * margin(v) AND argmin |S(v)| on ORIENTED delta^+ >= 2, Delta^+ <= 3
    cout << "=== 1: Stress-test oriented delta^+ >= 2, Delta^+ <= 3 ===" << endl;
    double min_sum_din2 = 1e18;
    int min_argmin_S_m = 100;
    int max_min_S = -1;
    for (int n : {8, 10, 12, 14, 16, 20, 24}) {
        for (int restart = 0; restart < 20; ++restart) {
            Digraph D(n);
            for (int i = 0; i < n; ++i) { D.add_arc(i, (i+1)%n); D.add_arc(i, (i+2)%n); }
            int mode = restart % 2; // 0: min sum d^-^2 * m, 1: min argmin_S margin
            auto eval = [&](const Digraph& G) -> double {
                double s2 = 0;
                int mn_S = 100;
                vector<ClowInfo> ci(G.n);
                for (int v = 0; v < G.n; ++v) {
                    ci[v] = clow_info(G, v);
                    mn_S = min(mn_S, ci[v].s_cnt);
                    s2 += (double)G.d_in(v) * G.d_in(v) * ci[v].margin_t1;
                }
                if (mode == 0) return s2;
                int best_m = -100;
                for (int v = 0; v < G.n; ++v) if (ci[v].s_cnt == mn_S) best_m = max(best_m, ci[v].margin_t1);
                return best_m * 100.0 - mn_S * 10.0;
            };
            double cur = eval(D);
            for (int step = 0; step < 5000; ++step) {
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
                double nc = eval(cand);
                double temp = 10.0 * (1.0 - step / 5000.0) + 0.05;
                if (nc <= cur || exp((cur - nc) / temp) > (rng() % 10000) / 10000.0) {
                    D = cand; cur = nc;
                    double s2 = 0;
                    int mn_S = 100;
                    vector<ClowInfo> ci(n);
                    for (int v = 0; v < n; ++v) {
                        ci[v] = clow_info(D, v);
                        mn_S = min(mn_S, ci[v].s_cnt);
                        s2 += (double)D.d_in(v) * D.d_in(v) * ci[v].margin_t1;
                    }
                    int best_m = -100;
                    for (int v = 0; v < n; ++v) if (ci[v].s_cnt == mn_S) best_m = max(best_m, ci[v].margin_t1);
                    min_sum_din2 = min(min_sum_din2, s2);
                    min_argmin_S_m = min(min_argmin_S_m, best_m);
                    max_min_S = max(max_min_S, mn_S);
                }
            }
        }
    }
    cout << "ORIENTED delta^+>=2, Delta^+<=3: min sum(d-^2*m)=" << min_sum_din2
         << ", min(max_{argmin |S|} m)=" << min_argmin_S_m
         << ", max(min_v |S(v)|)=" << max_min_S << endl;

    // 2. Verify G_24' (delta^+=2, Delta^+=3) and G_48 (3-out-regular)
    {
        Digraph G(24);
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
                G.add_arc(b + 8 + j, h);
            }
        }
        int mn_d = 100, mx_d = 0, mn_sd = 100, mn_m = 100;
        bool ori = true;
        for (int u = 0; u < 24; ++u) {
            mn_d = min(mn_d, G.d_out(u)); mx_d = max(mx_d, G.d_out(u));
            for (int v = u + 1; v < 24; ++v) if (G.has_arc(u, v) && G.has_arc(v, u)) ori = false;
            auto ci = clow_info(G, u);
            mn_sd = min(mn_sd, ci.s_cnt - G.d_out(u));
            mn_m = min(mn_m, ci.margin_strict);
        }
        cout << "G_24' (n=24): ori=" << ori << " d+ in [" << mn_d << "," << mx_d << "]"
             << " min(|S|-d+)=" << mn_sd << " min(margin_strict)=" << mn_m << endl;
    }
    {
        Digraph G(48);
        for (int i = 0; i < 4; ++i) {
            int b = 12 * i, nb1 = 12 * ((i + 1) % 4), nb2 = 12 * ((i + 2) % 4), nb3 = 12 * ((i + 3) % 4);
            int h = b + 0, nh1 = nb1 + 0, nh2 = nb2 + 0, nh3 = nb3 + 0;
            int a = b + 1, bb = b + 2, c = b + 3;
            G.add_arc(h, a); G.add_arc(h, bb); G.add_arc(h, c);
            G.add_arc(a, b + 4); G.add_arc(a, b + 5); G.add_arc(a, nh1);
            G.add_arc(bb, b + 6); G.add_arc(bb, b + 7); G.add_arc(bb, nh1);
            G.add_arc(c, b + 4); G.add_arc(c, b + 6); G.add_arc(c, nh1);
            for (int j = 0; j < 4; ++j) {
                G.add_arc(b + 4 + j, nh1);
                G.add_arc(b + 4 + j, b + 8 + j);
                G.add_arc(b + 4 + j, nh2);
                G.add_arc(b + 8 + j, nh1);
                G.add_arc(b + 8 + j, nh2);
                G.add_arc(b + 8 + j, nh3);
            }
        }
        int mn_d = 100, mx_d = 0, mn_sd = 100, mn_m = 100;
        bool ori = true;
        for (int u = 0; u < 48; ++u) {
            mn_d = min(mn_d, G.d_out(u)); mx_d = max(mx_d, G.d_out(u));
            for (int v = u + 1; v < 48; ++v) if (G.has_arc(u, v) && G.has_arc(v, u)) ori = false;
            auto ci = clow_info(G, u);
            mn_sd = min(mn_sd, ci.s_cnt - G.d_out(u));
            mn_m = min(mn_m, ci.margin_strict);
        }
        cout << "G_48  (n=48): ori=" << ori << " d+ in [" << mn_d << "," << mx_d << "]"
             << " min(|S|-d+)=" << mn_sd << " min(margin_strict)=" << mn_m << endl;
    }
    return 0;
}
