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

int main() {
    mt19937_64 rng(2026);

    cout << "=== TEST 1: Maximize min_v (|S(v)| - d^+(v)) on sink-free Delta^+(D) <= 3 ===" << endl;
    for (int dig = 0; dig <= 1; ++dig) {
        int best_min_sd = -100, best_n = -1;
        Digraph best_D;
        for (int n : {6, 8, 9, 10, 12, 14, 15, 16, 18}) {
            for (int restart = 0; restart < 20; ++restart) {
                Digraph D(n);
                for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
                auto eval = [&](const Digraph& G) -> double {
                    int mn = 100;
                    double sum_neg = 0;
                    for (int v = 0; v < G.n; ++v) {
                        int sd = clow_info(G, v).s_cnt - G.d_out(v);
                        mn = min(mn, sd);
                        if (sd <= 0) sum_neg += (sd - 1);
                    }
                    return mn * 100.0 + sum_neg;
                };
                double cur = eval(D);
                for (int step = 0; step < 5000; ++step) {
                    Digraph cand = D;
                    int op = rng() % 3;
                    if (op == 0) {
                        int u = rng() % n, v = rng() % n;
                        if (u == v || cand.has_arc(u, v) || cand.d_out(u) >= 3) continue;
                        if (!dig && cand.has_arc(v, u)) continue;
                        cand.add_arc(u, v);
                    } else if (op == 1) {
                        int u = rng() % n, v = rng() % n;
                        if (!cand.has_arc(u, v) || cand.d_out(u) <= 1 || cand.d_in(v) <= 1) continue;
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
                    double temp = 5.0 * (1.0 - step / 5000.0) + 0.05;
                    if (nc >= cur || exp((nc - cur) / temp) > (rng() % 10000) / 10000.0) {
                        D = cand;
                        cur = nc;
                        int mn = 100;
                        for (int v = 0; v < n; ++v) mn = min(mn, clow_info(D, v).s_cnt - D.d_out(v));
                        if (mn > best_min_sd) {
                            best_min_sd = mn;
                            best_n = n;
                            best_D = D;
                        }
                    }
                }
            }
        }
        cout << (dig ? "[DIGONS] " : "[ORIENTED] ")
             << "max over all SA of min_v (|S(v)| - d^+(v)) = " << best_min_sd << " (at n=" << best_n << ")" << endl;
        if (best_min_sd >= 1) {
            for (int v = 0; v < best_D.n; ++v) {
                auto ci = clow_info(best_D, v);
                cout << "  v=" << v << " d-=" << best_D.d_in(v) << " d+=" << best_D.d_out(v)
                     << " |S|=" << ci.s_cnt << " |E|=" << ci.e_cnt << " m=" << ci.margin_t1 << endl;
            }
        }
    }

    cout << "\n=== TEST 2: Attack Rule 6 (all v with |S(v)|-d^+(v)==min have margin_t1 < 0) on sink-free Delta^+<=3 ===" << endl;
    for (int dig = 0; dig <= 1; ++dig) {
        int min_rule6 = 100;
        for (int n : {6, 8, 10, 12, 14, 16}) {
            for (int restart = 0; restart < 20; ++restart) {
                Digraph D(n);
                for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
                auto eval = [&](const Digraph& G) -> double {
                    int mn_sd = 100;
                    vector<ClowInfo> ci(G.n);
                    for (int v = 0; v < G.n; ++v) {
                        ci[v] = clow_info(G, v);
                        mn_sd = min(mn_sd, ci[v].s_cnt - G.d_out(v));
                    }
                    int best_m = -100;
                    for (int v = 0; v < G.n; ++v) {
                        if (ci[v].s_cnt - G.d_out(v) == mn_sd) best_m = max(best_m, ci[v].margin_t1);
                    }
                    return best_m * 100.0 - mn_sd * 10.0;
                };
                double cur = eval(D);
                for (int step = 0; step < 4000; ++step) {
                    Digraph cand = D;
                    int op = rng() % 3;
                    if (op == 0) {
                        int u = rng() % n, v = rng() % n;
                        if (u == v || cand.has_arc(u, v) || cand.d_out(u) >= 3) continue;
                        if (!dig && cand.has_arc(v, u)) continue;
                        cand.add_arc(u, v);
                    } else if (op == 1) {
                        int u = rng() % n, v = rng() % n;
                        if (!cand.has_arc(u, v) || cand.d_out(u) <= 1 || cand.d_in(v) <= 1) continue;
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
                    double temp = 5.0 * (1.0 - step / 4000.0) + 0.05;
                    if (nc <= cur || exp((cur - nc) / temp) > (rng() % 10000) / 10000.0) {
                        D = cand;
                        cur = nc;
                        int mn_sd = 100;
                        vector<ClowInfo> ci(n);
                        for (int v = 0; v < n; ++v) {
                            ci[v] = clow_info(D, v);
                            mn_sd = min(mn_sd, ci[v].s_cnt - D.d_out(v));
                        }
                        int best_m = -100;
                        for (int v = 0; v < n; ++v) {
                            if (ci[v].s_cnt - D.d_out(v) == mn_sd) best_m = max(best_m, ci[v].margin_t1);
                        }
                        if (best_m < min_rule6) min_rule6 = best_m;
                    }
                }
            }
        }
        cout << (dig ? "[DIGONS] " : "[ORIENTED] ") << "min Rule 6 margin = " << min_rule6 << endl;
    }

    cout << "\n=== TEST 3: Maximize min_{v in W} (|S(v)| - d^+(v)) on b_max = 1 Delta^+(D) <= 3 ===" << endl;
    for (int dig = 0; dig <= 1; ++dig) {
        int best_min_sd = -100, best_n = -1;
        Digraph best_D;
        for (int nw : {6, 8, 10, 12}) {
            for (int nz : {1, 2, 3, 4}) {
                int n = nw + nz;
                for (int restart = 0; restart < 10; ++restart) {
                    Digraph D(n);
                    for (int i = 0; i < nw; ++i) D.add_arc(i, (i + 1) % nw);
                    for (int z = 0; z < nz; ++z) D.add_arc(z % nw, nw + z);
                    auto valid = [&](const Digraph& G) -> bool {
                        for (int v = 0; v < n; ++v) if (G.d_in(v) == 0) return false;
                        for (int v = 0; v < nw; ++v) {
                            if (G.d_out(v) > 3) return false;
                            int b = __builtin_popcountll(G.out[v] >> nw);
                            int a = G.d_out(v) - b;
                            if (a == 0 || b > 1) return false;
                        }
                        return true;
                    };
                    auto eval = [&](const Digraph& G) -> double {
                        int mn = 100;
                        double sum_neg = 0;
                        for (int v = 0; v < nw; ++v) {
                            int sd = clow_info(G, v).s_cnt - G.d_out(v);
                            mn = min(mn, sd);
                            if (sd <= 0) sum_neg += (sd - 1);
                        }
                        return mn * 100.0 + sum_neg;
                    };
                    double cur = eval(D);
                    for (int step = 0; step < 3000; ++step) {
                        Digraph cand = D;
                        int op = rng() % 3;
                        if (op == 0) {
                            int u = rng() % nw, v = rng() % n;
                            if (u == v || cand.has_arc(u, v) || cand.d_out(u) >= 3) continue;
                            if (!dig && cand.has_arc(v, u)) continue;
                            cand.add_arc(u, v);
                        } else if (op == 1) {
                            int u = rng() % nw, v = rng() % n;
                            if (!cand.has_arc(u, v)) continue;
                            cand.rem_arc(u, v);
                        } else {
                            int u = rng() % nw;
                            vector<int> outs;
                            for (int v = 0; v < n; ++v) if (cand.has_arc(u, v)) outs.push_back(v);
                            int v_old = outs[rng() % outs.size()];
                            int v_new = rng() % n;
                            if (v_new == u || cand.has_arc(u, v_new)) continue;
                            if (!dig && cand.has_arc(v_new, u)) continue;
                            cand.rem_arc(u, v_old);
                            cand.add_arc(u, v_new);
                        }
                        if (!valid(cand)) continue;
                        double nc = eval(cand);
                        double temp = 5.0 * (1.0 - step / 3000.0) + 0.05;
                        if (nc >= cur || exp((nc - cur) / temp) > (rng() % 10000) / 10000.0) {
                            D = cand;
                            cur = nc;
                            int mn = 100;
                            for (int v = 0; v < nw; ++v) mn = min(mn, clow_info(D, v).s_cnt - D.d_out(v));
                            if (mn > best_min_sd) {
                                best_min_sd = mn;
                                best_n = n;
                                best_D = D;
                            }
                        }
                    }
                }
            }
        }
        cout << (dig ? "[DIGONS] " : "[ORIENTED] ")
             << "b_max=1 max over all SA of min_{v in W} (|S(v)| - d^+(v)) = " << best_min_sd
             << " (at n=" << best_n << ")" << endl;
    }
    return 0;
}
