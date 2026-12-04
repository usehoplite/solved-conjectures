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
    bool strongly_connected() const {
        // BFS from 0 on out and in
        u64 vis = 1ULL, q = 1ULL;
        while (q) {
            int u = __builtin_ctzll(q);
            q &= q - 1;
            u64 nxt = out[u] & ~vis;
            vis |= nxt;
            q |= nxt;
        }
        if (vis != ((1ULL << n) - 1)) return false;
        vis = 1ULL; q = 1ULL;
        while (q) {
            int u = __builtin_ctzll(q);
            q &= q - 1;
            u64 nxt = in[u] & ~vis;
            vis |= nxt;
            q |= nxt;
        }
        return vis == ((1ULL << n) - 1);
    }
};

struct ClowInfo {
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
    return {sc, ec, vin, ec - sc - (vin ? 0 : 1)};
}

// Compute stationary distribution of simple random walk (out-walk) via power iteration
vector<double> stationary_out(const Digraph& D) {
    int n = D.n;
    vector<double> p(n, 1.0 / n), np(n, 0.0);
    for (int it = 0; it < 200; ++it) {
        fill(np.begin(), np.end(), 0.0);
        for (int u = 0; u < n; ++u) {
            int d = D.d_out(u);
            double share = p[u] / d;
            u64 mask = D.out[u];
            while (mask) {
                int v = __builtin_ctzll(mask);
                mask &= mask - 1;
                np[v] += share;
            }
        }
        // lazy damping for periodicity
        for (int u = 0; u < n; ++u) p[u] = 0.5 * p[u] + 0.5 * np[u];
    }
    return p;
}

// Compute stationary distribution of reverse random walk (in-walk)
vector<double> stationary_in(const Digraph& D) {
    int n = D.n;
    vector<double> p(n, 1.0 / n), np(n, 0.0);
    for (int it = 0; it < 200; ++it) {
        fill(np.begin(), np.end(), 0.0);
        for (int u = 0; u < n; ++u) {
            int d = D.d_in(u);
            double share = p[u] / d;
            u64 mask = D.in[u];
            while (mask) {
                int v = __builtin_ctzll(mask);
                mask &= mask - 1;
                np[v] += share;
            }
        }
        for (int u = 0; u < n; ++u) p[u] = 0.5 * p[u] + 0.5 * np[u];
    }
    return p;
}

int main() {
    mt19937_64 rng(999);
    for (int dig = 0; dig <= 1; ++dig) {
        cout << "\n=== " << (dig ? "DIGONS" : "ORIENTED") << " SC Delta^+(D) <= 3 ===" << endl;
        double max_w1_sd = -1e9, max_w2_sd = -1e9, max_w3_sd = -1e9;
        double min_w1_m = 1e9, min_w2_m = 1e9, min_w3_m = 1e9;
        int best_min_sd = -100;
        for (int n : {6, 8, 10, 12, 14, 16, 20}) {
            for (int restart = 0; restart < 12; ++restart) {
                Digraph D(n);
                for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
                int mode = restart % 4;
                auto eval = [&](const Digraph& G) -> double {
                    auto po = stationary_out(G);
                    auto pi = stationary_in(G);
                    double s1 = 0, s2 = 0, s3 = 0;
                    int mn_sd = 100;
                    for (int v = 0; v < G.n; ++v) {
                        auto ci = clow_info(G, v);
                        int sd = ci.s_cnt - G.d_out(v);
                        mn_sd = min(mn_sd, sd);
                        s1 += (po[v] / G.d_out(v)) * sd;
                        s2 += po[v] * sd;
                        s3 += pi[v] * sd;
                    }
                    if (mode == 0) return s1;
                    if (mode == 1) return s2;
                    if (mode == 2) return s3;
                    return mn_sd * 10.0 + s1;
                };
                double cur = eval(D);
                for (int step = 0; step < 2500; ++step) {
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
                    if (!cand.strongly_connected()) continue;
                    double nc = eval(cand);
                    double temp = 0.5 * (1.0 - step / 2500.0) + 0.005;
                    if (nc >= cur || exp((nc - cur) / temp) > (rng() % 10000) / 10000.0) {
                        D = cand;
                        cur = nc;
                        auto po = stationary_out(D);
                        auto pi = stationary_in(D);
                        double s1 = 0, s2 = 0, s3 = 0, m1 = 0, m2 = 0, m3 = 0;
                        int mn_sd = 100;
                        for (int v = 0; v < n; ++v) {
                            auto ci = clow_info(D, v);
                            int sd = ci.s_cnt - D.d_out(v);
                            mn_sd = min(mn_sd, sd);
                            s1 += (po[v] / D.d_out(v)) * sd;
                            s2 += po[v] * sd;
                            s3 += pi[v] * sd;
                            m1 += (po[v] / D.d_out(v)) * ci.margin_t1;
                            m2 += po[v] * ci.margin_t1;
                            m3 += pi[v] * ci.margin_t1;
                        }
                        best_min_sd = max(best_min_sd, mn_sd);
                        max_w1_sd = max(max_w1_sd, s1);
                        max_w2_sd = max(max_w2_sd, s2);
                        max_w3_sd = max(max_w3_sd, s3);
                        min_w1_m = min(min_w1_m, m1);
                        min_w2_m = min(min_w2_m, m2);
                        min_w3_m = min(min_w3_m, m3);
                    }
                }
            }
        }
        cout << "  best_min_sd = " << best_min_sd << endl;
        cout << "  max sum (pi_out/d+) * (|S|-d+) = " << max_w1_sd << " | min sum (pi_out/d+) * m = " << min_w1_m << endl;
        cout << "  max sum (pi_out)    * (|S|-d+) = " << max_w2_sd << " | min sum (pi_out)    * m = " << min_w2_m << endl;
        cout << "  max sum (pi_in)     * (|S|-d+) = " << max_w3_sd << " | min sum (pi_in)     * m = " << min_w3_m << endl;
    }
    return 0;
}
