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
    int max_out() const { int m = 0; for (int i = 0; i < n; ++i) m = max(m, d_out(i)); return m; }
    bool strongly_connected() const {
        u64 vis = 1ULL, q = 1ULL;
        while (q) {
            int u = __builtin_ctzll(q); q &= q - 1;
            u64 nxt = out[u] & ~vis; vis |= nxt; q |= nxt;
        }
        if (vis != ((1ULL << n) - 1)) return false;
        vis = 1ULL; q = 1ULL;
        while (q) {
            int u = __builtin_ctzll(q); q &= q - 1;
            u64 nxt = in[u] & ~vis; vis |= nxt; q |= nxt;
        }
        return vis == ((1ULL << n) - 1);
    }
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

vector<double> stationary_out(const Digraph& D) {
    int n = D.n;
    vector<double> p(n, 1.0 / n), np(n, 0.0);
    for (int it = 0; it < 150; ++it) {
        fill(np.begin(), np.end(), 0.0);
        for (int u = 0; u < n; ++u) {
            int d = D.d_out(u);
            double share = p[u] / d;
            u64 mask = D.out[u];
            while (mask) {
                int v = __builtin_ctzll(mask); mask &= mask - 1;
                np[v] += share;
            }
        }
        for (int u = 0; u < n; ++u) p[u] = 0.5 * p[u] + 0.5 * np[u];
    }
    return p;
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
    mt19937_64 rng(314159);

    // 1. Direct SA minimization of sum (pi_out/d+) * m and sum (pi_out) * m on ORIENTED SC Delta^+ <= 3
    cout << "=== 1: Direct SA minimization of stationary-weighted margin on ORIENTED SC Delta^+ <= 3 ===" << endl;
    double min_m1 = 1e9, min_m2 = 1e9;
    Digraph best_m1_D, best_m2_D;
    vector<Digraph> tight_ori_d3;
    for (int n : {6, 7, 8, 9, 10, 12, 14}) {
        for (int restart = 0; restart < 15; ++restart) {
            Digraph D(n);
            for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
            int mode = restart % 3; // 0: min m1, 1: min m2, 2: find tight max_m == 0 with max_out == 3
            auto eval = [&](const Digraph& G) -> double {
                auto po = stationary_out(G);
                double m1 = 0, m2 = 0;
                int mx = -100, s = 0;
                for (int v = 0; v < G.n; ++v) {
                    int m = clow_info(G, v).margin_t1;
                    mx = max(mx, m); s += m;
                    m1 += (po[v] / G.d_out(v)) * m;
                    m2 += po[v] * m;
                }
                if (mode == 0) return m1;
                if (mode == 1) return m2;
                return mx * 100.0 + s * 0.5 - (G.max_out() == 3 ? 20.0 : 0.0);
            };
            double cur = eval(D);
            for (int step = 0; step < 3000; ++step) {
                Digraph cand = D;
                int op = rng() % 3;
                if (op == 0) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v || cand.has_arc(u, v) || cand.has_arc(v, u) || cand.d_out(u) >= 3) continue;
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
                    if (v_new == u || cand.has_arc(u, v_new) || cand.has_arc(v_new, u) || cand.d_in(v_old) <= 1) continue;
                    cand.rem_arc(u, v_old);
                    cand.add_arc(u, v_new);
                }
                if (!cand.strongly_connected()) continue;
                double nc = eval(cand);
                double temp = (mode == 2 ? 5.0 : 0.5) * (1.0 - step / 3000.0) + 0.005;
                if (nc <= cur || exp((cur - nc) / temp) > (rng() % 10000) / 10000.0) {
                    D = cand; cur = nc;
                    auto po = stationary_out(D);
                    double m1 = 0, m2 = 0;
                    int mx = -100;
                    for (int v = 0; v < n; ++v) {
                        int m = clow_info(D, v).margin_t1;
                        mx = max(mx, m);
                        m1 += (po[v] / D.d_out(v)) * m;
                        m2 += po[v] * m;
                    }
                    if (m1 < min_m1) { min_m1 = m1; best_m1_D = D; }
                    if (m2 < min_m2) { min_m2 = m2; best_m2_D = D; }
                    if (mx == 0 && D.max_out() == 3 && tight_ori_d3.size() < 4) {
                        bool dup = false;
                        for (auto& g : tight_ori_d3) if (g.n == D.n) dup = true;
                        if (!dup) tight_ori_d3.push_back(D);
                    }
                }
            }
        }
    }
    cout << "ORIENTED SC: min sum (pi_out/d+)*m = " << min_m1 << " (n=" << best_m1_D.n << ")" << endl;
    cout << "ORIENTED SC: min sum (pi_out)*m    = " << min_m2 << " (n=" << best_m2_D.n << ")" << endl;
    if (min_m1 < -1e-6) print_graph(best_m1_D, "Neg pi_out/d+ * m (oriented)");
    cout << "Found " << tight_ori_d3.size() << " non-cycle (max_out=3) tight oriented SC witnesses:" << endl;
    for (size_t i = 0; i < tight_ori_d3.size(); ++i) {
        print_graph(tight_ori_d3[i], "Tight Oriented SC max_out=3 #" + to_string(i));
    }

    // 2. Check Clow's STRICT Conjecture 5.1 (|E(v)| >= |S(v)| + 1) on oriented Delta^+ <= 3 (b_max = 0 and b_max = 1)
    cout << "\n=== 2: SA on Clow STRICT Conj 5.1 (|E(v)| >= |S(v)| + 1) for oriented Delta^+ <= 3 (b_max = 1) ===" << endl;
    int min_strict_b1 = 100, min_t1_b1 = 100;
    Digraph best_b1_D;
    for (int nw : {5, 6, 7, 8, 9, 10}) {
        for (int nz : {1, 2, 3}) {
            int n = nw + nz;
            for (int restart = 0; restart < 12; ++restart) {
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
                    int mxs = -100, s = 0;
                    for (int v = 0; v < nw; ++v) {
                        auto ci = clow_info(G, v);
                        mxs = max(mxs, ci.margin_strict);
                        s += ci.margin_strict;
                    }
                    return mxs * 100.0 + s * 0.5;
                };
                double cur = eval(D);
                for (int step = 0; step < 3000; ++step) {
                    Digraph cand = D;
                    int op = rng() % 3;
                    if (op == 0) {
                        int u = rng() % nw, v = rng() % n;
                        if (u == v || cand.has_arc(u, v) || cand.has_arc(v, u) || cand.d_out(u) >= 3) continue;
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
                        if (v_new == u || cand.has_arc(u, v_new) || cand.has_arc(v_new, u)) continue;
                        cand.rem_arc(u, v_old);
                        cand.add_arc(u, v_new);
                    }
                    if (!valid(cand)) continue;
                    double nc = eval(cand);
                    double temp = 4.0 * (1.0 - step / 3000.0) + 0.05;
                    if (nc <= cur || exp((cur - nc) / temp) > (rng() % 10000) / 10000.0) {
                        D = cand; cur = nc;
                        int mxs = -100, mxt = -100;
                        for (int v = 0; v < nw; ++v) {
                            auto ci = clow_info(D, v);
                            mxs = max(mxs, ci.margin_strict);
                            mxt = max(mxt, ci.margin_t1);
                        }
                        if (mxs < min_strict_b1) { min_strict_b1 = mxs; best_b1_D = D; }
                        if (mxt < min_t1_b1) min_t1_b1 = mxt;
                    }
                }
            }
        }
    }
    cout << "b_max=1 oriented: min max_v(margin_strict) = " << min_strict_b1
         << ", min max_v(margin_t1) = " << min_t1_b1 << endl;
    if (best_b1_D.n > 0) print_graph(best_b1_D, "Tightest b_max=1 oriented");

    return 0;
}
