#include <iostream>
#include <vector>
#include <algorithm>
#include <random>
#include <cmath>
#include <iomanip>

using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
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
};

Digraph make_ck_is_partner(int k, int s, int m) {
    int H = k * s;
    int n = H * (1 + m);
    Digraph D(n);
    for (int i = 0; i < k; ++i)
        for (int j = 0; j < s; ++j) {
            int h = i * s + j;
            int ni = (i + 1) % k;
            for (int j2 = 0; j2 < s; ++j2) D.add_arc(h, ni * s + j2);
            int partner = i * s + ((j + 1) % s);
            for (int b = 0; b < m; ++b) {
                int lf = H + h * m + b;
                D.add_arc(h, lf);
                D.add_arc(lf, partner);
            }
        }
    return D;
}

int main() {
    // Test: on oriented sink-free Delta^-<=4 digraphs with max_v margin_1(v) <= -1,
    // can ANY vertex have margin_1(v) <= -2? Or can we find ANY t1<0 digraph that is NOT C_k[I_2]+2p?
    mt19937 rng(1337);
    int t1_neg_found = 0;
    int min_m1_in_t1neg = 1e9;
    int max_sum_excess_in_t1neg = -1e9;
    int min_lh_in_t1neg = 1e9;
    int min_arc_in_t1neg = 1e9;

    auto eval_all = [&](const Digraph& D, int& max_m1, int& min_m1, int& sum_ex, int& max_lh, int& max_arc) {
        int n = D.n;
        uint64_t full = (1ULL << n) - 1;
        max_m1 = -1e9; min_m1 = 1e9; sum_ex = 0; max_lh = -1e9; max_arc = -1e9;
        for (int v = 0; v < n; ++v) {
            uint64_t NX = (1ULL << v) | D.out[v];
            uint64_t rem = full & ~NX, S = 0, NpS = 0;
            while (rem) {
                int s = __builtin_ctzll(rem); rem &= rem - 1;
                if ((D.in[s] & ~NX) == 0) { S |= (1ULL << s); NpS |= D.out[s]; }
            }
            int s_sz = __builtin_popcountll(S), d_out = __builtin_popcountll(D.out[v]);
            int e_sz = __builtin_popcountll(NpS & ~NX);
            int a1 = ((NpS >> v) & 1ULL) ? 0 : 1;
            int m1 = d_out + 1 + e_sz - s_sz - 2 * a1;
            max_m1 = max(max_m1, m1); min_m1 = min(min_m1, m1);
            sum_ex += (s_sz - d_out - e_sz);
        }
        if (max_m1 <= -1) {
            for (int u = 0; u < n; ++u) {
                uint64_t o = D.out[u];
                while (o) {
                    int v = __builtin_ctzll(o); o &= o - 1;
                    uint64_t X = (1ULL << u) | (1ULL << v);
                    uint64_t NX = X | D.out[u] | D.out[v];
                    uint64_t rem = full & ~NX, S = 0, NpS = 0;
                    while (rem) {
                        int s = __builtin_ctzll(rem); rem &= rem - 1;
                        if ((D.in[s] & ~NX) == 0) { S |= (1ULL << s); NpS |= D.out[s]; }
                    }
                    int a = ((X & ~NpS) == 0) ? 0 : 1;
                    int m = __builtin_popcountll(NX | S | NpS) - 2 * (__builtin_popcountll(S) + a);
                    max_arc = max(max_arc, m);
                    if (__builtin_popcountll(D.in[u]) == 1) max_lh = max(max_lh, m);
                }
            }
        }
    };

    // SA targeting max_m1 <= -1 AND minimizing max_lh (or maximizing sum_ex)!
    for (int n : {15, 16, 17, 18, 20, 21, 24}) {
        for (int rep = 0; rep < 25; ++rep) {
            Digraph D(n);
            if (rep % 3 == 0 && (n == 18 || n == 24)) D = make_ck_is_partner(n / 6, 2, 2);
            else {
                for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
                for (int e = 0; e < 3 * n; ++e) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v || D.has_arc(u, v) || D.has_arc(v, u) || __builtin_popcountll(D.in[v]) >= 4) continue;
                    D.add_arc(u, v);
                }
            }
            auto score = [&](const Digraph& G) {
                int mx, mn, sx, mlh, marc;
                eval_all(G, mx, mn, sx, mlh, marc);
                // Minimize mx, then minimize mn (try to get m1 <= -2 while mx <= -1!)
                return mx * 100.0 + mn * 1.0 - sx * 0.1;
            };
            double cur = score(D);
            double temp = 2.0;
            for (int st = 0; st < 2000; ++st) {
                temp *= 0.998;
                int mv = rng() % 3, u = rng() % n, v = rng() % n;
                if (u == v) continue;
                Digraph cand = D; bool ch = false;
                if (mv == 0 && !cand.has_arc(u, v) && !cand.has_arc(v, u) && __builtin_popcountll(cand.in[v]) < 4) { cand.add_arc(u, v); ch = true; }
                else if (mv == 1 && cand.has_arc(u, v) && __builtin_popcountll(cand.out[u]) > 1 && __builtin_popcountll(cand.in[v]) > 1) { cand.rem_arc(u, v); ch = true; }
                else if (mv == 2 && cand.has_arc(u, v) && __builtin_popcountll(cand.in[v]) > 1) {
                    int w = rng() % n;
                    if (w != u && w != v && !cand.has_arc(u, w) && !cand.has_arc(w, u) && __builtin_popcountll(cand.in[w]) < 4) {
                        cand.rem_arc(u, v); cand.add_arc(u, w); ch = true;
                    }
                }
                if (!ch) continue;
                double nxt = score(cand);
                if (nxt <= cur || exp(-(nxt - cur) / max(temp, 1e-3)) > (double)rng() / rng.max()) {
                    D = cand; cur = nxt;
                    int mx, mn, sx, mlh, marc;
                    eval_all(D, mx, mn, sx, mlh, marc);
                    if (mx <= -1) {
                        t1_neg_found++;
                        min_m1_in_t1neg = min(min_m1_in_t1neg, mn);
                        max_sum_excess_in_t1neg = max(max_sum_excess_in_t1neg, sx);
                        min_lh_in_t1neg = min(min_lh_in_t1neg, mlh);
                        min_arc_in_t1neg = min(min_arc_in_t1neg, marc);
                    }
                }
            }
        }
    }
    cout << "t1_neg_found=" << t1_neg_found
         << ", min_m1_in_t1neg=" << min_m1_in_t1neg
         << ", max_sum_excess_in_t1neg=" << max_sum_excess_in_t1neg
         << ", min_lh_in_t1neg=" << min_lh_in_t1neg
         << ", min_arc_in_t1neg=" << min_arc_in_t1neg << "\n";
    return 0;
}
