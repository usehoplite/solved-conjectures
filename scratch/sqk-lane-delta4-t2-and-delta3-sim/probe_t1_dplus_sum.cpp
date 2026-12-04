#include <iostream>
#include <vector>
#include <algorithm>
#include <random>
#include <cmath>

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

long long eval_wsum(const Digraph& D, int mode) {
    // mode 0: sum d+(v) * (|S(v)| - d+(v) - |E(v)|)
    // mode 1: sum d+(v) * (1 - 2*a1(v) - margin_1(v)) = sum d+(v) * (|S(v)| - d+(v) - |E(v)|) [same!]
    // mode 2: sum d+(v) * (-margin_1(v) - 1)  [includes 2*(1-a1) penalty!]
    // mode 3: sum (d+(v)^2) * (-margin_1(v) - 1)
    int n = D.n;
    uint64_t full = (1ULL << n) - 1;
    long long tot = 0;
    for (int v = 0; v < n; ++v) {
        uint64_t NX = (1ULL << v) | D.out[v];
        uint64_t rem = full & ~NX, S = 0, NpS = 0;
        while (rem) {
            int s = __builtin_ctzll(rem); rem &= rem - 1;
            if ((D.in[s] & ~NX) == 0) { S |= (1ULL << s); NpS |= D.out[s]; }
        }
        int s_sz = __builtin_popcountll(S);
        int d_out = __builtin_popcountll(D.out[v]);
        int e_sz = __builtin_popcountll(NpS & ~NX);
        int a1 = ((NpS >> v) & 1ULL) ? 0 : 1;
        int m1 = d_out + 1 + e_sz - s_sz - 2 * a1;
        int term = (mode == 0) ? (s_sz - d_out - e_sz) : (-m1 - 1);
        long long w = (mode == 3) ? (long long)d_out * d_out : (long long)d_out;
        tot += w * term;
    }
    return tot;
}

int main() {
    mt19937 rng(20261204);
    for (int mode : {0, 2, 3}) {
        long long global_max = -1e18;
        int best_n = -1;
        for (int n : {8, 10, 12, 14, 16, 18, 24}) {
            for (int rep = 0; rep < 20; ++rep) {
                Digraph D(n);
                for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
                for (int e = 0; e < 3 * n; ++e) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v || D.has_arc(u, v) || D.has_arc(v, u) || __builtin_popcountll(D.in[v]) >= 4) continue;
                    D.add_arc(u, v);
                }
                long long cur = eval_wsum(D, mode);
                if (cur > global_max) { global_max = cur; best_n = n; }
                double temp = 5.0;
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
                    long long nxt = eval_wsum(cand, mode);
                    if (nxt >= cur || exp((nxt - cur) / max(temp, 1e-3)) > (double)rng() / rng.max()) {
                        D = cand; cur = nxt;
                        if (cur > global_max) { global_max = cur; best_n = n; }
                    }
                }
            }
        }
        cout << "mode " << mode << ": global_max = " << global_max << " (at n=" << best_n << ")\n";
    }
    return 0;
}
