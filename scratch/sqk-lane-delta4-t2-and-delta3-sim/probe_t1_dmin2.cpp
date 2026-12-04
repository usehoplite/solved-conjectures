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

int best_t1(const Digraph& D) {
    int n = D.n, b = -1e9;
    uint64_t full = (1ULL << n) - 1;
    for (int v = 0; v < n; ++v) {
        uint64_t NX = (1ULL << v) | D.out[v];
        uint64_t rem = full & ~NX, S = 0, NpS = 0;
        while (rem) {
            int s = __builtin_ctzll(rem); rem &= rem - 1;
            if ((D.in[s] & ~NX) == 0) { S |= (1ULL << s); NpS |= D.out[s]; }
        }
        int a1 = ((NpS >> v) & 1ULL) ? 0 : 1;
        int m = __builtin_popcountll(NX | S | NpS) - 2 * (__builtin_popcountll(S) + a1);
        b = max(b, m);
    }
    return b;
}

int main() {
    mt19937 rng(2026);
    int global_min = 1e9;
    for (int n : {10, 12, 15, 18, 24}) {
        int min_n = 1e9;
        for (int rep = 0; rep < 30; ++rep) {
            Digraph D(n);
            // Start with C_n(1, 2) so delta^- >= 2, delta^+ >= 2, oriented!
            for (int i = 0; i < n; ++i) {
                D.add_arc(i, (i + 1) % n);
                D.add_arc(i, (i + 2) % n);
            }
            int cur = best_t1(D);
            min_n = min(min_n, cur);
            double temp = 1.0;
            for (int st = 0; st < 2000; ++st) {
                temp *= 0.998;
                int mv = rng() % 3, u = rng() % n, v = rng() % n;
                if (u == v) continue;
                Digraph cand = D; bool ch = false;
                if (mv == 0 && !cand.has_arc(u, v) && !cand.has_arc(v, u) && __builtin_popcountll(cand.in[v]) < 4) {
                    cand.add_arc(u, v); ch = true;
                } else if (mv == 1 && cand.has_arc(u, v) && __builtin_popcountll(cand.out[u]) > 1 && __builtin_popcountll(cand.in[v]) > 2) {
                    cand.rem_arc(u, v); ch = true;
                } else if (mv == 2 && cand.has_arc(u, v) && __builtin_popcountll(cand.in[v]) > 2) {
                    int w = rng() % n;
                    if (w != u && w != v && !cand.has_arc(u, w) && !cand.has_arc(w, u) && __builtin_popcountll(cand.in[w]) < 4) {
                        cand.rem_arc(u, v); cand.add_arc(u, w); ch = true;
                    }
                }
                if (!ch) continue;
                int nxt = best_t1(cand);
                if (nxt <= cur || exp(-(nxt - cur) / max(temp, 1e-3)) > (double)rng() / rng.max()) {
                    D = cand; cur = nxt;
                    min_n = min(min_n, cur);
                }
            }
        }
        cout << "delta^->=2, Delta^-<=4, n=" << n << ": min best_t1 = " << min_n << "\n";
        global_min = min(global_min, min_n);
    }
    cout << "Overall min best_t1 (delta^->=2) = " << global_min << "\n";
    return 0;
}
