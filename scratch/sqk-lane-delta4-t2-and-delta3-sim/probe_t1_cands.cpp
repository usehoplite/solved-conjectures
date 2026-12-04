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

inline int eval_seed_mask(const Digraph& D, uint64_t X_mask, bool is_arc) {
    int n = D.n;
    uint64_t NX = X_mask;
    uint64_t tmp = X_mask;
    while (tmp) {
        int x = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        NX |= D.out[x];
    }
    uint64_t rem = (((1ULL << n) - 1) & ~NX);
    uint64_t S = 0, U = NX, NpS = 0;
    while (rem) {
        int s = __builtin_ctzll(rem);
        rem &= rem - 1;
        if ((D.in[s] & ~NX) == 0) {
            S |= (1ULL << s);
            U |= (1ULL << s) | D.out[s];
            NpS |= D.out[s];
        }
    }
    int a = is_arc ? (((X_mask & ~NpS) == 0) ? 0 : 1) : __builtin_popcountll(X_mask & ~NpS);
    return __builtin_popcountll(U) - 2 * (__builtin_popcountll(S) + a);
}

Digraph make_ck_is_partner(int k, int s, int m) {
    int H = k * s;
    int n = H * (1 + m);
    Digraph D(n);
    for (int i = 0; i < k; ++i) {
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
    }
    return D;
}

// Check if we can break Cand 1B: max(t1, lh-arc) < 0, or Cand 1A: max(t1, all-arc) < 0
int main() {
    mt19937 rng(20261204);
    for (int target_mode : {0, 1}) { // 0 = Cand 1B (t1 or d-(u)=1 arc), 1 = Cand 1A (t1 or any arc)
        int global_min = 1e9;
        Digraph best_D;
        for (int n : {18, 24, 30}) {
            for (int rep = 0; rep < 20; ++rep) {
                Digraph D(n);
                if (rep % 2 == 0) D = make_ck_is_partner(n / 6, 2, 2);
                else {
                    for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
                    for (int e = 0; e < 3 * n; ++e) {
                        int u = rng() % n, v = rng() % n;
                        if (u == v || D.has_arc(u, v) || D.has_arc(v, u) || __builtin_popcountll(D.in[v]) >= 4) continue;
                        D.add_arc(u, v);
                    }
                }
                auto score = [&](const Digraph& G) {
                    int b = -1e9, c0 = 0, cp = 0;
                    for (int v = 0; v < G.n; ++v) {
                        int m = eval_seed_mask(G, 1ULL << v, false);
                        b = max(b, m);
                        if (m > 0) cp++; else if (m == 0) c0++;
                    }
                    for (int u = 0; u < G.n; ++u) {
                        if (target_mode == 0 && __builtin_popcountll(G.in[u]) != 1) continue;
                        uint64_t o = G.out[u];
                        while (o) {
                            int v = __builtin_ctzll(o); o &= o - 1;
                            int m = eval_seed_mask(G, (1ULL << u) | (1ULL << v), true);
                            b = max(b, m);
                            if (m > 0) cp++; else if (m == 0) c0++;
                        }
                    }
                    return pair<int, double>{b, b + 1e-3 * cp + 1e-5 * c0};
                };
                auto cur = score(D);
                if (cur.first < global_min) { global_min = cur.first; best_D = D; }
                double temp = 0.4;
                for (int st = 0; st < 2500; ++st) {
                    temp *= 0.9985;
                    int mv = rng() % 3;
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    Digraph cand = D;
                    bool ch = false;
                    if (mv == 0 && !cand.has_arc(u, v) && !cand.has_arc(v, u) && __builtin_popcountll(cand.in[v]) < 4) {
                        cand.add_arc(u, v); ch = true;
                    } else if (mv == 1 && cand.has_arc(u, v) && __builtin_popcountll(cand.out[u]) > 1 && __builtin_popcountll(cand.in[v]) > 1) {
                        cand.rem_arc(u, v); ch = true;
                    } else if (mv == 2 && cand.has_arc(u, v) && __builtin_popcountll(cand.in[v]) > 1) {
                        int w = rng() % n;
                        if (w != u && w != v && !cand.has_arc(u, w) && !cand.has_arc(w, u) && __builtin_popcountll(cand.in[w]) < 4) {
                            cand.rem_arc(u, v); cand.add_arc(u, w); ch = true;
                        }
                    }
                    if (!ch) continue;
                    auto nxt = score(cand);
                    if (nxt.second <= cur.second || exp(-(nxt.second - cur.second) / max(temp, 1e-4)) > (double)rng() / rng.max()) {
                        D = cand; cur = nxt;
                        if (cur.first < global_min) { global_min = cur.first; best_D = D; }
                    }
                }
            }
        }
        cout << (target_mode == 0 ? "Cand 1B (t1 or d-(u)=1 arc)" : "Cand 1A (t1 or any arc)")
             << ": global_min = " << global_min << " (at n=" << best_D.n << ")\n";
    }
    return 0;
}
