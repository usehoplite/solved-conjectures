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

int eval_excess_sum(const Digraph& D, int& min_m1, int& max_m1) {
    int n = D.n;
    int tot = 0;
    min_m1 = 1e9; max_m1 = -1e9;
    uint64_t full = (1ULL << n) - 1;
    for (int v = 0; v < n; ++v) {
        uint64_t NX = (1ULL << v) | D.out[v];
        uint64_t rem = full & ~NX;
        uint64_t S = 0, NpS = 0;
        while (rem) {
            int s = __builtin_ctzll(rem); rem &= rem - 1;
            if ((D.in[s] & ~NX) == 0) {
                S |= (1ULL << s);
                NpS |= D.out[s];
            }
        }
        int s_sz = __builtin_popcountll(S);
        int d_out = __builtin_popcountll(D.out[v]);
        int e_sz = __builtin_popcountll(NpS & ~NX);
        int a1 = ((NpS >> v) & 1ULL) ? 0 : 1;
        int m1 = d_out + 1 + e_sz - s_sz - 2 * a1;
        min_m1 = min(min_m1, m1);
        max_m1 = max(max_m1, m1);
        tot += (s_sz - d_out - e_sz);
    }
    return tot;
}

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
    mt19937 rng(77777);
    int best_tot = -1e9;
    int best_tot_when_t1_neg = -1e9;
    Digraph best_D;
    for (int n : {12, 15, 18, 24, 30}) {
        int max_n = -1e9;
        for (int rep = 0; rep < 30; ++rep) {
            Digraph D(n);
            if (rep % 3 == 0 && n % 6 == 0 && n >= 18) D = make_ck_is_partner(n / 6, 2, 2);
            else {
                for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
                for (int e = 0; e < 3 * n; ++e) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v || D.has_arc(u, v) || D.has_arc(v, u) || __builtin_popcountll(D.in[v]) >= 4) continue;
                    D.add_arc(u, v);
                }
            }
            int mn, mx;
            int cur = eval_excess_sum(D, mn, mx);
            double temp = 2.0;
            for (int st = 0; st < 4000; ++st) {
                temp *= 0.999;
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
                int nmn, nmx;
                int nxt = eval_excess_sum(cand, nmn, nmx);
                if (nxt >= cur || exp((nxt - cur) / max(temp, 1e-3)) > (double)rng() / rng.max()) {
                    D = cand; cur = nxt; mn = nmn; mx = nmx;
                    if (cur > max_n) max_n = cur;
                    if (cur > best_tot) { best_tot = cur; best_D = D; }
                    if (mx <= -1 && cur > best_tot_when_t1_neg) best_tot_when_t1_neg = cur;
                }
            }
        }
        cout << "n=" << n << ": max sum(|S|-d+-|E|) = " << max_n << "\n";
    }
    cout << "Overall max sum(|S|-d+-|E|) = " << best_tot
         << ", max when max_m1 <= -1: " << best_tot_when_t1_neg << "\n";
    return 0;
}
