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

void inspect_sums(const string& name, const Digraph& D) {
    int n = D.n;
    int sum_t1 = 0, best_t1 = -1e9;
    for (int v = 0; v < n; ++v) {
        int m = eval_seed_mask(D, 1ULL << v, false);
        sum_t1 += m;
        best_t1 = max(best_t1, m);
    }
    int sum_arc = 0, cnt_arc = 0, best_arc = -1e9;
    int sum_hh = 0, cnt_hh = 0, best_hh = -1e9; // d-(v) >= 2
    int sum_hl = 0, cnt_hl = 0, best_hl = -1e9; // d-(v) == 1
    int sum_lh = 0, cnt_lh = 0, best_lh = -1e9; // d-(u) == 1
    for (int u = 0; u < n; ++u) {
        int du_in = __builtin_popcountll(D.in[u]);
        for (int v = 0; v < n; ++v) {
            if (!D.has_arc(u, v)) continue;
            int dv_in = __builtin_popcountll(D.in[v]);
            int m = eval_seed_mask(D, (1ULL << u) | (1ULL << v), true);
            sum_arc += m; cnt_arc++; best_arc = max(best_arc, m);
            if (du_in >= 2 && dv_in >= 2) { sum_hh += m; cnt_hh++; best_hh = max(best_hh, m); }
            if (dv_in == 1) { sum_hl += m; cnt_hl++; best_hl = max(best_hl, m); }
            if (du_in == 1) { sum_lh += m; cnt_lh++; best_lh = max(best_lh, m); }
        }
    }
    cout << name << " (n=" << n << "): "
         << "t1[best=" << best_t1 << ",sum=" << sum_t1 << "] "
         << "arc[best=" << best_arc << ",sum=" << sum_arc << "/" << cnt_arc << "] "
         << "hh[best=" << best_hh << ",sum=" << sum_hh << "/" << cnt_hh << "] "
         << "hl[best=" << best_hl << ",sum=" << sum_hl << "/" << cnt_hl << "] "
         << "lh[best=" << best_lh << ",sum=" << sum_lh << "/" << cnt_lh << "]\n";
}

int main() {
    inspect_sums("C3[I2]+2p", make_ck_is_partner(3, 2, 2));
    inspect_sums("C4[I2]+2p", make_ck_is_partner(4, 2, 2));
    inspect_sums("C5[I2]+2p", make_ck_is_partner(5, 2, 2));
    inspect_sums("C4[I3]+2p (D-=5)", make_ck_is_partner(4, 3, 2));

    // SA specifically trying to break max(t1, t2_arc) >= 0 (WITHOUT 2-IS!) on n=18, 24, 30
    // AND also checking if sum_hh >= 0 or sum_arc >= 0 can be broken!
    mt19937 rng(999);
    int min_t1_arc = 1e9;
    int min_sum_hh = 1e9;
    int min_sum_arc = 1e9;
    for (int n : {18, 24, 30}) {
        for (int rep = 0; rep < 15; ++rep) {
            Digraph D(n);
            if (n == 18) D = make_ck_is_partner(3, 2, 2);
            else if (n == 24) D = make_ck_is_partner(4, 2, 2);
            else D = make_ck_is_partner(5, 2, 2);
            auto score = [&](const Digraph& G) {
                int b = -1e9, cpos = 0;
                for (int v = 0; v < G.n; ++v) {
                    int m = eval_seed_mask(G, 1ULL << v, false);
                    b = max(b, m); if (m > 0) cpos++;
                }
                for (int u = 0; u < G.n; ++u) {
                    uint64_t o = G.out[u];
                    while (o) {
                        int v = __builtin_ctzll(o); o &= o - 1;
                        int m = eval_seed_mask(G, (1ULL << u) | (1ULL << v), true);
                        b = max(b, m); if (m > 0) cpos++;
                    }
                }
                return pair<int, double>{b, b + 1e-4 * cpos};
            };
            auto cur = score(D);
            double temp = 0.5;
            for (int st = 0; st < 3000; ++st) {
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
                auto nxt = score(cand);
                if (nxt.second <= cur.second || exp(-(nxt.second - cur.second) / max(temp, 1e-4)) > (double)rng() / rng.max()) {
                    D = cand; cur = nxt;
                    if (cur.first < min_t1_arc) min_t1_arc = cur.first;
                }
            }
            int sa = 0, shh = 0;
            for (int u = 0; u < n; ++u)
                for (int v = 0; v < n; ++v) if (D.has_arc(u, v)) {
                    int m = eval_seed_mask(D, (1ULL << u) | (1ULL << v), true);
                    sa += m;
                    if (__builtin_popcountll(D.in[u]) >= 2 && __builtin_popcountll(D.in[v]) >= 2) shh += m;
                }
            min_sum_arc = min(min_sum_arc, sa);
            min_sum_hh = min(min_sum_hh, shh);
        }
    }
    cout << "SA targeting max(t1, t2_arc) (no 2-IS): min max(t1, t2_arc) = " << min_t1_arc
         << ", min sum_arc = " << min_sum_arc << ", min sum_hh = " << min_sum_hh << "\n";
    return 0;
}
