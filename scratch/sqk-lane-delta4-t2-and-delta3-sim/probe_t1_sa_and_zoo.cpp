#include <iostream>
#include <vector>
#include <algorithm>
#include <random>
#include <cmath>
#include <cassert>
#include <string>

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
    uint64_t not_NX = ((1ULL << n) - 1) & ~NX;
    uint64_t S = 0;
    uint64_t U = NX;
    uint64_t NpS = 0;
    uint64_t rem = not_NX;
    while (rem) {
        int s = __builtin_ctzll(rem);
        rem &= rem - 1;
        if ((D.in[s] & ~NX) == 0) {
            S |= (1ULL << s);
            U |= (1ULL << s) | D.out[s];
            NpS |= D.out[s];
        }
    }
    int S_sz = __builtin_popcountll(S);
    int U_sz = __builtin_popcountll(U);
    int a;
    if (is_arc) {
        a = ((X_mask & ~NpS) == 0) ? 0 : 1;
    } else {
        a = __builtin_popcountll(X_mask & ~NpS);
    }
    return U_sz - 2 * (S_sz + a);
}

struct EvalRes {
    int best, best_t1, best_t2_is, best_t2_arc;
    double smooth; // best + 0.001 * count_at_best
};

EvalRes eval_all_t2(const Digraph& D) {
    int n = D.n;
    int b1 = -1e9, bis = -1e9, barc = -1e9;
    int cnt_pos = 0, cnt_zero = 0;
    for (int v = 0; v < n; ++v) {
        int m = eval_seed_mask(D, 1ULL << v, false);
        if (m > b1) b1 = m;
        if (m > 0) cnt_pos++;
        else if (m == 0) cnt_zero++;
    }
    for (int u = 0; u < n; ++u) {
        uint64_t out_u = D.out[u];
        while (out_u) {
            int v = __builtin_ctzll(out_u);
            out_u &= out_u - 1;
            int m = eval_seed_mask(D, (1ULL << u) | (1ULL << v), true);
            if (m > barc) barc = m;
            if (m > 0) cnt_pos++;
            else if (m == 0) cnt_zero++;
        }
        uint64_t non_adj = (((1ULL << n) - 1) & ~(D.out[u] | D.in[u] | ((1ULL << (u + 1)) - 1)));
        while (non_adj) {
            int v = __builtin_ctzll(non_adj);
            non_adj &= non_adj - 1;
            int m = eval_seed_mask(D, (1ULL << u) | (1ULL << v), false);
            if (m > bis) bis = m;
            if (m > 0) cnt_pos++;
            else if (m == 0) cnt_zero++;
        }
    }
    int best = max({b1, bis, barc});
    double smooth = best + 1e-4 * cnt_pos + 1e-6 * cnt_zero;
    return {best, b1, bis, barc, smooth};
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

// Circulant C_H(S) + m private leaves per hub (routed to (h + shift) % H)
Digraph make_circ_leaves(int H, const vector<int>& S, int m, int shift) {
    int n = H * (1 + m);
    Digraph D(n);
    for (int h = 0; h < H; ++h) {
        for (int d : S) D.add_arc(h, (h + d) % H);
        for (int b = 0; b < m; ++b) {
            int lf = H + h * m + b;
            D.add_arc(h, lf);
            D.add_arc(lf, (h + shift) % H);
        }
    }
    return D;
}

int main() {
    cout << "=== 1. Structured Delta^-<=4 Zoo ===\n";
    int min_zoo = 1e9;
    string min_zoo_name;
    // C_k[I_2] + 2partner for k=3..10
    for (int k = 3; k <= 10; ++k) {
        auto D = make_ck_is_partner(k, 2, 2);
        auto R = eval_all_t2(D);
        cout << "C" << k << "[I2]+2p (n=" << D.n << "): t1=" << R.best_t1
             << " is=" << R.best_t2_is << " arc=" << R.best_t2_arc << " => BEST=" << R.best << "\n";
        if (R.best < min_zoo) { min_zoo = R.best; min_zoo_name = "C" + to_string(k) + "[I2]+2p"; }
    }
    // Circulants + leaves with |S| + m <= 4
    vector<pair<int, vector<int>>> bases = {
        {5, {1, 2}},       // T5 (d-=2)
        {7, {1, 2}},       // C7(1,2) (d-=2)
        {7, {1, 2, 4}},    // Paley7 (d-=3)
        {8, {1, 2}},       // C8(1,2)
        {9, {1, 2}},
        {9, {1, 2, 4}},
        {10, {1, 2}},
        {11, {1, 2, 3}},
        {12, {1, 2}},
        {13, {1, 2, 4}},
        {15, {1, 2, 4}}
    };
    for (auto& [H, S] : bases) {
        int max_m = 4 - (int)S.size();
        for (int m = 0; m <= max_m; ++m) {
            if (H * (1 + m) > 60) continue;
            for (int sh = 1; sh < H; ++sh) {
                // Ensure no digon with h -> (h+sh)
                bool dig = false;
                for (int d : S) if (d == sh) dig = true; // h->lf->h+sh doesn't create digon with h->h+sh!
                (void)dig;
                auto D = make_circ_leaves(H, S, m, sh);
                auto R = eval_all_t2(D);
                if (R.best < min_zoo) {
                    min_zoo = R.best;
                    min_zoo_name = "Circ(" + to_string(H) + ",|S|=" + to_string(S.size()) + ",m=" + to_string(m) + ",sh=" + to_string(sh) + ")";
                }
                if (R.best <= 0) {
                    cout << "HIT <=0: Circ(" << H << ",|S|=" << S.size() << ",m=" << m << ",sh=" << sh
                         << ") n=" << D.n << ": t1=" << R.best_t1 << " is=" << R.best_t2_is
                         << " arc=" << R.best_t2_arc << " BEST=" << R.best << "\n";
                }
            }
        }
    }
    cout << "Zoo min BEST = " << min_zoo << " at " << min_zoo_name << "\n\n";

    cout << "=== 2. Seeded + Random SA on oriented sink-free Delta^-<=4 (n=20..36) ===\n";
    mt19937 rng(12345);
    int global_min = 1e9;
    long long total_evals = 0;
    vector<int> ns = {18, 24, 28, 30, 32, 36};
    for (int n : ns) {
        int best_n = 1e9;
        int restarts = (n <= 24) ? 20 : 10;
        int steps = (n <= 24) ? 4000 : 2500;
        for (int rep = 0; rep < restarts; ++rep) {
            Digraph D(n);
            if (rep % 3 == 0 && n == 18) D = make_ck_is_partner(3, 2, 2);
            else if (rep % 3 == 0 && n == 24) D = make_ck_is_partner(4, 2, 2);
            else if (rep % 3 == 0 && n == 30) D = make_ck_is_partner(5, 2, 2);
            else if (rep % 3 == 0 && n == 36) D = make_ck_is_partner(6, 2, 2);
            else {
                // Random oriented sink-free source-free Delta^-<=4
                for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
                for (int e = 0; e < 3 * n; ++e) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v || D.has_arc(u, v) || D.has_arc(v, u)) continue;
                    if (__builtin_popcountll(D.in[v]) >= 4) continue;
                    D.add_arc(u, v);
                }
            }
            auto cur = eval_all_t2(D);
            total_evals++;
            if (cur.best < best_n) best_n = cur.best;
            double temp = 0.5;
            for (int st = 0; st < steps; ++st) {
                temp *= 0.999;
                // Propose move: add arc, remove arc, or rewire arc (preserving ori, sf, sink-free, Delta^-<=4)
                int mv = rng() % 3;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                Digraph cand = D;
                bool changed = false;
                if (mv == 0) { // add
                    if (!cand.has_arc(u, v) && !cand.has_arc(v, u) && __builtin_popcountll(cand.in[v]) < 4) {
                        cand.add_arc(u, v); changed = true;
                    }
                } else if (mv == 1) { // remove
                    if (cand.has_arc(u, v) && __builtin_popcountll(cand.out[u]) > 1 && __builtin_popcountll(cand.in[v]) > 1) {
                        cand.rem_arc(u, v); changed = true;
                    }
                } else { // rewire u->v to u->w
                    if (cand.has_arc(u, v) && __builtin_popcountll(cand.in[v]) > 1) {
                        int w = rng() % n;
                        if (w != u && w != v && !cand.has_arc(u, w) && !cand.has_arc(w, u) && __builtin_popcountll(cand.in[w]) < 4) {
                            cand.rem_arc(u, v);
                            cand.add_arc(u, w);
                            changed = true;
                        }
                    }
                }
                if (!changed) continue;
                auto nxt = eval_all_t2(cand);
                total_evals++;
                double diff = nxt.smooth - cur.smooth;
                if (diff <= 0 || exp(-diff / max(temp, 1e-4)) > (double)rng() / rng.max()) {
                    D = cand;
                    cur = nxt;
                    if (cur.best < best_n) {
                        best_n = cur.best;
                        if (best_n <= 0) {
                            cout << "SA HIT <=0 at n=" << n << ": t1=" << cur.best_t1
                                 << " is=" << cur.best_t2_is << " arc=" << cur.best_t2_arc
                                 << " BEST=" << cur.best << "\n";
                        }
                    }
                }
            }
        }
        cout << "n=" << n << ": min BEST = " << best_n << "\n";
        global_min = min(global_min, best_n);
    }
    cout << "Total SA evals = " << total_evals << ", global min BEST = " << global_min << "\n";
    return 0;
}
