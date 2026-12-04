#include <bits/stdc++.h>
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
    void del_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
    int d_out(int u) const { return __builtin_popcountll(out[u]); }
    int d_in(int u) const { return __builtin_popcountll(in[u]); }
    int max_dout() const { int m = 0; for (int i = 0; i < n; ++i) m = max(m, d_out(i)); return m; }
    int max_din() const { int m = 0; for (int i = 0; i < n; ++i) m = max(m, d_in(i)); return m; }
};

int eval_weak(const Digraph& D, int v) {
    uint64_t full = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1ULL);
    uint64_t J = full ^ ((1ULL << v) | D.out[v]);
    int sv = 0;
    for (uint64_t m = J; m; m &= m - 1) {
        int x = __builtin_ctzll(m);
        if ((D.in[x] & J) == 0) ++sv;
    }
    return sv - (D.d_out(v) + 2 + (D.n % 2 == 0 ? 1 : 0));
}

int eval_strong(const Digraph& D, int v) {
    uint64_t full = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1ULL);
    uint64_t J = full ^ ((1ULL << v) | D.out[v]);
    uint64_t Sv = 0;
    for (uint64_t m = J; m; m &= m - 1) {
        int x = __builtin_ctzll(m);
        if ((D.in[x] & J) == 0) Sv |= (1ULL << x);
    }
    uint64_t Jrem = J;
    int Q0 = 0, R0 = 0;
    while (true) {
        int best_s = -1, best_deg = 0;
        for (uint64_t m = Jrem; m; m &= m - 1) {
            int x = __builtin_ctzll(m);
            if ((D.in[x] & Jrem) == 0) {
                int deg = __builtin_popcountll(D.out[x] & Jrem);
                if (deg > best_deg) { best_deg = deg; best_s = x; }
            }
        }
        if (best_s == -1) break;
        ++Q0;
        uint64_t rem = (1ULL << best_s) | (D.out[best_s] & Jrem);
        R0 += __builtin_popcountll(rem);
        Jrem ^= rem;
    }
    int s_iso = 0, i_cov = 0;
    for (uint64_t m = Jrem; m; m &= m - 1) {
        int x = __builtin_ctzll(m);
        if ((D.in[x] & Jrem) == 0 && (D.out[x] & Jrem) == 0) {
            if ((Sv >> x) & 1ULL) ++s_iso;
            else ++i_cov;
        }
    }
    return s_iso - (D.d_out(v) + 2 + (R0 - 2 * Q0) + i_cov + (D.n % 2 == 0 ? 1 : 0));
}

void run_sa(const string& label, int n, int Dmin_max, bool oriented, bool strong_mode, int restarts, int steps) {
    mt19937 rng(999 + n * 73 + Dmin_max * 19 + oriented * 11 + strong_mode * 5);
    int global_best = 1e9;
    Digraph best_D(n);
    auto energy = [&](const Digraph& D) -> int {
        int pen = 0;
        for (int v = 0; v < n; ++v) {
            int din = D.d_in(v), dout = D.d_out(v);
            if (din == 0) pen += 100;
            if (dout == 0) pen += 100;
            if (Dmin_max > 0 && din > Dmin_max) pen += 50 * (din - Dmin_max);
        }
        if (pen > 0) return 10000 + pen;
        int e = 0;
        for (int v = 0; v < n; ++v) {
            int d = strong_mode ? eval_strong(D, v) : eval_weak(D, v);
            if (d < 0) e += (-d) * 10;
        }
        return e;
    };
    for (int r = 0; r < restarts; ++r) {
        Digraph D(n);
        for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
        for (int t = 0; t < n * 2; ++t) {
            int u = rng() % n, v = rng() % n;
            if (u != v && (!oriented || !D.has_arc(v, u))) {
                if (Dmin_max == 0 || D.d_in(v) < Dmin_max) D.add_arc(u, v);
            }
        }
        int cur = energy(D);
        if (cur < global_best) { global_best = cur; best_D = D; }
        for (int s = 0; s < steps && cur > 0; ++s) {
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            bool had = D.has_arc(u, v), rev = D.has_arc(v, u);
            int mv = (oriented && !had && rev) ? 1 : 0;
            if (mv == 0) { if (had) D.del_arc(u, v); else D.add_arc(u, v); }
            else { D.del_arc(v, u); D.add_arc(u, v); }
            int nxt = energy(D);
            double T = 3.5 * pow(0.005, (double)s / steps);
            if (nxt <= cur || uniform_real_distribution<double>(0, 1)(rng) < exp((cur - nxt) / T)) {
                cur = nxt;
                if (cur < global_best) { global_best = cur; best_D = D; }
            } else {
                if (mv == 0) { if (had) D.add_arc(u, v); else D.del_arc(u, v); }
                else { D.del_arc(u, v); D.add_arc(v, u); }
            }
        }
        if (global_best == 0) break;
    }
    cout << "[" << label << " n=" << n << "] best=" << global_best;
    if (global_best == 0) {
        cout << " (D+=" << best_D.max_dout() << ", D-=" << best_D.max_din() << ")";
    }
    cout << "\n";
}

int main() {
    cout << "=== 1. Odd-order Sink-Free Delta^- <= 4 & 5: Weak Theorem 2.1 (digons allowed) ===\n";
    for (int n : {11, 13, 15, 17, 19, 21, 25}) {
        run_sa("SF_D-4_Weak21_dig", n, 4, false, false, 8, 15000);
    }
    for (int n : {11, 13, 15, 17, 19, 21, 25}) {
        run_sa("SF_D-5_Weak21_dig", n, 5, false, false, 8, 15000);
    }
    return 0;
}
