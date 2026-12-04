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

int strong_thm21_deficit(const Digraph& D, int v) {
    uint64_t full = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1ULL);
    uint64_t Uv = (1ULL << v) | D.out[v];
    uint64_t J = full ^ Uv;
    int dp = D.d_out(v);
    int even = (D.n % 2 == 0) ? 1 : 0;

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
    return s_iso - (dp + 2 + (R0 - 2 * Q0) + i_cov + even);
}

// Try to build an oriented sink-free digraph satisfying Strong Theorem 2.1!
// Idea: K_m tournament (regular, m=2r+1) + L leaves per hub, leaves of h_i point to something
void test_tournament_hubs() {
    cout << "=== Testing Regular Tournament Hubs + L Leaves (Oriented, Sink-Free) ===\n";
    for (int r : {1, 2, 3, 4}) {
        int m = 2 * r + 1;
        for (int L : {3, 4, 5, 6, 8, 10}) {
            int n = m + m * L;
            if (n > 63) continue;
            // Mode A: leaves of i point to i-1 (1 hub)
            // Mode B: leaves of i point to all N^-(i) (r hubs)
            // Mode C: leaves of i point to all H \ {i} (2r hubs)
            for (int mode = 0; mode < 3; ++mode) {
                Digraph D(n);
                for (int i = 0; i < m; ++i) {
                    for (int s = 1; s <= r; ++s) D.add_arc(i, (i + s) % m);
                    for (int k = 0; k < L; ++k) {
                        int l = m + i * L + k;
                        D.add_arc(i, l);
                        if (mode == 0) D.add_arc(l, (i + m - 1) % m);
                        else if (mode == 1) {
                            for (int s = 1; s <= r; ++s) D.add_arc(l, (i + m - s) % m);
                        } else {
                            for (int j = 0; j < m; ++j) if (j != i) D.add_arc(l, j);
                        }
                    }
                }
                int min_def = 1e9, fails = 0;
                for (int v = 0; v < n; ++v) {
                    int d = strong_thm21_deficit(D, v);
                    min_def = min(min_def, d);
                    if (d < 0) ++fails;
                }
                if (min_def >= -2) {
                    cout << "  T_" << m << " + " << L << "L mode=" << mode
                         << " (n=" << n << ", D+=" << D.max_dout() << "): min_strong=" << min_def
                         << " fails=" << fails << "/" << n << "\n";
                }
            }
        }
    }
}

// Idea 2: What if leaves point to OTHER hubs via a 2-layer structure, or SA with NO Delta+ bound?
void run_sa_unbounded(int n, bool oriented, int restarts, int steps) {
    mt19937 rng(777 + n * 101 + oriented * 19);
    int global_best = 1e9;
    Digraph best_D(n);
    auto energy = [&](const Digraph& D) -> int {
        int pen = 0;
        for (int v = 0; v < n; ++v) {
            if (D.d_in(v) == 0) pen += 100;
            if (D.d_out(v) == 0) pen += 100;
        }
        if (pen > 0) return 10000 + pen;
        int e = 0;
        for (int v = 0; v < n; ++v) {
            int d = strong_thm21_deficit(D, v);
            if (d < 0) e += (-d) * 10;
        }
        return e;
    };
    for (int r = 0; r < restarts; ++r) {
        Digraph D(n);
        for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
        for (int t = 0; t < n * 2; ++t) {
            int u = rng() % n, v = rng() % n;
            if (u != v && (!oriented || !D.has_arc(v, u))) D.add_arc(u, v);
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
            double T = 5.0 * pow(0.005, (double)s / steps);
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
    cout << "[SA Unbounded SF ori=" << oriented << " n=" << n << "] best=" << global_best;
    if (global_best == 0) cout << " (D+=" << best_D.max_dout() << ", D-=" << best_D.max_din() << ")";
    cout << "\n";
}

int main() {
    test_tournament_hubs();
    cout << "\n=== SA Unbounded Delta^+: Sink-Free Strong Theorem 2.1 (Oriented vs Digon) ===\n";
    for (int n : {11, 13, 15, 17, 19, 21}) {
        run_sa_unbounded(n, true, 10, 20000);
    }
    for (int n : {13, 15, 17}) {
        run_sa_unbounded(n, false, 6, 15000);
    }
    return 0;
}
