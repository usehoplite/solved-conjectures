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
    int count_digons() const {
        int c = 0;
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if (has_arc(u, v) && has_arc(v, u)) ++c;
        return c;
    }
    int count_3cycle_fans() const {
        int c = 0;
        for (int v = 0; v < n; ++v) {
            if (d_out(v) == 1) {
                int w = __builtin_ctzll(out[v]);
                if ((in[v] & ~out[w]) == 0) ++c;
            }
        }
        return c;
    }
    int count_trans_out_arcs() const {
        int c = 0;
        for (int u = 0; u < n; ++u) {
            uint64_t Nu = out[u] | (1ULL << u);
            for (uint64_t m = out[u]; m; m &= m - 1) {
                int v = __builtin_ctzll(m);
                if (d_in(v) >= 2 && (out[v] & ~Nu) == 0) ++c;
            }
        }
        return c;
    }
};

struct Eval {
    int sv, s_iso, r0m2q0, i_cov;
    int def_weak, def_l139, def_strong, uplus;
};

Eval eval_v(const Digraph& D, int v) {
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
    uint64_t H0 = J ^ Sv;
    int T_sz = 0;
    for (uint64_t m = H0; m; m &= m - 1) {
        int x = __builtin_ctzll(m);
        if ((D.in[x] & H0) == 0) ++T_sz;
    }
    int sv_sz = __builtin_popcountll(Sv);
    int uplus = (sv_sz - dp) - T_sz;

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
    int r0m2q0 = R0 - 2 * Q0;
    return {
        sv_sz, s_iso, r0m2q0, i_cov,
        sv_sz - (dp + 2 + even),
        s_iso - (dp + 2 + r0m2q0 + even),
        s_iso - (dp + 2 + r0m2q0 + i_cov + even),
        uplus
    };
}

void report(const string& name, const Digraph& D) {
    int mw = 1e9, ml = 1e9, ms = 1e9, mu = 1e9;
    int fw = 0, fl = 0, fs = 0, hu = 0, ns = 0;
    for (int v = 0; v < D.n; ++v) {
        if (D.d_out(v) == 0) continue;
        ++ns;
        auto e = eval_v(D, v);
        mw = min(mw, e.def_weak); ml = min(ml, e.def_l139);
        ms = min(ms, e.def_strong); mu = min(mu, e.uplus);
        if (e.def_weak < 0) ++fw;
        if (e.def_l139 < 0) ++fl;
        if (e.def_strong < 0) ++fs;
        if (e.uplus <= 1) ++hu;
    }
    cout << name << " (n=" << D.n << ", D+=" << D.max_dout() << ", D-=" << D.max_din()
         << ", dig=" << D.count_digons() << ", fans=" << D.count_3cycle_fans()
         << ", trans=" << D.count_trans_out_arcs() << "):\n"
         << "  weak=" << mw << " (" << fw << "/" << ns << " fail)"
         << " | L139=" << ml << " (" << fl << "/" << ns << " fail)"
         << " | strong=" << ms << " (" << fs << "/" << ns << " fail)"
         << " | min_U+=" << mu << " (" << hu << " hits)\n";
}

// C5^(2) + 4 leaves per hub pointing to h_{i-1}
Digraph build_c5_4leaves_prev() {
    Digraph D(25);
    for (int i = 0; i < 5; ++i) {
        D.add_arc(i, (i + 1) % 5);
        D.add_arc(i, (i + 2) % 5);
        for (int k = 0; k < 4; ++k) {
            int l = 5 + i * 4 + k;
            D.add_arc(i, l);
            D.add_arc(l, (i + 4) % 5);
        }
    }
    return D;
}

// Arbitrary-sink oriented Delta^+ = 6: C5^(2) + 4 SINKS per hub! (n=25)
Digraph build_c5_4sinks() {
    Digraph D(25);
    for (int i = 0; i < 5; ++i) {
        D.add_arc(i, (i + 1) % 5);
        D.add_arc(i, (i + 2) % 5);
        for (int k = 0; k < 4; ++k) {
            int s = 5 + i * 4 + k;
            D.add_arc(i, s);
        }
    }
    return D;
}

// Arbitrary-sink oriented Delta^+ = 6: C3 + 5 SINKS per hub? No, only 1 hub out-neighbor -> 5 < 8.
// What about P7 (3-regular tournament on 7 hubs) + 3 sinks per hub (n=28 even -> 9 = 6+2+1!)
Digraph build_p7_3sinks() {
    Digraph D(28);
    int qr[3] = {1, 2, 4};
    for (int i = 0; i < 7; ++i) {
        for (int g : qr) D.add_arc(i, (i + g) % 7);
        for (int k = 0; k < 3; ++k) {
            int s = 7 + i * 3 + k;
            D.add_arc(i, s);
        }
    }
    return D;
}

// What about K3_hub_4leaves with digons removed? Can't keep 2 hub out-neighbors on 3 hubs without digons.
// What about C5^(2) + 4 leaves where leaves point to h_{i-1} AND h_{i-2}? (no 3-cycle fans!)
Digraph build_c5_4leaves_prev2() {
    Digraph D(25);
    for (int i = 0; i < 5; ++i) {
        D.add_arc(i, (i + 1) % 5);
        D.add_arc(i, (i + 2) % 5);
        for (int k = 0; k < 4; ++k) {
            int l = 5 + i * 4 + k;
            D.add_arc(i, l);
            D.add_arc(l, (i + 4) % 5);
            D.add_arc(l, (i + 3) % 5);
        }
    }
    return D;
}

// Check if we can build a hub-leaf oriented SF Delta^+ <= 6 graph passing STRONG Thm 2.1!
// Try SA initialized from hub-leaf structures (k hubs + m leaves)
void run_seeded_sa(const string& label, int n, int Dplus_max, int Dmin_max, bool oriented, bool sink_free,
                   int mode, int restarts, int steps) {
    mt19937 rng(12345 + n * 97 + Dplus_max * 13 + Dmin_max * 29 + mode * 7);
    int global_best = 1e9;
    Digraph best_D(n);

    auto energy = [&](const Digraph& D) -> int {
        int pen = 0;
        for (int v = 0; v < n; ++v) {
            int din = D.d_in(v), dout = D.d_out(v);
            if (din == 0) pen += 100;
            if (sink_free && dout == 0) pen += 100;
            if (Dplus_max > 0 && dout > Dplus_max) pen += 50 * (dout - Dplus_max);
            if (Dmin_max > 0 && din > Dmin_max) pen += 50 * (din - Dmin_max);
        }
        if (pen > 0) return 10000 + pen;
        int e_tot = 0;
        for (int v = 0; v < n; ++v) {
            if (D.d_out(v) == 0) continue;
            auto ev = eval_v(D, v);
            int d21 = (mode == 0) ? ev.def_weak : (mode == 1) ? ev.def_l139 : ev.def_strong;
            if (d21 < 0) e_tot += (-d21) * 10;
        }
        return e_tot;
    };

    for (int r = 0; r < restarts; ++r) {
        Digraph D(n);
        if (r % 2 == 0) {
            // Hub-leaf seed: pick k hubs (e.g. n/5), remaining vertices are leaves with 1 hub in-neighbor
            int k = max(3, n / 5);
            for (int i = 0; i < k; ++i) {
                D.add_arc(i, (i + 1) % k);
                if (k >= 5) D.add_arc(i, (i + 2) % k);
            }
            for (int v = k; v < n; ++v) {
                int h = (v - k) % k;
                D.add_arc(h, v);
                if (sink_free) D.add_arc(v, (h + k - 1) % k);
            }
        } else {
            for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
            for (int t = 0; t < n * 2; ++t) {
                int u = rng() % n, v = rng() % n;
                if (u != v && !D.has_arc(u, v) && (!oriented || !D.has_arc(v, u))) {
                    if ((Dplus_max == 0 || D.d_out(u) < Dplus_max) && (Dmin_max == 0 || D.d_in(v) < Dmin_max))
                        D.add_arc(u, v);
                }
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
            double T = 4.0 * pow(0.005, (double)s / steps);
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
    cout << "[SeededSA " << label << " n=" << n << "] best=" << global_best << "\n";
    if (global_best == 0) report("  FOUND_" + label, best_D);
}

int main() {
    cout << "=== 1. Structured Oriented Delta^+ = 6 Witnesses ===\n";
    report("C5_2_hub_4leaves_prev (SF, ori, D+=6, n=25)", build_c5_4leaves_prev());
    report("C5_2_hub_4leaves_prev2 (SF, ori, D+=6, n=25)", build_c5_4leaves_prev2());
    report("C5_2_hub_4sinks (ARB-SINK, ori, D+=6, n=25)", build_c5_4sinks());
    report("P7_3sinks (ARB-SINK, ori, D+=6, n=28)", build_p7_3sinks());

    cout << "\n=== 2. Hub-Leaf Seeded SA: Oriented SF Delta^+ <= 6 (Strong Thm 2.1) ===\n";
    for (int n : {15, 19, 21, 25, 29, 35}) {
        run_seeded_sa("OriSF_D+6_Strong21", n, 6, 0, true, true, 2, 10, 20000);
    }

    cout << "\n=== 3. Hub-Leaf Seeded SA: Oriented SF Delta^- <= 6 (Weak & Strong Thm 2.1) ===\n";
    for (int n : {15, 19, 21, 25}) {
        run_seeded_sa("OriSF_D-6_Weak21", n, 0, 6, true, true, 0, 10, 20000);
    }
    return 0;
}
