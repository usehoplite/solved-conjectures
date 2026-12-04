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
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    bool is_sink_free() const {
        for (int i = 0; i < n; ++i) if (out[i] == 0) return false;
        return true;
    }
    int max_dout() const {
        int m = 0;
        for (int i = 0; i < n; ++i) m = max(m, d_out(i));
        return m;
    }
    int max_din() const {
        int m = 0;
        for (int i = 0; i < n; ++i) m = max(m, d_in(i));
        return m;
    }
    int count_digons() const {
        int c = 0;
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if (has_arc(u, v) && has_arc(v, u)) ++c;
        return c;
    }
};

struct Thm21Eval {
    int sv_size;
    int s_iso;
    int r0_minus_2q0;
    int i_cov;
    int deficit_weak;   // |S_v| - (d+(v) + 2 + even)
    int deficit_l139;   // |S_iso| - (d+(v) + 2 + (|R0|-2|Q0|) + even)
    int deficit_strong; // |S_iso| - (d+(v) + 2 + (|R0|-2|Q0|) + |I_cov| + even)
    int uplus_gap;      // (|S(v)| - d+(v)) - |T(v)|
};

Thm21Eval eval_vertex(const Digraph& D, int v, bool peel_all_sources = true) {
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
    int T_size = 0;
    for (uint64_t m = H0; m; m &= m - 1) {
        int x = __builtin_ctzll(m);
        if ((D.in[x] & H0) == 0) ++T_size;
    }
    int sv_sz = __builtin_popcountll(Sv);
    int uplus_gap = (sv_sz - dp) - T_size;

    uint64_t Jrem = J;
    int Q0_sz = 0, R0_sz = 0;
    while (true) {
        int best_s = -1, best_deg = 0;
        for (uint64_t m = Jrem; m; m &= m - 1) {
            int x = __builtin_ctzll(m);
            if ((D.in[x] & Jrem) == 0) {
                if (!peel_all_sources && !((Sv >> x) & 1ULL)) continue;
                int deg = __builtin_popcountll(D.out[x] & Jrem);
                if (deg > best_deg) {
                    best_deg = deg;
                    best_s = x;
                }
            }
        }
        if (best_s == -1) break;
        ++Q0_sz;
        uint64_t rem = (1ULL << best_s) | (D.out[best_s] & Jrem);
        R0_sz += __builtin_popcountll(rem);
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

    int r0m2q0 = R0_sz - 2 * Q0_sz;
    return {
        sv_sz, s_iso, r0m2q0, i_cov,
        sv_sz - (dp + 2 + even),
        s_iso - (dp + 2 + r0m2q0 + even),
        s_iso - (dp + 2 + r0m2q0 + i_cov + even),
        uplus_gap
    };
}

void report_graph(const string& name, const Digraph& D) {
    int min_weak = 1e9, min_l139 = 1e9, min_strong = 1e9, min_uplus = 1e9;
    int fail_weak = 0, fail_l139 = 0, fail_strong = 0, fail_uplus = 0;
    int n_ns = 0;
    for (int v = 0; v < D.n; ++v) {
        if (D.d_out(v) == 0) continue;
        ++n_ns;
        auto e = eval_vertex(D, v, true);
        min_weak = min(min_weak, e.deficit_weak);
        min_l139 = min(min_l139, e.deficit_l139);
        min_strong = min(min_strong, e.deficit_strong);
        min_uplus = min(min_uplus, e.uplus_gap);
        if (e.deficit_weak < 0) ++fail_weak;
        if (e.deficit_l139 < 0) ++fail_l139;
        if (e.deficit_strong < 0) ++fail_strong;
        if (e.uplus_gap <= 1) ++fail_uplus;
    }
    cout << name << " (n=" << D.n << ", D+=" << D.max_dout() << ", D-=" << D.max_din()
         << ", digons=" << D.count_digons() << ", sf=" << D.is_sink_free() << "):\n"
         << "  min_weak_2.1=" << min_weak << " (fails=" << fail_weak << "/" << n_ns << ")\n"
         << "  min_L139_2.1=" << min_l139 << " (fails=" << fail_l139 << "/" << n_ns << ")\n"
         << "  min_strong_2.1=" << min_strong << " (fails=" << fail_strong << "/" << n_ns << ")\n"
         << "  min_U+_gap=" << min_uplus << " (U+_hits=" << fail_uplus << "/" << n_ns << ")\n";
}

Digraph build_sl_c3(int r, int q) {
    int H = 3 * r;
    int n = H + H * q;
    Digraph D(n);
    for (int i = 0; i < 3; ++i) {
        int nxt = (i + 1) % 3;
        int prv = (i + 2) % 3;
        for (int a = 0; a < r; ++a) {
            int u = i * r + a;
            for (int b = 0; b < r; ++b) D.add_arc(u, nxt * r + b);
            for (int j = 0; j < q; ++j) {
                int p = H + u * q + j;
                D.add_arc(u, p);
                for (int b = 0; b < r; ++b) D.add_arc(p, prv * r + b);
            }
        }
    }
    return D;
}

Digraph build_k3_hub_4leaves() {
    Digraph D(15);
    for (int i = 0; i < 3; ++i) {
        for (int j = 0; j < 3; ++j) if (i != j) D.add_arc(i, j);
        for (int k = 0; k < 4; ++k) {
            int l = 3 + i * 4 + k;
            D.add_arc(i, l);
            for (int j = 0; j < 3; ++j) if (i != j) D.add_arc(l, j);
        }
    }
    return D;
}

Digraph build_bip3reg_3p() {
    Digraph D(32);
    for (int i = 0; i < 4; ++i) {
        for (int j = 0; j < 4; ++j) {
            if (i != j) {
                D.add_arc(i, 4 + j);
                D.add_arc(4 + j, i);
            }
        }
    }
    for (int u = 0; u < 8; ++u) {
        int side = u / 4;
        for (int k = 0; k < 3; ++k) {
            int p = 8 + u * 3 + k;
            D.add_arc(u, p);
            for (int j = 0; j < 4; ++j) {
                int w = side * 4 + j;
                if (w != u) D.add_arc(p, w);
            }
        }
    }
    return D;
}

Digraph build_cay12_3p() {
    Digraph D(48);
    int gens[3] = {1, 3, 7};
    for (int u = 0; u < 12; ++u) {
        for (int g : gens) D.add_arc(u, (u + g) % 12);
        for (int k = 0; k < 3; ++k) {
            int p = 12 + u * 3 + k;
            D.add_arc(u, p);
            for (int g : gens) D.add_arc(p, (u - g + 12) % 12);
        }
    }
    return D;
}

void run_sa(const string& label, int n, int Dplus_max, int Dmin_max, bool oriented, bool sink_free,
            bool require_uplus_fail, int thm21_mode, int restarts, int steps) {
    mt19937 rng(42 + n * 131 + Dplus_max * 17 + Dmin_max * 31 + oriented * 7 + require_uplus_fail * 3 + thm21_mode * 5);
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
            auto ev = eval_vertex(D, v, true);
            int d21 = (thm21_mode == 0) ? ev.deficit_weak :
                      (thm21_mode == 1) ? ev.deficit_l139 : ev.deficit_strong;
            if (d21 < 0) e_tot += (-d21) * 10;
            if (require_uplus_fail && ev.uplus_gap <= 1) {
                e_tot += (2 - ev.uplus_gap) * 10;
            }
        }
        return e_tot;
    };

    for (int r = 0; r < restarts; ++r) {
        Digraph D(n);
        for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
        int extra = n * 2;
        for (int k = 0; k < extra; ++k) {
            int u = rng() % n, v = rng() % n;
            if (u == v || D.has_arc(u, v)) continue;
            if (oriented && D.has_arc(v, u)) continue;
            if (Dplus_max > 0 && D.d_out(u) >= Dplus_max) continue;
            if (Dmin_max > 0 && D.d_in(v) >= Dmin_max) continue;
            D.add_arc(u, v);
        }
        int cur = energy(D);
        for (int s = 0; s < steps && cur > 0; ++s) {
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            bool had = D.has_arc(u, v);
            bool rev = D.has_arc(v, u);
            int move = 0;
            if (oriented && !had && rev) move = 1;

            if (move == 0) {
                if (had) D.del_arc(u, v);
                else D.add_arc(u, v);
            } else {
                D.del_arc(v, u);
                D.add_arc(u, v);
            }
            int nxt = energy(D);
            double T = 3.0 * pow(0.01, (double)s / steps);
            if (nxt <= cur || uniform_real_distribution<double>(0, 1)(rng) < exp((cur - nxt) / T)) {
                cur = nxt;
                if (cur < global_best) {
                    global_best = cur;
                    best_D = D;
                }
            } else {
                if (move == 0) {
                    if (had) D.add_arc(u, v);
                    else D.del_arc(u, v);
                } else {
                    D.del_arc(u, v);
                    D.add_arc(v, u);
                }
            }
        }
        if (cur < global_best) {
            global_best = cur;
            best_D = D;
        }
        if (global_best == 0) break;
    }
    cout << "[SA " << label << " n=" << n << "] best_energy=" << global_best << "\n";
    if (global_best == 0) {
        report_graph("  FOUND_ZERO_ENERGY_" + label, best_D);
    }
}

int main() {
    cout << "=== 1. Evaluating Known Witnesses ===\n";
    report_graph("K3_hub_4leaves", build_k3_hub_4leaves());
    report_graph("SL-C3[I2]+4p", build_sl_c3(2, 4));
    report_graph("SL-C3[I3]+3p", build_sl_c3(3, 3));
    report_graph("Bip3reg(4)+3p", build_bip3reg_3p());
    report_graph("Cay(Z12,{1,3,7})+3p", build_cay12_3p());

    cout << "\n=== 2. SA: Oriented Sink-Free Delta^+ <= 6: Thm 2.1 (strong) ONLY vs Thm 2.1 + U+ fail ===\n";
    for (int n : {15, 18, 21, 24, 27, 30}) {
        run_sa("OriSF_D+6_Thm21Weak", n, 6, 0, true, true, false, 0, 8, 12000);
    }
    for (int n : {15, 18, 21, 24, 27, 30}) {
        run_sa("OriSF_D+6_Thm21Strong", n, 6, 0, true, true, false, 2, 8, 12000);
    }
    for (int n : {15, 18, 21, 24, 27, 30}) {
        run_sa("OriSF_D+6_Thm21Weak+U+", n, 6, 0, true, true, true, 0, 8, 12000);
    }

    cout << "\n=== 3. SA: Oriented Sink-Free Delta^- <= 6: Thm 2.1 (weak & strong) ===\n";
    for (int n : {15, 18, 21, 24, 27}) {
        run_sa("OriSF_D-6_Thm21Weak", n, 0, 6, true, true, false, 0, 8, 12000);
    }
    for (int n : {15, 18, 21, 24, 27}) {
        run_sa("OriSF_D-6_Thm21Strong", n, 0, 6, true, true, false, 2, 8, 12000);
    }
    return 0;
}
