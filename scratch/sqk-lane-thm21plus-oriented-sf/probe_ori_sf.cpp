#include <bits/stdc++.h>
using namespace std;

using u128 = unsigned __int128;

static inline int popc128(u128 x) {
    uint64_t lo = (uint64_t)x;
    uint64_t hi = (uint64_t)(x >> 64);
    return __builtin_popcountll(lo) + __builtin_popcountll(hi);
}

static inline int ctz128(u128 x) {
    uint64_t lo = (uint64_t)x;
    if (lo) return __builtin_ctzll(lo);
    return 64 + __builtin_ctzll((uint64_t)(x >> 64));
}

struct Digraph {
    int n;
    vector<u128> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (u128(1) << v);
        in[v] |= (u128(1) << u);
    }
    bool is_oriented() const {
        for (int i = 0; i < n; i++)
            if (out[i] & in[i]) return false;
        return true;
    }
    bool is_source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    bool is_sink_free() const {
        for (int i = 0; i < n; i++) if (out[i] == 0) return false;
        return true;
    }
};

struct Thm21PlusRes {
    int min_margin;
    int sum_deficit;
    int worst_v;
    int weak_min_margin;
    int l139_min_margin;
};

Thm21PlusRes eval_thm21_plus(const Digraph& D, int mode = 0) {
    int n = D.n;
    u128 all = (n == 128) ? ~u128(0) : ((u128(1) << n) - 1);
    int parity = (n % 2 == 0) ? 1 : 0;
    int min_margin = 1e9, sum_def = 0, worst_v = -1;
    int weak_min = 1e9, l139_min = 1e9;

    for (int v = 0; v < n; v++) {
        int dv = popc128(D.out[v]);
        if (dv == 0) continue;
        u128 Uv = D.out[v] | (u128(1) << v);
        u128 J = all & ~Uv;

        u128 Sv = 0;
        u128 tmp = J;
        while (tmp) {
            int u = ctz128(tmp);
            tmp &= tmp - 1;
            if ((D.in[u] & J) == 0) Sv |= (u128(1) << u);
        }
        int weak_m = popc128(Sv) - (dv + 2 + parity);
        if (weak_m < weak_min) weak_min = weak_m;

        u128 Jrem = J;
        int q0 = 0, r0 = 0;
        while (true) {
            int pick = -1;
            int best_score = (mode == 2) ? 1e9 : -1;
            u128 t = Jrem;
            while (t) {
                int u = ctz128(t);
                t &= t - 1;
                if ((D.in[u] & Jrem) == 0) {
                    u128 outJ = D.out[u] & Jrem;
                    if (outJ) {
                        int d = popc128(outJ);
                        if (mode == 0) { pick = u; break; }
                        else if (mode == 1 && d > best_score) { best_score = d; pick = u; }
                        else if (mode == 2 && d < best_score) { best_score = d; pick = u; }
                    }
                }
            }
            if (pick == -1) break;
            u128 rem = (u128(1) << pick) | (D.out[pick] & Jrem);
            q0++;
            r0 += popc128(rem);
            Jrem &= ~rem;
        }
        int s_iso = 0, i_cov = 0;
        u128 t = Jrem;
        while (t) {
            int u = ctz128(t);
            t &= t - 1;
            if ((D.in[u] & Jrem) == 0) {
                if (Sv & (u128(1) << u)) s_iso++;
                else i_cov++;
            }
        }
        int rhs_l139 = dv + 2 + (r0 - 2 * q0) + parity;
        int rhs_plus = rhs_l139 + i_cov;
        int m_l139 = s_iso - rhs_l139;
        int m_plus = s_iso - rhs_plus;
        if (m_l139 < l139_min) l139_min = m_l139;
        if (m_plus < min_margin) { min_margin = m_plus; worst_v = v; }
        if (m_plus < 0) sum_def += -m_plus;
    }
    return {min_margin, sum_def, worst_v, weak_min, l139_min};
}

Digraph make_C5_2_hub_4leaves_prev() {
    Digraph D(25);
    for (int i = 0; i < 5; i++) {
        D.add_arc(i, (i + 1) % 5);
        D.add_arc(i, (i + 2) % 5);
        for (int k = 0; k < 4; k++) {
            int l = 5 + 4 * i + k;
            D.add_arc(i, l);
            D.add_arc(l, (i + 4) % 5);
        }
    }
    return D;
}

Digraph make_circ_hub_leaves(int m, int r, int L, int out_hub_mask) {
    Digraph D(m * (1 + L));
    for (int i = 0; i < m; i++) {
        for (int step = 1; step <= r; step++) D.add_arc(i, (i + step) % m);
        for (int k = 0; k < L; k++) {
            int l = m + i * L + k;
            D.add_arc(i, l);
            for (int step = 1; step < m; step++) {
                if (out_hub_mask & (1 << step)) {
                    D.add_arc(l, (i + step) % m);
                }
            }
        }
    }
    return D;
}

int main() {
    auto C5 = make_C5_2_hub_4leaves_prev();
    auto r0 = eval_thm21_plus(C5, 0);
    auto r1 = eval_thm21_plus(C5, 1);
    cout << "C5_2_hub_4leaves_prev (n=25): ori=" << C5.is_oriented() << " sf=" << C5.is_sink_free()
         << " weak=" << r0.weak_min_margin << " l139=" << r0.l139_min_margin
         << " thm21+(m0)=" << r0.min_margin << " (def=" << r0.sum_deficit << ", worst_v=" << r0.worst_v << ")"
         << " thm21+(m1)=" << r1.min_margin << "\n";

    cout << "\n=== Sweeping Circulant-Tournament Hubs + Leaves ===\n";
    for (int m : {5, 7, 9}) {
        int r = (m - 1) / 2;
        int best_for_m = -1e9;
        int best_L = -1, best_mask = -1;
        for (int L = 1; L <= min(10, 120 / m - 1); L++) {
            for (int mask = 1; mask < (1 << (m - 1)); mask++) {
                int shifted_mask = mask << 1;
                auto D = make_circ_hub_leaves(m, r, L, shifted_mask);
                auto res = eval_thm21_plus(D, 1);
                if (res.min_margin > best_for_m) {
                    best_for_m = res.min_margin;
                    best_L = L;
                    best_mask = shifted_mask;
                }
            }
        }
        cout << "m=" << m << " best min_margin=" << best_for_m
             << " (L=" << best_L << ", mask=" << best_mask << ")\n";
    }

    cout << "\n=== Targeted SA on Oriented Sink-Free Digraphs (Unbounded Delta+) ===\n";
    mt19937_64 rng(20261204);
    for (int n : {15, 21, 25, 31, 41}) {
        int global_best_def = 1e9;
        int global_best_min = -1e9;
        for (int trial = 0; trial < 8; trial++) {
            Digraph D(n);
            double p = 0.15 + 0.08 * (trial % 5);
            for (int i = 0; i < n; i++) {
                for (int j = i + 1; j < n; j++) {
                    if (uniform_real_distribution<>(0, 1)(rng) < p) {
                        if (rng() & 1) D.add_arc(i, j);
                        else D.add_arc(j, i);
                    }
                }
            }
            for (int i = 0; i < n; i++) {
                if (D.out[i] == 0) {
                    int j = (i + 1) % n;
                    if (D.out[j] & (u128(1) << i)) j = (i + 2) % n;
                    D.add_arc(i, j);
                }
                if (D.in[i] == 0) {
                    int j = (i + n - 1) % n;
                    if (D.out[i] & (u128(1) << j)) j = (i + n - 2) % n;
                    D.add_arc(j, i);
                }
            }
            auto cur = eval_thm21_plus(D, 0);
            int cur_e = cur.sum_deficit;
            int best_e = cur_e, best_m = cur.min_margin;
            int steps = 12000;
            for (int st = 0; st < steps; st++) {
                double T = 6.0 * pow(0.05 / 6.0, (double)st / steps);
                int u = rng() % n, v = rng() % (n - 1);
                if (v >= u) v++;
                bool has_uv = (D.out[u] >> v) & 1;
                bool has_vu = (D.out[v] >> u) & 1;
                u128 old_ou = D.out[u], old_iv = D.in[v], old_ov = D.out[v], old_iu = D.in[u];
                if (has_uv) {
                    if (rng() & 1) {
                        D.out[u] &= ~(u128(1) << v);
                        D.in[v] &= ~(u128(1) << u);
                    } else {
                        D.out[u] &= ~(u128(1) << v);
                        D.in[v] &= ~(u128(1) << u);
                        D.out[v] |= (u128(1) << u);
                        D.in[u] |= (u128(1) << v);
                    }
                } else if (has_vu) {
                    if (rng() & 1) {
                        D.out[v] &= ~(u128(1) << u);
                        D.in[u] &= ~(u128(1) << v);
                    } else {
                        D.out[v] &= ~(u128(1) << u);
                        D.in[u] &= ~(u128(1) << v);
                        D.out[u] |= (u128(1) << v);
                        D.in[v] |= (u128(1) << u);
                    }
                } else {
                    D.out[u] |= (u128(1) << v);
                    D.in[v] |= (u128(1) << u);
                }
                if (D.out[u] == 0 || D.in[u] == 0 || D.out[v] == 0 || D.in[v] == 0) {
                    D.out[u] = old_ou; D.in[v] = old_iv; D.out[v] = old_ov; D.in[u] = old_iu;
                    continue;
                }
                auto nxt = eval_thm21_plus(D, 0);
                int ne = nxt.sum_deficit;
                int de = ne - cur_e;
                if (de <= 0 || uniform_real_distribution<>(0, 1)(rng) < exp(-de / T)) {
                    cur_e = ne;
                    if (ne < best_e) { best_e = ne; best_m = nxt.min_margin; }
                    if (best_e == 0) break;
                } else {
                    D.out[u] = old_ou; D.in[v] = old_iv; D.out[v] = old_ov; D.in[u] = old_iu;
                }
            }
            if (best_e < global_best_def) { global_best_def = best_e; global_best_min = best_m; }
        }
        cout << "n=" << n << ": best sum_deficit=" << global_best_def
             << " (min_margin=" << global_best_min << ")\n";
    }
    return 0;
}
