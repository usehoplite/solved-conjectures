#include <bits/stdc++.h>
using namespace std;

using u128 = unsigned __int128;

static inline int popc128(u128 x) {
    return __builtin_popcountll((uint64_t)x) + __builtin_popcountll((uint64_t)(x >> 64));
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
    void del_arc(int u, int v) {
        out[u] &= ~(u128(1) << v);
        in[v] &= ~(u128(1) << u);
    }
    bool is_oriented() const {
        for (int i = 0; i < n; i++) if (out[i] & in[i]) return false;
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

struct EvalRes {
    int min_margin;
    int sum_deficit;
    int fail_cnt;
    int worst_v;
};

EvalRes eval_thm21_plus(const Digraph& D, int mode = 0) {
    int n = D.n;
    u128 all = (n == 128) ? ~u128(0) : ((u128(1) << n) - 1);
    int parity = (n % 2 == 0) ? 1 : 0;
    int min_m = 1e9, sum_def = 0, fail_cnt = 0, worst_v = -1;
    for (int v = 0; v < n; v++) {
        int dv = popc128(D.out[v]);
        if (dv == 0) continue;
        u128 J = all & ~(D.out[v] | (u128(1) << v));
        u128 Sv = 0, tmp = J;
        while (tmp) {
            int u = ctz128(tmp); tmp &= tmp - 1;
            if ((D.in[u] & J) == 0) Sv |= (u128(1) << u);
        }
        u128 Jrem = J;
        int q0 = 0, r0 = 0;
        while (true) {
            int pick = -1, best_d = -1;
            u128 t = Jrem;
            while (t) {
                int u = ctz128(t); t &= t - 1;
                if ((D.in[u] & Jrem) == 0) {
                    u128 o = D.out[u] & Jrem;
                    if (o) {
                        if (mode == 0) { pick = u; break; }
                        int d = popc128(o);
                        if (d > best_d) { best_d = d; pick = u; }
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
            int u = ctz128(t); t &= t - 1;
            if ((D.in[u] & Jrem) == 0) {
                if (Sv & (u128(1) << u)) s_iso++;
                else i_cov++;
            }
        }
        int m = s_iso - (dv + 2 + (r0 - 2 * q0) + i_cov + parity);
        if (m < min_m) { min_m = m; worst_v = v; }
        if (m < 0) { sum_def += -m; fail_cnt++; }
    }
    return {min_m, sum_def, fail_cnt, worst_v};
}

int eval_relaxed(const Digraph& D, int const_add) {
    int n = D.n;
    u128 all = (n == 128) ? ~u128(0) : ((u128(1) << n) - 1);
    int sum_def = 0;
    for (int v = 0; v < n; v++) {
        int dv = popc128(D.out[v]);
        if (dv == 0) continue;
        u128 J = all & ~(D.out[v] | (u128(1) << v));
        u128 Sv = 0, tmp = J;
        while (tmp) {
            int u = ctz128(tmp); tmp &= tmp - 1;
            if ((D.in[u] & J) == 0) Sv |= (u128(1) << u);
        }
        u128 Jrem = J;
        int q0 = 0, r0 = 0;
        while (true) {
            int pick = -1;
            u128 t = Jrem;
            while (t) {
                int u = ctz128(t); t &= t - 1;
                if ((D.in[u] & Jrem) == 0 && (D.out[u] & Jrem)) { pick = u; break; }
            }
            if (pick == -1) break;
            u128 rem = (u128(1) << pick) | (D.out[pick] & Jrem);
            q0++; r0 += popc128(rem); Jrem &= ~rem;
        }
        int s_iso = 0, i_cov = 0;
        u128 t = Jrem;
        while (t) {
            int u = ctz128(t); t &= t - 1;
            if ((D.in[u] & Jrem) == 0) {
                if (Sv & (u128(1) << u)) s_iso++;
                else i_cov++;
            }
        }
        int m = s_iso - (dv + const_add + (r0 - 2 * q0) + i_cov);
        if (m < 0) sum_def += -m;
    }
    return sum_def;
}

int main() {
    mt19937_64 rng(424242);

    cout << "=== 1. Blowups of Oriented Circulants / Tournaments ===\n";
    int best_blowup_m = -1e9;
    for (int B : {3, 5, 7}) {
        int r = (B - 1) / 2;
        for (int w = 1; w <= min(15, 120 / B); w++) {
            Digraph D(B * w);
            for (int i = 0; i < B; i++)
                for (int st = 1; st <= r; st++) {
                    int j = (i + st) % B;
                    for (int a = 0; a < w; a++)
                        for (int b = 0; b < w; b++)
                            D.add_arc(i * w + a, j * w + b);
                }
            auto res = eval_thm21_plus(D, 1);
            best_blowup_m = max(best_blowup_m, res.min_margin);
        }
    }
    cout << "Best regular tournament blowup min_margin = " << best_blowup_m << "\n";

    cout << "\n=== 2. Testing Relaxed Threshold: |S_iso| >= d^+ + C + (|R0|-2|Q0|) + |I_cov| ===\n";
    for (int C : {0, 1, 2}) {
        int best_def = 1e9, best_n = -1;
        for (int n : {9, 11, 13, 15, 19, 25}) {
            for (int trial = 0; trial < 10; trial++) {
                Digraph D(n);
                double p = 0.12 + 0.06 * (trial % 5);
                for (int i = 0; i < n; i++)
                    for (int j = i + 1; j < n; j++)
                        if (uniform_real_distribution<>(0, 1)(rng) < p) {
                            if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                        }
                for (int i = 0; i < n; i++) {
                    if (D.out[i] == 0) {
                        int j = (i + 1) % n;
                        if ((D.out[j] >> i) & 1) j = (i + 2) % n;
                        D.add_arc(i, j);
                    }
                    if (D.in[i] == 0) {
                        int j = (i + n - 1) % n;
                        if ((D.out[i] >> j) & 1) j = (i + n - 2) % n;
                        D.add_arc(j, i);
                    }
                }
                int cur_e = eval_relaxed(D, C);
                int steps = 15000;
                for (int st = 0; st < steps && cur_e > 0; st++) {
                    double T = 4.0 * pow(0.03 / 4.0, (double)st / steps);
                    int u = rng() % n, v = rng() % (n - 1);
                    if (v >= u) v++;
                    u128 old_ou = D.out[u], old_iv = D.in[v], old_ov = D.out[v], old_iu = D.in[u];
                    bool huv = (D.out[u] >> v) & 1, hvu = (D.out[v] >> u) & 1;
                    if (huv) {
                        D.del_arc(u, v);
                        if (rng() & 1) D.add_arc(v, u);
                    } else if (hvu) {
                        D.del_arc(v, u);
                        if (rng() & 1) D.add_arc(u, v);
                    } else {
                        D.add_arc(u, v);
                    }
                    if (D.out[u] == 0 || D.in[u] == 0 || D.out[v] == 0 || D.in[v] == 0) {
                        D.out[u] = old_ou; D.in[v] = old_iv; D.out[v] = old_ov; D.in[u] = old_iu;
                        continue;
                    }
                    int ne = eval_relaxed(D, C);
                    if (ne <= cur_e || uniform_real_distribution<>(0, 1)(rng) < exp(-(ne - cur_e) / T)) {
                        cur_e = ne;
                    } else {
                        D.out[u] = old_ou; D.in[v] = old_iv; D.out[v] = old_ov; D.in[u] = old_iu;
                    }
                }
                if (cur_e < best_def) { best_def = cur_e; best_n = n; }
            }
        }
        cout << "C=" << C << ": best sum_deficit=" << best_def << " (at n=" << best_n << ")\n";
    }

    cout << "\n=== 3. Warm-Start SA from C5_2_hub_4leaves_prev (n=25) and P7_3sinks+out (n=28) ===\n";
    for (int mode_init = 0; mode_init < 2; mode_init++) {
        int best_e = 1e9, best_m = -1e9, best_fc = 1e9;
        for (int trial = 0; trial < 10; trial++) {
            Digraph D(mode_init == 0 ? 25 : 28);
            if (mode_init == 0) {
                for (int i = 0; i < 5; i++) {
                    D.add_arc(i, (i + 1) % 5);
                    D.add_arc(i, (i + 2) % 5);
                    for (int k = 0; k < 4; k++) {
                        int l = 5 + 4 * i + k;
                        D.add_arc(i, l);
                        D.add_arc(l, (i + 4) % 5);
                    }
                }
            } else {
                for (int i = 0; i < 7; i++) {
                    for (int st : {1, 2, 4}) D.add_arc(i, (i + st) % 7);
                    for (int k = 0; k < 3; k++) {
                        int l = 7 + 3 * i + k;
                        D.add_arc(i, l);
                        D.add_arc(l, (i + 6) % 7);
                    }
                }
            }
            int n = D.n;
            auto cur = eval_thm21_plus(D, 0);
            int cur_e = cur.sum_deficit;
            int steps = 40000;
            for (int st = 0; st < steps && cur_e > 0; st++) {
                double T = 8.0 * pow(0.05 / 8.0, (double)st / steps);
                int u = rng() % n, v = rng() % (n - 1);
                if (v >= u) v++;
                u128 old_ou = D.out[u], old_iv = D.in[v], old_ov = D.out[v], old_iu = D.in[u];
                bool huv = (D.out[u] >> v) & 1, hvu = (D.out[v] >> u) & 1;
                if (huv) { D.del_arc(u, v); if (rng() & 1) D.add_arc(v, u); }
                else if (hvu) { D.del_arc(v, u); if (rng() & 1) D.add_arc(u, v); }
                else { D.add_arc(u, v); }
                if (D.out[u] == 0 || D.in[u] == 0 || D.out[v] == 0 || D.in[v] == 0) {
                    D.out[u] = old_ou; D.in[v] = old_iv; D.out[v] = old_ov; D.in[u] = old_iu;
                    continue;
                }
                auto nxt = eval_thm21_plus(D, 0);
                int ne = nxt.sum_deficit;
                if (ne <= cur_e || uniform_real_distribution<>(0, 1)(rng) < exp(-(ne - cur_e) / T)) {
                    cur_e = ne;
                    if (ne < best_e) { best_e = ne; best_m = nxt.min_margin; best_fc = nxt.fail_cnt; }
                } else {
                    D.out[u] = old_ou; D.in[v] = old_iv; D.out[v] = old_ov; D.in[u] = old_iu;
                }
            }
        }
        cout << (mode_init == 0 ? "C5_25" : "P7_28") << ": best sum_deficit=" << best_e
             << " fail_cnt=" << best_fc << " min_margin=" << best_m << "\n";
    }
    return 0;
}
