#include <bits/stdc++.h>
using namespace std;

using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1ULL << v); in[v] |= (1ULL << u); } }
    void del_arc(int u, int v) { out[u] &= ~(1ULL << v); in[v] &= ~(1ULL << u); }
};

pair<int, int> eval_thm21_plus(const Digraph& D) {
    int n = D.n;
    u64 all = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    int parity = (n % 2 == 0) ? 1 : 0;
    int sum_def = 0, min_m = 1e9;
    for (int v = 0; v < n; v++) {
        int dv = __builtin_popcountll(D.out[v]);
        if (dv == 0) continue;
        u64 J = all & ~(D.out[v] | (1ULL << v));
        u64 Sv = 0, tmp = J;
        while (tmp) {
            int u = __builtin_ctzll(tmp); tmp &= tmp - 1;
            if ((D.in[u] & J) == 0) Sv |= (1ULL << u);
        }
        u64 Jrem = J;
        int q0 = 0, r0 = 0;
        while (true) {
            int pick = -1;
            u64 t = Jrem;
            while (t) {
                int u = __builtin_ctzll(t); t &= t - 1;
                if ((D.in[u] & Jrem) == 0 && (D.out[u] & Jrem)) { pick = u; break; }
            }
            if (pick == -1) break;
            u64 rem = (1ULL << pick) | (D.out[pick] & Jrem);
            q0++; r0 += __builtin_popcountll(rem); Jrem &= ~rem;
        }
        int s_iso = 0, i_cov = 0;
        u64 t = Jrem;
        while (t) {
            int u = __builtin_ctzll(t); t &= t - 1;
            if ((D.in[u] & Jrem) == 0) {
                if (Sv & (1ULL << u)) s_iso++;
                else i_cov++;
            }
        }
        int m = s_iso - (dv + 2 + (r0 - 2 * q0) + i_cov + parity);
        min_m = min(min_m, m);
        if (m < 0) sum_def += -m;
    }
    return {sum_def, min_m};
}

Digraph make_G333_plus(int extra) {
    int n = 36 + extra;
    Digraph D(n);
    auto hub = [&](int c, int j) { return c * 3 + j; };
    auto leaf = [&](int c, int j, int t) { return 9 + (c * 3 + j) * 3 + t; };
    for (int c = 0; c < 3; c++) {
        int cn = (c + 1) % 3;
        for (int j = 0; j < 3; j++) {
            int h = hub(c, j);
            for (int j2 = 0; j2 < 3; j2++) D.add_arc(h, hub(cn, j2));
            for (int t = 0; t < 3; t++) {
                int lf = leaf(c, j, t);
                D.add_arc(h, lf);
                for (int j2 = 0; j2 < 3; j2++) if (j2 != j) D.add_arc(lf, hub(c, j2));
            }
        }
    }
    for (int e = 0; e < extra; e++) {
        int u = 36 + e;
        D.add_arc(hub(e % 3, 0), u);
        D.add_arc(u, hub(e % 3, 1));
        D.add_arc(u, hub(e % 3, 2));
    }
    return D;
}

int main() {
    mt19937_64 rng(2026120499ULL);
    cout << "=== 1. SA on Oriented Sink-Free Delta+ <= 6 (n = 25, 31, 35, 37, 41, 45) ===\n";
    for (int n : {25, 31, 35, 37, 41, 45}) {
        int best_def = 1e9, best_min = -1e9;
        for (int trial = 0; trial < 8; trial++) {
            Digraph D(n);
            if (n == 37 && trial < 4) {
                D = make_G333_plus(1);
                D.del_arc(0, 9);
            } else {
                for (int i = 0; i < n; i++) {
                    int target_d = 1 + (rng() % 6);
                    for (int tries = 0; tries < 20 && __builtin_popcountll(D.out[i]) < target_d; tries++) {
                        int j = rng() % n;
                        if (j != i && !((D.out[j] >> i) & 1)) D.add_arc(i, j);
                    }
                }
                for (int i = 0; i < n; i++) {
                    if (D.out[i] == 0) {
                        for (int j = 0; j < n; j++)
                            if (j != i && !((D.out[j] >> i) & 1)) { D.add_arc(i, j); break; }
                    }
                    if (D.in[i] == 0) {
                        for (int j = 0; j < n; j++)
                            if (j != i && !((D.out[i] >> j) & 1) && __builtin_popcountll(D.out[j]) < 6) {
                                D.add_arc(j, i); break;
                            }
                    }
                }
            }
            auto cur = eval_thm21_plus(D);
            int steps = 25000;
            for (int st = 0; st < steps && cur.first > 0; st++) {
                double T = 6.0 * pow(0.05 / 6.0, (double)st / steps);
                int u = rng() % n, v = rng() % (n - 1);
                if (v >= u) v++;
                u64 oou = D.out[u], oiv = D.in[v], oov = D.out[v], oiu = D.in[u];
                bool huv = (D.out[u] >> v) & 1, hvu = (D.out[v] >> u) & 1;
                if (huv) {
                    D.del_arc(u, v);
                    if ((rng() & 1) && __builtin_popcountll(D.out[v]) < 6) D.add_arc(v, u);
                } else if (hvu) {
                    D.del_arc(v, u);
                    if ((rng() & 1) && __builtin_popcountll(D.out[u]) < 6) D.add_arc(u, v);
                } else {
                    if (__builtin_popcountll(D.out[u]) < 6) D.add_arc(u, v);
                    else continue;
                }
                if (D.out[u] == 0 || D.in[u] == 0 || D.out[v] == 0 || D.in[v] == 0) {
                    D.out[u] = oou; D.in[v] = oiv; D.out[v] = oov; D.in[u] = oiu;
                    continue;
                }
                auto nxt = eval_thm21_plus(D);
                if (nxt.first <= cur.first || uniform_real_distribution<>(0, 1)(rng) < exp(-(nxt.first - cur.first) / T)) {
                    cur = nxt;
                    if (cur.first < best_def) { best_def = cur.first; best_min = cur.second; }
                } else {
                    D.out[u] = oou; D.in[v] = oiv; D.out[v] = oov; D.in[u] = oiu;
                }
            }
            if (cur.first < best_def) { best_def = cur.first; best_min = cur.second; }
        }
        cout << "Delta+<=6, n=" << n << ": best sum_deficit=" << best_def << " (min_margin=" << best_min << ")\n";
    }
    auto G333 = make_G333_plus(0);
    auto r333 = eval_thm21_plus(G333);
    cout << "\nG(3,3,3) (n=36, Delta+=6): sum_deficit=" << r333.first << " min_margin=" << r333.second << "\n";
    return 0;
}
