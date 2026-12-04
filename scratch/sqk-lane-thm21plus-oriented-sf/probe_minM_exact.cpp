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

// Compute M(v) for all v under canonical peeling (mode=0)
pair<int, int> eval_target(const Digraph& D, int target) {
    int n = D.n;
    u64 all = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    int def = 0, minM = 1e9;
    for (int v = 0; v < n; v++) {
        int dv = __builtin_popcountll(D.out[v]);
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
        int Mv = s_iso - dv - (r0 - 2 * q0) - i_cov;
        minM = min(minM, Mv);
        if (Mv < target) def += (target - Mv);
    }
    return {def, minM};
}

int main() {
    // 1. Exhaustive over all oriented source-free sink-free digraphs for n = 3, 4, 5
    cout << "=== 1. Exhaustive n = 3, 4, 5 ===\n";
    for (int n : {3, 4, 5}) {
        int pairs = n * (n - 1) / 2;
        int total = 1;
        for (int i = 0; i < pairs; i++) total *= 3;
        int valid = 0, best_minM = -1e9;
        for (int code = 0; code < total; code++) {
            Digraph D(n);
            int x = code;
            for (int i = 0; i < n; i++) {
                for (int j = i + 1; j < n; j++) {
                    int r = x % 3; x /= 3;
                    if (r == 1) D.add_arc(i, j);
                    else if (r == 2) D.add_arc(j, i);
                }
            }
            bool ok = true;
            for (int i = 0; i < n; i++) if (D.out[i] == 0 || D.in[i] == 0) { ok = false; break; }
            if (!ok) continue;
            valid++;
            auto [def, minM] = eval_target(D, 1);
            best_minM = max(best_minM, minM);
        }
        cout << "n=" << n << ": checked " << valid << " ori sf digraphs, max minM = " << best_minM << "\n";
    }

    // 2. SA minimizing sum max(0, 1 - M(v)) for n = 7..35
    cout << "\n=== 2. SA for minM >= 1 (target=1) on Oriented Sink-Free Digraphs ===\n";
    mt19937_64 rng(777777);
    for (int n : {7, 8, 9, 10, 11, 12, 15, 20, 25, 30, 35}) {
        int best_def = 1e9, best_minM = -1e9;
        for (int trial = 0; trial < 12; trial++) {
            Digraph D(n);
            double p = 0.12 + 0.08 * (trial % 4);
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
            auto cur = eval_target(D, 1);
            int steps = 20000;
            for (int st = 0; st < steps && cur.first > 0; st++) {
                double T = 3.0 * pow(0.02 / 3.0, (double)st / steps);
                int u = rng() % n, v = rng() % (n - 1);
                if (v >= u) v++;
                u64 oou = D.out[u], oiv = D.in[v], oov = D.out[v], oiu = D.in[u];
                bool huv = (D.out[u] >> v) & 1, hvu = (D.out[v] >> u) & 1;
                if (huv) { D.del_arc(u, v); if (rng() & 1) D.add_arc(v, u); }
                else if (hvu) { D.del_arc(v, u); if (rng() & 1) D.add_arc(u, v); }
                else D.add_arc(u, v);
                if (D.out[u] == 0 || D.in[u] == 0 || D.out[v] == 0 || D.in[v] == 0) {
                    D.out[u] = oou; D.in[v] = oiv; D.out[v] = oov; D.in[u] = oiu;
                    continue;
                }
                auto nxt = eval_target(D, 1);
                int de = nxt.first - cur.first;
                if (de <= 0 || uniform_real_distribution<>(0, 1)(rng) < exp(-de / T)) {
                    cur = nxt;
                    if (cur.first < best_def) best_def = cur.first;
                    if (cur.second > best_minM) best_minM = cur.second;
                } else {
                    D.out[u] = oou; D.in[v] = oiv; D.out[v] = oov; D.in[u] = oiu;
                }
            }
            if (cur.first < best_def) best_def = cur.first;
            if (cur.second > best_minM) best_minM = cur.second;
        }
        cout << "n=" << n << ": best def(target=1)=" << best_def << ", best minM=" << best_minM << "\n";
    }
    return 0;
}
