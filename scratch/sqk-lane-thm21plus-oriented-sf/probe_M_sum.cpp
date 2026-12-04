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

pair<int, int> eval_M(const Digraph& D) {
    int n = D.n;
    u64 all = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    int sumM = 0, minM = 1e9;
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
        sumM += Mv;
        minM = min(minM, Mv);
    }
    return {sumM, minM};
}

int main() {
    mt19937_64 rng(99999);
    cout << "=== Maximizing sum_v M(v) over Oriented Sink-Free Digraphs ===\n";
    for (int n : {5, 6, 7, 8, 9, 10, 11, 12, 15, 20, 25}) {
        int best_sum = -1e9, best_min = -1e9;
        Digraph best_D(n);
        for (int trial = 0; trial < 12; trial++) {
            Digraph D(n);
            double p = 0.15 + 0.1 * (trial % 4);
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
            auto cur = eval_M(D);
            int steps = 15000;
            for (int st = 0; st < steps; st++) {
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
                auto nxt = eval_M(D);
                int de = nxt.first - cur.first; // maximize sumM
                if (de >= 0 || uniform_real_distribution<>(0, 1)(rng) < exp(de / T)) {
                    cur = nxt;
                    if (cur.first > best_sum) { best_sum = cur.first; best_D = D; }
                    if (cur.second > best_min) best_min = cur.second;
                } else {
                    D.out[u] = oou; D.in[v] = oiv; D.out[v] = oov; D.in[u] = oiu;
                }
            }
        }
        cout << "n=" << n << ": max sumM=" << best_sum << ", max minM=" << best_min << "\n";
        if (best_sum > 0 && n <= 12) {
            cout << "  WITNESS sumM=" << best_sum << " arcs: ";
            for (int i = 0; i < n; i++)
                for (int j = 0; j < n; j++)
                    if ((best_D.out[i] >> j) & 1) cout << i << "->" << j << " ";
            cout << "\n";
        }
    }
    return 0;
}
