#include <bits/stdc++.h>
using namespace std;

// SA search for odd-order oriented sink-free Delta^- <= 7 digraphs
// minimizing deficit of Full Theorem 2.1+ and (S_iso u I_cov) Clean-Dom.
// Uses uint64_t bitsets (n <= 64).

struct Graph {
    int n;
    uint64_t out[64], in[64];
};

inline int popcnt(uint64_t x) { return __builtin_popcountll(x); }

// Compute total deficit across all vertices for Full Thm 2.1+ + Clean-Dom
int evaluate(const Graph &g, int &thm21_def, int &cd_fails, int &din_viol, int &sf_viol) {
    int n = g.n;
    int e = (n % 2 == 0) ? 1 : 0;
    uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    thm21_def = 0;
    cd_fails = 0;
    din_viol = 0;
    sf_viol = 0;
    for (int v = 0; v < n; v++) {
        int di = popcnt(g.in[v]);
        int do_ = popcnt(g.out[v]);
        if (di == 0) sf_viol++;
        if (do_ == 0) sf_viol++;
        if (di > 7) din_viol += (di - 7);
    }
    if (sf_viol > 0 || din_viol > 0) {
        return 1000 * (sf_viol + din_viol) + 500;
    }
    for (int v = 0; v < n; v++) {
        uint64_t Npv = g.out[v];
        int dout = popcnt(Npv);
        uint64_t rem = all & ~(Npv | (1ULL << v));
        uint64_t Q0 = 0, R0 = 0;
        while (true) {
            int pick = -1;
            uint64_t t = rem;
            while (t) {
                int x = __builtin_ctzll(t);
                t &= t - 1;
                if ((g.in[x] & rem) == 0 && (g.out[x] & rem) != 0) {
                    pick = x;
                    break;
                }
            }
            if (pick == -1) break;
            Q0 |= (1ULL << pick);
            uint64_t del = (1ULL << pick) | (g.out[pick] & rem);
            R0 |= del;
            rem &= ~del;
        }
        uint64_t S_iso = 0, I_cov = 0;
        uint64_t t = rem;
        while (t) {
            int x = __builtin_ctzll(t);
            t &= t - 1;
            if ((g.in[x] & rem) == 0) {
                if ((g.in[x] & R0) != 0) I_cov |= (1ULL << x);
                else S_iso |= (1ULL << x);
            }
        }
        int req = dout + 2 + e + (popcnt(R0) - 2 * popcnt(Q0)) + popcnt(I_cov);
        int margin = popcnt(S_iso) - req;
        if (margin < 0) thm21_def += (-margin);

        uint64_t outU = 0;
        uint64_t U = S_iso | I_cov;
        while (U) {
            int u = __builtin_ctzll(U);
            U &= U - 1;
            outU |= g.out[u];
        }
        if ((Npv & ~outU) == 0) cd_fails++;
    }
    return thm21_def + 3 * cd_fails;
}

int main() {
    mt19937_64 rng(20261204ULL);
    vector<int> ns = {19, 25, 29, 31, 35, 39};
    int global_best = 1e9;
    int total_evals = 0;

    for (int n : ns) {
        int best_n = 1e9, best_t21 = 1e9, best_cd = 1e9;
        for (int trial = 0; trial < 12; trial++) {
            Graph g;
            g.n = n;
            memset(g.out, 0, sizeof(g.out));
            memset(g.in, 0, sizeof(g.in));
            // Seed: hub-leaf structure (k hubs + leaves) or random oriented Delta^-<=7
            if (trial < 8) {
                int k = max(5, n / 5);
                if (k % 2 == 0) k++;
                int rem_l = n - k;
                // Hub cycle + chord
                for (int i = 0; i < k; i++) {
                    int a = (i + 1) % k, b = (i + 2) % k;
                    g.out[i] |= (1ULL << a) | (1ULL << b);
                    g.in[a] |= (1ULL << i);
                    g.in[b] |= (1ULL << i);
                }
                for (int j = 0; j < rem_l; j++) {
                    int u = k + j;
                    int h = j % k;
                    int tgt = (h + 3) % k;
                    g.out[h] |= (1ULL << u); g.in[u] |= (1ULL << h);
                    g.out[u] |= (1ULL << tgt); g.in[tgt] |= (1ULL << u);
                    if (trial >= 4 && popcnt(g.in[(h + 4) % k]) < 7) {
                        int tgt2 = (h + 4) % k;
                        g.out[u] |= (1ULL << tgt2); g.in[tgt2] |= (1ULL << u);
                    }
                }
            } else {
                // Random oriented with d_in in [1..7], d_out >= 1
                for (int i = 0; i < n; i++) {
                    int j = (i + 1) % n;
                    g.out[i] |= (1ULL << j);
                    g.in[j] |= (1ULL << i);
                }
                for (int e_add = 0; e_add < 2 * n; e_add++) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v || ((g.out[u] >> v) & 1) || ((g.out[v] >> u) & 1)) continue;
                    if (popcnt(g.in[v]) >= 7) continue;
                    g.out[u] |= (1ULL << v); g.in[v] |= (1ULL << u);
                }
            }

            int t21, cd, dv, sf;
            int cur = evaluate(g, t21, cd, dv, sf);
            total_evals++;
            double temp = 4.0;
            for (int step = 0; step < 3000; step++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                bool has_uv = (g.out[u] >> v) & 1;
                bool has_vu = (g.out[v] >> u) & 1;
                int op = 0; // 1=add uv, 2=del uv, 3=flip uv->vu
                if (!has_uv && !has_vu) {
                    if (popcnt(g.in[v]) >= 7) continue;
                    op = 1;
                    g.out[u] |= (1ULL << v); g.in[v] |= (1ULL << u);
                } else if (has_uv) {
                    if ((rng() & 1) && popcnt(g.out[u]) > 1 && popcnt(g.in[v]) > 1) {
                        op = 2;
                        g.out[u] &= ~(1ULL << v); g.in[v] &= ~(1ULL << u);
                    } else if (popcnt(g.out[u]) > 1 && popcnt(g.in[v]) > 1 && popcnt(g.in[u]) < 7) {
                        op = 3;
                        g.out[u] &= ~(1ULL << v); g.in[v] &= ~(1ULL << u);
                        g.out[v] |= (1ULL << u); g.in[u] |= (1ULL << v);
                    } else continue;
                } else continue;

                int nt21, ncd, ndv, nsf;
                int nxt = evaluate(g, nt21, ncd, ndv, nsf);
                total_evals++;
                int diff = nxt - cur;
                if (diff <= 0 || exp(-diff / temp) > (double)(rng() % 10000) / 10000.0) {
                    cur = nxt; t21 = nt21; cd = ncd;
                    if (cur < best_n) { best_n = cur; best_t21 = t21; best_cd = cd; }
                    if (cur == 0) {
                        cout << "FOUND ZERO-DEFICIT WITNESS at n=" << n << "!\n";
                        return 0;
                    }
                } else {
                    // revert
                    if (op == 1) {
                        g.out[u] &= ~(1ULL << v); g.in[v] &= ~(1ULL << u);
                    } else if (op == 2) {
                        g.out[u] |= (1ULL << v); g.in[v] |= (1ULL << u);
                    } else if (op == 3) {
                        g.out[v] &= ~(1ULL << u); g.in[u] &= ~(1ULL << v);
                        g.out[u] |= (1ULL << v); g.in[v] |= (1ULL << u);
                    }
                }
                temp *= 0.9992;
            }
        }
        if (best_n < global_best) global_best = best_n;
        cout << "n=" << n << ": best_score=" << best_n
             << " (thm21+_def=" << best_t21 << ", cd_fails=" << best_cd << ")\n";
    }
    cout << "TOTAL_EVALS=" << total_evals << ", GLOBAL_BEST=" << global_best << "\n";
    return 0;
}
