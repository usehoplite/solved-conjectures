#include <bits/stdc++.h>
using namespace std;

inline int N1_closed(const int* adj, int mask) {
    int res = mask, m = mask;
    while (m) {
        int lsb = m & -m;
        res |= adj[__builtin_ctz(lsb)];
        m ^= lsb;
    }
    return res;
}

inline int N2_closed(const int* adj, int mask) {
    return N1_closed(adj, N1_closed(adj, mask));
}

int main() {
    cout << "=== Targeted Hunt for >=4-Cycles in repair_qw ===" << endl;
    mt19937_64 rng(273011);
    long long trials_total = 0;
    long long non_qk_total = 0;
    long long cycles = 0;
    long long max_steps = 0;
    long long step3_plus = 0;
    long long sub_half = 0;

    for (int n = 8; n <= 16; ++n) {
        int trials = (n <= 12) ? 20000 : 8000;
        for (int t = 0; t < trials; ++t) {
            int adj[20] = {0};
            int comp[20] = {0};
            int full = (1 << n) - 1;

            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v)
                    if (rng() & 1) adj[u] |= (1 << v);
                    else adj[v] |= (1 << u);

            auto set_arc = [&](int u, int v) {
                adj[u] |= (1 << v); adj[v] &= ~(1 << u);
                comp[u] &= ~(1 << v); comp[v] &= ~(1 << u);
            };
            auto set_nonedge = [&](int u, int v) {
                adj[u] &= ~(1 << v); adj[v] &= ~(1 << u);
                comp[u] |= (1 << v); comp[v] |= (1 << u);
            };
            set_arc(1, 0); set_arc(2, 1); set_arc(3, 2); set_arc(0, 3);
            set_nonedge(0, 2); set_nonedge(1, 3);

            if (t % 2 == 0) {
                for (int v = 4; v < n; ++v) {
                    int r = rng() % 5;
                    if (r == 0) {
                        for (int i = 0; i < 4; ++i) set_arc(i, v);
                    } else if (r == 1) {
                        for (int i = 0; i < 4; ++i) set_arc(v, i);
                    } else if (r == 2) {
                        int i = rng() % 4;
                        if ((comp[i] & comp[v]) == 0) set_nonedge(i, v);
                    }
                }
            }

            int extra = rng() % (n * 2);
            for (int e = 0; e < extra; ++e) {
                int u = rng() % n, v = rng() % n;
                if (u == v || ((comp[u] >> v) & 1)) continue;
                if (u < 4 && v < 4) continue;
                if ((comp[u] & comp[v]) == 0) set_nonedge(u, v);
            }

            trials_total++;
            long long w[20];
            long long W = 0;
            for (int i = 0; i < n; ++i) {
                w[i] = (t % 3 == 0) ? 1 : (1 + (rng() % 20));
                W += w[i];
            }

            int Qw[20], Zx[20];
            for (int x = 0; x < n; ++x) {
                int Tx = comp[x];
                if (Tx == 0) {
                    Qw[x] = (1 << x);
                } else {
                    int best_k = -1, best_d = -1;
                    long long best_w = -1;
                    for (int m = Tx; m; m &= m - 1) {
                        int k = __builtin_ctz(m);
                        int cov = (adj[k] & Tx) | (1 << k);
                        long long cw = 0;
                        for (int cm = cov; cm; cm &= cm - 1) cw += w[__builtin_ctz(cm)];
                        int cd = __builtin_popcount(adj[k] & Tx);
                        if (cw > best_w || (cw == best_w && cd > best_d)) {
                            best_w = cw; best_d = cd; best_k = k;
                        }
                    }
                    Qw[x] = (1 << x) | (1 << best_k);
                }
                Zx[x] = full ^ N2_closed(adj, Qw[x]);
            }

            long long sum_w_cov = 0;
            for (int x = 0; x < n; ++x) {
                int cur = x, seen = 0, steps = 0;
                while (Zx[cur] != 0) {
                    if ((seen >> cur) & 1) {
                        cycles++;
                        if (cycles <= 3) {
                            cout << "CYCLE FOUND! n=" << n << " start=" << x << " hit=" << cur << " adj=[";
                            for (int i = 0; i < n; ++i) cout << adj[i] << (i + 1 < n ? "," : "");
                            cout << "] w=[";
                            for (int i = 0; i < n; ++i) cout << w[i] << (i + 1 < n ? "," : "");
                            cout << "]" << endl;
                        }
                        break;
                    }
                    seen |= (1 << cur);
                    if (steps == 0) non_qk_total++;
                    int Z = Zx[cur];
                    int best_z = -1, best_d = -1;
                    long long best_w = -1;
                    for (int m = Z; m; m &= m - 1) {
                        int z = __builtin_ctz(m);
                        int cov = (adj[z] & Z) | (1 << z);
                        long long cw = 0;
                        for (int cm = cov; cm; cm &= cm - 1) cw += w[__builtin_ctz(cm)];
                        int cd = __builtin_popcount(adj[z] & Z);
                        if (cw > best_w || (cw == best_w && cd > best_d)) {
                            best_w = cw; best_d = cd; best_z = z;
                        }
                    }
                    cur = best_z;
                    steps++;
                }
                if (steps > max_steps) max_steps = steps;
                if (steps >= 3) step3_plus++;
                int cov = N1_closed(adj, Qw[cur]);
                long long cw = 0;
                for (int cm = cov; cm; cm &= cm - 1) cw += w[__builtin_ctz(cm)];
                sum_w_cov += w[x] * cw;
            }
            if (2 * sum_w_cov < W * W) {
                sub_half++;
                if (sub_half <= 3) {
                    cout << "SUB-1/2 AVG! n=" << n << " " << sum_w_cov << "/" << W * W << endl;
                }
            }
        }
    }
    cout << "Targeted 4-cycle hunt: trials=" << trials_total
         << " non_qk=" << non_qk_total
         << " max_steps=" << max_steps
         << " step3_plus=" << step3_plus
         << " cycles=" << cycles
         << " sub_half=" << sub_half << endl;
    return 0;
}
