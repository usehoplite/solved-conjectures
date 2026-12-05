#include <bits/stdc++.h>
using namespace std;

inline int N1_closed(const vector<int>& adj, int mask) {
    int res = mask, m = mask;
    while (m) {
        int lsb = m & -m;
        int u = __builtin_ctz(lsb);
        res |= adj[u];
        m ^= lsb;
    }
    return res;
}

inline int N2_closed(const vector<int>& adj, int mask) {
    return N1_closed(adj, N1_closed(adj, mask));
}

inline bool is_indep(const vector<int>& adj, int mask) {
    int m = mask;
    while (m) {
        int lsb = m & -m;
        int u = __builtin_ctz(lsb);
        if (adj[u] & mask) return false;
        m ^= lsb;
    }
    return true;
}

bool is_okp(const vector<int>& adj, int T) {
    for (int sub = T; sub > 0; sub = (sub - 1) & T) {
        bool ok = false;
        for (int k = sub; k > 0; k = (k - 1) & sub) {
            if (is_indep(adj, k) && ((N1_closed(adj, k) & sub) == sub)) {
                ok = true;
                break;
            }
        }
        if (!ok) return false;
    }
    return true;
}

bool has_qk_covering_T(const vector<int>& adj, int T) {
    int n = (int)adj.size();
    int full = (1 << n) - 1;
    for (int m = 1; m <= full; ++m) {
        if (!is_indep(adj, m)) continue;
        int n1 = N1_closed(adj, m);
        if ((n1 & T) != T) continue;
        if (N1_closed(adj, n1) == full) return true;
    }
    return false;
}

void test_okp_support_100cov() {
    cout << "=== Target 2B: Adversarial Search for OKP-Support 100%-Coverage ===" << endl;
    mt19937_64 rng(273001);
    int fails = 0;

    for (int n = 4; n <= 9; ++n) {
        int trials = (n <= 7) ? 50000 : 15000;
        for (int t = 0; t < trials; ++t) {
            vector<int> adj(n, 0);
            adj[0] |= (1 << 1);
            adj[1] |= (1 << 0);
            int p_arc = (t % 3 == 0) ? 50 : ((t % 3 == 1) ? 35 : 65);
            bool allow_digons_out = (t % 2 == 0);
            for (int u = 0; u < n; ++u) {
                for (int v = u + 1; v < n; ++v) {
                    if (u == 0 && v == 1) continue;
                    if (allow_digons_out) {
                        if ((int)(rng() % 100) < p_arc) adj[u] |= (1 << v);
                        if ((int)(rng() % 100) < p_arc) adj[v] |= (1 << u);
                    } else {
                        int r = rng() % 100;
                        if (r < p_arc) adj[u] |= (1 << v);
                        else if (r < 2 * p_arc && r < 100) adj[v] |= (1 << u);
                    }
                }
            }
            if (!has_qk_covering_T(adj, 3)) {
                cout << "COUNTEREXAMPLE FOUND for T=C2 (digon), n=" << n << ": adj=[";
                for (int i = 0; i < n; ++i) cout << adj[i] << (i + 1 < n ? "," : "");
                cout << "]" << endl;
                fails++;
                if (fails >= 5) return;
            }
        }
    }
    cout << "T=C2 (digon) n=4..9: fails=" << fails << endl;

    for (int n = 5; n <= 9; ++n) {
        int trials = (n <= 7) ? 50000 : 15000;
        for (int t = 0; t < trials; ++t) {
            vector<int> adj(n, 0);
            adj[0] |= (1 << 1);
            adj[1] |= (1 << 2);
            adj[2] |= (1 << 3);
            adj[3] |= (1 << 0);
            int p_arc = (t % 3 == 0) ? 50 : ((t % 3 == 1) ? 35 : 65);
            bool allow_digons_out = (t % 2 == 0);
            for (int u = 0; u < n; ++u) {
                for (int v = u + 1; v < n; ++v) {
                    if (u < 4 && v < 4) continue;
                    if (allow_digons_out) {
                        if ((int)(rng() % 100) < p_arc) adj[u] |= (1 << v);
                        if ((int)(rng() % 100) < p_arc) adj[v] |= (1 << u);
                    } else {
                        int r = rng() % 100;
                        if (r < p_arc) adj[u] |= (1 << v);
                        else if (r < 2 * p_arc && r < 100) adj[v] |= (1 << u);
                    }
                }
            }
            if (!has_qk_covering_T(adj, 15)) {
                cout << "COUNTEREXAMPLE FOUND for T=C4, n=" << n << ": adj=[";
                for (int i = 0; i < n; ++i) cout << adj[i] << (i + 1 < n ? "," : "");
                cout << "]" << endl;
                fails++;
                if (fails >= 5) return;
            }
        }
    }
    cout << "T=C4 n=5..9: fails=" << fails << endl;

    for (int n = 5; n <= 9; ++n) {
        int trials = (n <= 7) ? 30000 : 10000;
        for (int t = 0; t < trials; ++t) {
            vector<int> adj(n, 0);
            int tsz = 3 + (t % 3);
            if (tsz >= n) tsz = n - 1;
            int T = (1 << tsz) - 1;
            if (t % 4 == 0 && tsz == 3) {
                adj[0] = 6; adj[1] = 5; adj[2] = 3;
            } else {
                for (int u = 0; u < tsz; ++u) {
                    for (int v = u + 1; v < tsz; ++v) {
                        if ((u % 2) != (v % 2)) {
                            if (rng() % 2) adj[u] |= (1 << v);
                            if (rng() % 2) adj[v] |= (1 << u);
                        }
                    }
                }
            }
            for (int u = 0; u < n; ++u) {
                for (int v = u + 1; v < n; ++v) {
                    if (u < tsz && v < tsz) continue;
                    if (rng() % 2) adj[u] |= (1 << v);
                    if (rng() % 2) adj[v] |= (1 << u);
                }
            }
            if (!has_qk_covering_T(adj, T)) {
                if (is_okp(adj, T)) {
                    cout << "COUNTEREXAMPLE FOUND for general OKP T (size " << tsz << "), n=" << n << ": adj=[";
                    for (int i = 0; i < n; ++i) cout << adj[i] << (i + 1 < n ? "," : "");
                    cout << "]" << endl;
                    fails++;
                    if (fails >= 5) return;
                }
            }
        }
    }
    cout << "General OKP (K3/bipartite) n=5..9: fails=" << fails << endl;
}

void test_repair_qw_cycles() {
    cout << "\n=== Target 3: Adversarial Search for >=4-cycles in repair_qw ===" << endl;
    mt19937_64 rng(273002);
    long long total_graphs = 0;
    long long total_non_qk = 0;
    long long max_steps = 0;
    long long cycles_found = 0;
    long long sub_half = 0;

    for (int n = 8; n <= 15; ++n) {
        int trials = (n <= 11) ? 4000 : 2000;
        for (int t = 0; t < trials; ++t) {
            vector<int> adj(n, 0);
            int full = (1 << n) - 1;
            for (int u = 0; u < n; ++u) {
                for (int v = u + 1; v < n; ++v) {
                    if (rng() & 1) adj[u] |= (1 << v);
                    else adj[v] |= (1 << u);
                }
            }
            vector<int> comp(n, 0);
            int num_del = 2 + (rng() % (n * 2));
            for (int d = 0; d < num_del; ++d) {
                int u = rng() % n, v = rng() % n;
                if (u == v || ((comp[u] >> v) & 1)) continue;
                if (comp[u] & comp[v]) continue;
                comp[u] |= (1 << v);
                comp[v] |= (1 << u);
                adj[u] &= ~(1 << v);
                adj[v] &= ~(1 << u);
            }
            total_graphs++;

            vector<long long> w(n, 1);
            if (t % 2 == 1) {
                for (int i = 0; i < n; ++i) w[i] = 1 + (rng() % 10);
            }
            long long W = 0;
            for (auto x : w) W += x;

            vector<int> Qw(n, 0);
            vector<int> Zx(n, 0);
            for (int x = 0; x < n; ++x) {
                int Tx = comp[x];
                if (Tx == 0) {
                    Qw[x] = (1 << x);
                } else {
                    int best_k = -1;
                    long long best_w = -1;
                    int best_d = -1;
                    int m = Tx;
                    while (m) {
                        int lsb = m & -m;
                        int k = __builtin_ctz(lsb);
                        int cov = (adj[k] & Tx) | (1 << k);
                        long long cw = 0;
                        int cm = cov;
                        while (cm) {
                            int cl = cm & -cm;
                            cw += w[__builtin_ctz(cl)];
                            cm ^= cl;
                        }
                        int cd = __builtin_popcount(adj[k] & Tx);
                        if (cw > best_w || (cw == best_w && cd > best_d)) {
                            best_w = cw; best_d = cd; best_k = k;
                        }
                        m ^= lsb;
                    }
                    Qw[x] = (1 << x) | (1 << best_k);
                }
                Zx[x] = full ^ N2_closed(adj, Qw[x]);
            }

            long long sum_w_cov = 0;
            for (int x = 0; x < n; ++x) {
                int cur = x;
                int seen = 0;
                int steps = 0;
                while (Zx[cur] != 0) {
                    if ((seen >> cur) & 1) {
                        cycles_found++;
                        cout << "CYCLE FOUND at n=" << n << "! x=" << x << " cur=" << cur << " adj=[";
                        for (int i = 0; i < n; ++i) cout << adj[i] << (i + 1 < n ? "," : "");
                        cout << "]" << endl;
                        break;
                    }
                    seen |= (1 << cur);
                    if (steps == 0) total_non_qk++;
                    int Z = Zx[cur];
                    int best_z = -1;
                    long long best_w = -1;
                    int best_d = -1;
                    int m = Z;
                    while (m) {
                        int lsb = m & -m;
                        int z = __builtin_ctz(lsb);
                        int cov = (adj[z] & Z) | (1 << z);
                        long long cw = 0;
                        int cm = cov;
                        while (cm) {
                            int cl = cm & -cm;
                            cw += w[__builtin_ctz(cl)];
                            cm ^= cl;
                        }
                        int cd = __builtin_popcount(adj[z] & Z);
                        if (cw > best_w || (cw == best_w && cd > best_d)) {
                            best_w = cw; best_d = cd; best_z = z;
                        }
                        m ^= lsb;
                    }
                    cur = best_z;
                    steps++;
                }
                if (steps > max_steps) max_steps = steps;
                int cov = N1_closed(adj, Qw[cur]);
                long long cw = 0;
                int cm = cov;
                while (cm) {
                    int cl = cm & -cm;
                    cw += w[__builtin_ctz(cl)];
                    cm ^= cl;
                }
                sum_w_cov += w[x] * cw;
            }
            if (2 * sum_w_cov < W * W) {
                sub_half++;
                if (sub_half <= 3) {
                    cout << "SUB-1/2 AVG FOUND at n=" << n << "! sum=" << sum_w_cov << "/" << W * W << endl;
                }
            }
        }
    }
    cout << "repair_qw search: graphs=" << total_graphs
         << " non_qk=" << total_non_qk
         << " max_steps=" << max_steps
         << " cycles=" << cycles_found
         << " sub_half=" << sub_half << endl;
}

int main() {
    test_okp_support_100cov();
    test_repair_qw_cycles();
    return 0;
}
