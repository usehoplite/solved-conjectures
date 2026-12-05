#include <iostream>
#include <vector>
#include <random>
#include <algorithm>
#include <numeric>
#include <cassert>
#include <chrono>
#include <set>

using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out;
    vector<uint32_t> in;
    uint32_t K_mask;
};

bool is_indep(const Digraph& D, uint32_t S) {
    uint32_t m = S;
    while (m) {
        int v = __builtin_ctz(m);
        m &= m - 1;
        if (D.out[v] & S) return false;
    }
    return true;
}

uint32_t closed_out(const Digraph& D, uint32_t S) {
    uint32_t res = S;
    uint32_t m = S;
    while (m) {
        int v = __builtin_ctz(m);
        m &= m - 1;
        res |= D.out[v];
    }
    return res;
}

uint32_t two_out(const Digraph& D, uint32_t S) {
    return closed_out(D, closed_out(D, S));
}

bool is_qk(const Digraph& D, uint32_t S) {
    if (!is_indep(D, S)) return false;
    uint32_t all = (1u << D.n) - 1u;
    return two_out(D, S) == all;
}

bool is_strong_p(const Digraph& D, uint32_t Q1, uint32_t Q2) {
    if (Q1 & Q2) return false;
    uint32_t all = (1u << D.n) - 1u;
    if ((closed_out(D, Q1) | closed_out(D, Q2)) != all) return false;
    return is_qk(D, Q1) && is_qk(D, Q2);
}

vector<vector<int>> get_odd_cycles(const Digraph& D) {
    vector<vector<int>> odd_cycles;
    uint32_t H = ((1u << D.n) - 1u) & ~D.K_mask;
    vector<int> state(D.n, 0);
    for (int v = 0; v < D.n; ++v) {
        if (!((H >> v) & 1) || state[v] != 0) continue;
        vector<int> path;
        int cur = v;
        while (cur != -1 && state[cur] == 0) {
            state[cur] = 1;
            path.push_back(cur);
            uint32_t inh = D.in[cur] & H;
            if (inh == 0) cur = -1;
            else cur = __builtin_ctz(inh);
        }
        if (cur != -1 && state[cur] == 1) {
            vector<int> cyc;
            for (int i = (int)path.size() - 1; i >= 0; --i) {
                cyc.push_back(path[i]);
                if (path[i] == cur) break;
            }
            if (cyc.size() % 2 == 1) {
                odd_cycles.push_back(cyc);
            }
        }
        for (int u : path) state[u] = 2;
    }
    return odd_cycles;
}

int check_fixed_or_2B(const Digraph& D, const vector<vector<int>>& odd_cycles) {
    int r = odd_cycles.size();
    uint32_t all = (1u << D.n) - 1u;
    uint32_t H = all & ~D.K_mask;

    vector<vector<int>> even_cycles;
    vector<int> in_cycle(D.n, 0);
    {
        vector<int> state(D.n, 0);
        for (int v = 0; v < D.n; ++v) {
            if (!((H >> v) & 1) || state[v] != 0) continue;
            vector<int> path;
            int cur = v;
            while (cur != -1 && state[cur] == 0) {
                state[cur] = 1;
                path.push_back(cur);
                uint32_t inh = D.in[cur] & H;
                cur = (inh == 0) ? -1 : __builtin_ctz(inh);
            }
            if (cur != -1 && state[cur] == 1) {
                vector<int> cyc;
                for (int i = (int)path.size() - 1; i >= 0; --i) {
                    cyc.push_back(path[i]);
                    if (path[i] == cur) break;
                }
                for (int x : cyc) in_cycle[x] = 1;
                if (cyc.size() % 2 == 0) even_cycles.push_back(cyc);
            }
            for (int u : path) state[u] = 2;
        }
    }

    int best = 0;
    vector<int> idx(r, 0);
    while (true) {
        uint32_t U_mask = 0;
        uint32_t Q_cyc = 0;
        for (int i = 0; i < r; ++i) {
            int L = odd_cycles[i].size();
            int pos = idx[i];
            U_mask |= (1u << odd_cycles[i][pos]);
            for (int step = 1; step < L; step += 2) {
                Q_cyc |= (1u << odd_cycles[i][(pos + step) % L]);
            }
        }
        uint32_t B_mask = 0;
        uint32_t km = D.K_mask;
        while (km) {
            int x = __builtin_ctz(km);
            km &= km - 1;
            if ((D.in[x] & ~U_mask) == 0) {
                B_mask |= (1u << x);
            }
        }

        uint32_t outB = 0;
        {
            uint32_t bm = B_mask;
            while (bm) {
                int x = __builtin_ctz(bm);
                bm &= bm - 1;
                outB |= D.out[x];
            }
        }
        if ((outB & Q_cyc) == 0) {
            uint32_t Q2 = B_mask | Q_cyc;
            for (auto& ec : even_cycles) {
                int L = ec.size();
                uint32_t ec_mask = 0;
                for (int v : ec) ec_mask |= (1u << v);
                uint32_t blocked = ec_mask & outB;
                if (blocked == 0) {
                    for (int s = 0; s < L; s += 2) Q2 |= (1u << ec[s]);
                } else {
                    int start = -1;
                    for (int s = 0; s < L; ++s) if ((blocked >> ec[s]) & 1) { start = s; break; }
                    bool prev_in = false;
                    for (int k = 1; k < L; ++k) {
                        int v = ec[(start + k) % L];
                        if ((blocked >> v) & 1) {
                            prev_in = false;
                        } else if (!prev_in) {
                            Q2 |= (1u << v);
                            prev_in = true;
                        } else {
                            prev_in = false;
                        }
                    }
                }
            }
            uint32_t decided = D.K_mask;
            for (int v = 0; v < D.n; ++v) if (in_cycle[v]) decided |= (1u << v);
            while (decided != all) {
                for (int v = 0; v < D.n; ++v) {
                    if ((decided >> v) & 1) continue;
                    uint32_t inh = D.in[v] & H;
                    if (inh == 0 || (decided & inh)) {
                        if (!((outB >> v) & 1) && (Q2 & inh) == 0) {
                            Q2 |= (1u << v);
                        }
                        decided |= (1u << v);
                    }
                }
            }
            uint32_t Q1 = D.K_mask & ~B_mask;
            if (is_strong_p(D, Q1, Q2)) {
                if (B_mask == 0) return 1;
                best = max(best, 2);
            }
        }

        int d = r - 1;
        while (d >= 0) {
            idx[d]++;
            if (idx[d] < (int)odd_cycles[d].size()) break;
            idx[d] = 0;
            d--;
        }
        if (d < 0) break;
    }
    return best;
}

bool find_any_strong_p(const Digraph& D, uint32_t& outQ1, uint32_t& outQ2) {
    vector<uint32_t> qks;
    uint32_t all = (1u << D.n) - 1u;
    auto dfs = [&](auto& self, int v, uint32_t cur, uint32_t forb) -> void {
        if (v == D.n) {
            if (two_out(D, cur) == all) qks.push_back(cur);
            return;
        }
        if (!((forb >> v) & 1)) {
            self(self, v + 1, cur | (1u << v), forb | D.out[v] | D.in[v]);
        }
        self(self, v + 1, cur, forb);
    };
    dfs(dfs, 0, 0, 0);
    int m = qks.size();
    vector<uint32_t> cov(m);
    for (int i = 0; i < m; ++i) cov[i] = closed_out(D, qks[i]);
    for (int i = 0; i < m; ++i) {
        for (int j = i + 1; j < m; ++j) {
            if ((qks[i] & qks[j]) == 0 && (cov[i] | cov[j]) == all) {
                outQ1 = qks[i];
                outQ2 = qks[j];
                return true;
            }
        }
    }
    return false;
}

bool gen_graph(mt19937& rng, int r, int k_size, bool two_in_reg, Digraph& D) {
    int h_size = 3 * r;
    int n = h_size + k_size;
    D.n = n;
    D.out.assign(n, 0);
    D.in.assign(n, 0);
    D.K_mask = 0;
    for (int i = h_size; i < n; ++i) D.K_mask |= (1u << i);

    auto add_arc = [&](int u, int v) {
        if (u == v) return;
        D.out[u] |= (1u << v);
        D.in[v] |= (1u << u);
    };

    for (int c = 0; c < r; ++c) {
        int b = 3 * c;
        add_arc(b, b + 1);
        add_arc(b + 1, b + 2);
        add_arc(b + 2, b);
    }

    for (int v = 0; v < h_size; ++v) {
        int k = h_size + (rng() % k_size);
        add_arc(k, v);
    }

    for (int k = h_size; k < n; ++k) {
        int deg = two_in_reg ? 2 : (1 + (rng() % 2));
        int u1 = rng() % h_size;
        add_arc(u1, k);
        if (deg == 2) {
            int u2 = rng() % h_size;
            while (u2 == u1) u2 = rng() % h_size;
            add_arc(u2, k);
        }
    }

    for (int v = 0; v < n; ++v) {
        if (D.out[v] == 0) return false;
        if (__builtin_popcount(D.in[v]) == 0 || __builtin_popcount(D.in[v]) > 2) return false;
    }
    return true;
}

int main() {
    mt19937 rng(42);
    int total = 0, fixed_ok = 0, bmove_ok = 0, escaped_2B = 0;
    int escaped_sp_fail = 0;
    vector<Digraph> escapers;

    auto t0 = chrono::steady_clock::now();
    for (int trial = 0; trial < 200000; ++trial) {
        auto now = chrono::steady_clock::now();
        if (chrono::duration_cast<chrono::seconds>(now - t0).count() >= 10) break;
        int r = 1 + (rng() % 3);
        int k_min = max(2, r);
        int k_max = min(18 - 3 * r, 3 * r + 3);
        if (k_max < k_min) continue;
        int k_size = k_min + (rng() % (k_max - k_min + 1));
        bool two_in = (rng() % 2 == 0);
        Digraph D;
        if (!gen_graph(rng, r, k_size, two_in, D)) continue;
        total++;
        auto odd_cycles = get_odd_cycles(D);
        int res = check_fixed_or_2B(D, odd_cycles);
        if (res == 1) fixed_ok++;
        else if (res == 2) bmove_ok++;
        else {
            escaped_2B++;
            if (escapers.size() < 20) escapers.push_back(D);
            if (D.n <= 15) {
                uint32_t q1, q2;
                if (!find_any_strong_p(D, q1, q2)) {
                    escaped_sp_fail++;
                }
            }
        }
    }
    cout << "Total sink-free kernel-admitting Delta^-<=2 tested: " << total << "\n";
    cout << "Fixed-K OK: " << fixed_ok << ", Thm 2.B (B-Move) OK: " << bmove_ok
         << ", Escaped 2.B: " << escaped_2B << ", Strong-P fails (n<=15): " << escaped_sp_fail << "\n";

    cout << "\nSample escapers of Fixed-K + Thm 2.B:\n";
    for (int i = 0; i < min((int)escapers.size(), 5); ++i) {
        auto& D = escapers[i];
        int k_cnt = __builtin_popcount(D.K_mask);
        int h_cnt = D.n - k_cnt;
        cout << "Escaper #" << i << " n=" << D.n << " (H=" << h_cnt << ", K=" << k_cnt << "):\n";
        for (int v = 0; v < D.n; ++v) {
            cout << "  " << v << ((D.K_mask >> v) & 1 ? "(K)" : "(H)") << " ->";
            for (int u = 0; u < D.n; ++u) if ((D.out[v] >> u) & 1) cout << " " << u;
            cout << "\n";
        }
        if (D.n <= 15) {
            uint32_t q1, q2;
            bool ok = find_any_strong_p(D, q1, q2);
            cout << "  Strong-P? " << (ok ? "YES" : "NO");
            if (ok) {
                cout << " Q1={";
                for (int v = 0; v < D.n; ++v) if ((q1 >> v) & 1) cout << v << ",";
                cout << "} Q2={";
                for (int v = 0; v < D.n; ++v) if ((q2 >> v) & 1) cout << v << ",";
                cout << "}";
            }
            cout << "\n";
        }
    }
    return 0;
}
