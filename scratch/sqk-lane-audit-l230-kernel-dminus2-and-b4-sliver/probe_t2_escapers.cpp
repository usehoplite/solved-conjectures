#include <iostream>
#include <vector>
#include <random>
#include <algorithm>
#include <chrono>
#include <cassert>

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
            cur = (inh == 0) ? -1 : __builtin_ctz(inh);
        }
        if (cur != -1 && state[cur] == 1) {
            vector<int> cyc;
            for (int i = (int)path.size() - 1; i >= 0; --i) {
                cyc.push_back(path[i]);
                if (path[i] == cur) break;
            }
            if (cyc.size() % 2 == 1) odd_cycles.push_back(cyc);
        }
        for (int u : path) state[u] = 2;
    }
    return odd_cycles;
}

// Check Thm 3.1 (Fixed-K), Thm 2.B (B-Move), Thm 2.D (Multi-cycle k(u)-Move)
// Returns bitmask: bit0=FixedK, bit1=2B, bit2=2D
int check_l230_theorems(const Digraph& D, const vector<vector<int>>& odd_cycles) {
    int r = odd_cycles.size();
    uint32_t all = (1u << D.n) - 1u;
    uint32_t H = all & ~D.K_mask;

    int mask = 0;
    vector<int> idx(r, 0);
    while (true) {
        uint32_t U_mask = 0;
        uint32_t Q_cyc = 0;
        uint32_t kU_mask = 0;
        for (int i = 0; i < r; ++i) {
            int L = odd_cycles[i].size();
            int pos = idx[i];
            int u = odd_cycles[i][pos];
            U_mask |= (1u << u);
            kU_mask |= (D.in[u] & D.K_mask);
            for (int step = 1; step < L; step += 2) {
                Q_cyc |= (1u << odd_cycles[i][(pos + step) % L]);
            }
        }
        // B(u) = {x in K : in[x] subseteq U_mask}
        uint32_t B_mask = 0;
        uint32_t km = D.K_mask;
        while (km) {
            int x = __builtin_ctz(km);
            km &= km - 1;
            if ((D.in[x] & ~U_mask) == 0) B_mask |= (1u << x);
        }

        // Fixed-K (Thm 3.1)
        if (B_mask == 0 && is_strong_p(D, D.K_mask, Q_cyc)) mask |= 1;
        // Thm 2.B (B-Move)
        if (B_mask != 0 && is_strong_p(D, D.K_mask & ~B_mask, Q_cyc | B_mask)) mask |= 2;
        // Thm 2.D (Multi-cycle k(u)-Move: move k(U_active) where U_active = {u_i : some x in B(u) has u_i -> x})
        uint32_t k_move = 0;
        for (int i = 0; i < r; ++i) {
            int u = odd_cycles[i][idx[i]];
            if (D.out[u] & B_mask) k_move |= (D.in[u] & D.K_mask);
        }
        if (k_move != 0 && is_strong_p(D, D.K_mask & ~k_move, Q_cyc | k_move)) mask |= 4;
        // Also try moving full kU_mask
        if (kU_mask != 0 && is_strong_p(D, D.K_mask & ~kU_mask, Q_cyc | kU_mask)) mask |= 4;

        int d = r - 1;
        while (d >= 0) {
            idx[d]++;
            if (idx[d] < (int)odd_cycles[d].size()) break;
            idx[d] = 0;
            d--;
        }
        if (d < 0) break;
    }
    return mask;
}

// Check if a general 2-partition K = K1 U K2 with greedy H1, H2 works!
bool check_kcyc_split_2C(const Digraph& D, const vector<vector<int>>& odd_cycles) {
    // Thm 2.C: split K_cyc into K1, K2 and put non-clashing cycle vertices in Q1, Q2
    // Specifically, test if ANY partition K = K1 U K2 where Q1 = K1 U H1, Q2 = K2 U H2
    // has H1, H2 chosen ONLY from vertices not in N^+(K_i) and not in N^-(K_i)
    int k_cnt = __builtin_popcount(D.K_mask);
    if (k_cnt > 12) return false;
    vector<int> K_verts;
    for (int v = 0; v < D.n; ++v) if ((D.K_mask >> v) & 1) K_verts.push_back(v);
    uint32_t all = (1u << D.n) - 1u;
    uint32_t H = all & ~D.K_mask;

    for (uint32_t s = 1; s < (1u << (k_cnt - 1)); ++s) {
        uint32_t K1 = 0, K2 = 0;
        for (int i = 0; i < k_cnt; ++i) {
            if ((s >> i) & 1) K1 |= (1u << K_verts[i]);
            else K2 |= (1u << K_verts[i]);
        }
        // Build greedy H1 in H \ N^\pm(K1) and H2 in H \ N^\pm(K2)
        auto build_greedy = [&](uint32_t Ki) -> uint32_t {
            uint32_t forb = Ki;
            uint32_t km = Ki;
            while (km) {
                int x = __builtin_ctz(km);
                km &= km - 1;
                forb |= D.out[x] | D.in[x];
            }
            uint32_t avail = H & ~forb;
            // On each odd cycle, take greedy independent set in avail starting after forbidden vertices
            uint32_t Hi = 0;
            for (auto& cyc : odd_cycles) {
                int L = cyc.size();
                int start = -1;
                for (int i = 0; i < L; ++i) if (!((avail >> cyc[i]) & 1)) { start = i; break; }
                if (start == -1) {
                    // Whole cycle is available: skip cyc[0], take 1, 3, ...
                    for (int step = 1; step < L; step += 2) Hi |= (1u << cyc[step]);
                } else {
                    bool prev = false;
                    for (int k = 1; k < L; ++k) {
                        int v = cyc[(start + k) % L];
                        if (!((avail >> v) & 1)) {
                            prev = false;
                        } else if (!prev) {
                            Hi |= (1u << v);
                            prev = true;
                        } else {
                            prev = false;
                        }
                    }
                }
            }
            return Ki | Hi;
        };
        uint32_t Q1 = build_greedy(K1);
        uint32_t Q2 = build_greedy(K2);
        if (is_strong_p(D, Q1, Q2)) return true;
    }
    return false;
}

bool gen_multi_c3(mt19937& rng, int r, int k_size, bool force_blocked, Digraph& D) {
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
    if (force_blocked && k_size >= 3) {
        add_arc(0, h_size);
        add_arc(1, h_size + 1);
        add_arc(2, h_size + 2);
        for (int k = h_size + 3; k < n; ++k) {
            int deg = 1 + (rng() % 2);
            int u1 = rng() % h_size;
            add_arc(u1, k);
            if (deg == 2) {
                int u2 = rng() % h_size;
                if (u2 != u1) add_arc(u2, k);
            }
        }
    } else {
        for (int k = h_size; k < n; ++k) {
            int deg = 1 + (rng() % 2);
            int u1 = rng() % h_size;
            add_arc(u1, k);
            if (deg == 2) {
                int u2 = rng() % h_size;
                if (u2 != u1) add_arc(u2, k);
            }
        }
    }
    for (int v = 0; v < n; ++v) {
        if (D.out[v] == 0) return false;
        int d = __builtin_popcount(D.in[v]);
        if (d == 0 || d > 2) return false;
    }
    return true;
}

int main() {
    mt19937 rng(999);
    int total = 0, closed_31 = 0, closed_2B = 0, closed_2D = 0, closed_2C_greedy = 0, escaped_all = 0;
    vector<Digraph> escapers;

    auto t0 = chrono::steady_clock::now();
    for (int trial = 0; trial < 300000; ++trial) {
        auto now = chrono::steady_clock::now();
        if (chrono::duration_cast<chrono::seconds>(now - t0).count() >= 10) break;
        int r = 1 + (rng() % 3); // 1, 2, 3
        int k_min = max(2, r);
        int k_max = min(18 - 3 * r, 3 * r + 3);
        if (k_max < k_min) continue;
        int k_size = k_min + (rng() % (k_max - k_min + 1));
        bool fb = (rng() % 2 == 0);
        Digraph D;
        if (!gen_multi_c3(rng, r, k_size, fb, D)) continue;
        total++;
        auto odd_cycles = get_odd_cycles(D);
        int m = check_l230_theorems(D, odd_cycles);
        if (m & 1) { closed_31++; continue; }
        if (m & 2) { closed_2B++; continue; }
        if (m & 4) { closed_2D++; continue; }
        if (check_kcyc_split_2C(D, odd_cycles)) { closed_2C_greedy++; continue; }
        escaped_all++;
        if (escapers.size() < 10) escapers.push_back(D);
    }
    cout << "Tested " << total << " multi-C3 sink-free kernel-admitting Delta^-<=2 SF digraphs:\n";
    cout << "  Closed by Thm 3.1 (Fixed-K):         " << closed_31 << "\n";
    cout << "  Closed by Thm 2.B (B-Move):          " << closed_2B << "\n";
    cout << "  Closed by Thm 2.D (k(u)-Move):       " << closed_2D << "\n";
    cout << "  Closed by Thm 2.C (Greedy K-Split):  " << closed_2C_greedy << "\n";
    cout << "  Escaped ALL FOUR:                    " << escaped_all << "\n";
    for (size_t i = 0; i < min((size_t)3, escapers.size()); ++i) {
        auto& D = escapers[i];
        cout << "\nEscaper #" << i << " n=" << D.n << ":\n";
        for (int v = 0; v < D.n; ++v) {
            cout << "  " << v << ((D.K_mask >> v) & 1 ? "(K)" : "(H)") << " ->";
            for (int u = 0; u < D.n; ++u) if ((D.out[v] >> u) & 1) cout << " " << u;
            cout << "\n";
        }
    }
    return 0;
}
