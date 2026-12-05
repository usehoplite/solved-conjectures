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

// Find all cycles of H (odd and even)
void get_cycles(const Digraph& D, vector<vector<int>>& odd_c, vector<vector<int>>& even_c, vector<int>& in_cyc) {
    odd_c.clear(); even_c.clear();
    in_cyc.assign(D.n, 0);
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
            for (int x : cyc) in_cyc[x] = 1;
            if (cyc.size() % 2 == 1) odd_c.push_back(cyc);
            else even_c.push_back(cyc);
        }
        for (int u : path) state[u] = 2;
    }
}

// Build greedy H_sub inside (H \ forb_mask)
uint32_t greedy_in_H(const Digraph& D, uint32_t forb_mask,
                     const vector<vector<int>>& odd_c, const vector<vector<int>>& even_c,
                     const vector<int>& in_cyc) {
    uint32_t all = (1u << D.n) - 1u;
    uint32_t H = all & ~D.K_mask;
    uint32_t avail = H & ~forb_mask;
    uint32_t res = 0;

    auto do_cyc = [&](const vector<int>& cyc) {
        int L = cyc.size();
        int start = -1;
        for (int i = 0; i < L; ++i) {
            if (!((avail >> cyc[i]) & 1)) { start = i; break; }
        }
        if (start == -1) {
            // Whole cycle available
            if (L % 2 == 0) {
                for (int s = 0; s < L; s += 2) res |= (1u << cyc[s]);
            } else {
                for (int s = 1; s < L; s += 2) res |= (1u << cyc[s]);
            }
        } else {
            bool prev = false;
            for (int k = 1; k < L; ++k) {
                int v = cyc[(start + k) % L];
                if (!((avail >> v) & 1)) {
                    prev = false;
                } else if (!prev) {
                    res |= (1u << v);
                    prev = true;
                } else {
                    prev = false;
                }
            }
        }
    };
    for (auto& c : odd_c) do_cyc(c);
    for (auto& c : even_c) do_cyc(c);

    uint32_t decided = D.K_mask;
    for (int v = 0; v < D.n; ++v) if (in_cyc[v]) decided |= (1u << v);
    while (decided != all) {
        for (int v = 0; v < D.n; ++v) {
            if ((decided >> v) & 1) continue;
            uint32_t inh = D.in[v] & H;
            if (inh == 0 || (decided & inh)) {
                if (((avail >> v) & 1) && (res & inh) == 0) {
                    res |= (1u << v);
                }
                decided |= (1u << v);
            }
        }
    }
    return res;
}

// Test Universal B(u)-Absorption + Greedy H1 across all skip tuples u
bool test_b_absorb(const Digraph& D) {
    vector<vector<int>> odd_c, even_c;
    vector<int> in_cyc;
    get_cycles(D, odd_c, even_c, in_cyc);
    int r = odd_c.size();
    if (r == 0) {
        uint32_t H2 = greedy_in_H(D, 0, odd_c, even_c, in_cyc);
        assert(is_strong_p(D, D.K_mask, H2));
        return true;
    }

    vector<int> idx(r, 0);
    while (true) {
        uint32_t U_mask = 0;
        for (int i = 0; i < r; ++i) U_mask |= (1u << odd_c[i][idx[i]]);

        uint32_t B_mask = 0;
        uint32_t km = D.K_mask;
        while (km) {
            int x = __builtin_ctz(km);
            km &= km - 1;
            if ((D.in[x] & ~U_mask) == 0) B_mask |= (1u << x);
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
        uint32_t F = outB | U_mask;
        uint32_t H2 = greedy_in_H(D, F, odd_c, even_c, in_cyc);
        uint32_t Q2 = B_mask | H2;
        // Assert Universal B(u)-Absorption Lemma!
        assert(is_qk(D, Q2));

        uint32_t K1 = D.K_mask & ~B_mask;
        uint32_t forb1 = H2;
        {
            uint32_t m = K1;
            while (m) {
                int x = __builtin_ctz(m);
                m &= m - 1;
                forb1 |= D.out[x] | D.in[x];
            }
        }
        uint32_t H1 = greedy_in_H(D, forb1, odd_c, even_c, in_cyc);
        uint32_t Q1 = K1 | H1;
        if (is_strong_p(D, Q1, Q2)) return true;

        int d = r - 1;
        while (d >= 0) {
            idx[d]++;
            if (idx[d] < (int)odd_c[d].size()) break;
            idx[d] = 0;
            d--;
        }
        if (d < 0) break;
    }
    return false;
}

bool gen_general(mt19937& rng, int h_size, int k_size, Digraph& D) {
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
    for (int v = 0; v < h_size; ++v) {
        int inh = (rng() % 100 < 85) ? (rng() % h_size) : -1;
        if (inh == v) inh = -1;
        if (inh != -1) add_arc(inh, v);
        int k1 = h_size + (rng() % k_size);
        add_arc(k1, v);
        if (inh == -1 && (rng() % 2 == 0) && k_size >= 2) {
            int k2 = h_size + (rng() % k_size);
            if (k2 != k1) add_arc(k2, v);
        }
    }
    for (int k = h_size; k < n; ++k) {
        int deg = (rng() % 100 < 60) ? 2 : 1;
        int u1 = rng() % h_size;
        add_arc(u1, k);
        if (deg == 2 && h_size >= 2) {
            int u2 = rng() % h_size;
            if (u2 != u1) add_arc(u2, k);
        }
    }
    for (int v = 0; v < n; ++v) {
        if (D.out[v] == 0) return false;
        int d = __builtin_popcount(D.in[v]);
        if (d == 0 || d > 2) return false;
    }
    return true;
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
    mt19937 rng(314159);
    int total = 0, closed = 0, failed = 0;
    vector<Digraph> fails;
    auto t0 = chrono::steady_clock::now();
    for (int trial = 0; trial < 300000; ++trial) {
        auto now = chrono::steady_clock::now();
        if (chrono::duration_cast<chrono::seconds>(now - t0).count() >= 8) break;
        Digraph D;
        bool ok;
        if (trial % 2 == 0) {
            int r = 1 + (rng() % 3);
            int k_min = max(2, r);
            int k_max = min(18 - 3 * r, 3 * r + 3);
            if (k_max < k_min) continue;
            int k_size = k_min + (rng() % (k_max - k_min + 1));
            ok = gen_multi_c3(rng, r, k_size, (rng() % 2 == 0), D);
        } else {
            int h_size = 3 + (rng() % 10);
            int k_size = 2 + (rng() % min(8, 18 - h_size));
            ok = gen_general(rng, h_size, k_size, D);
        }
        if (!ok) continue;
        total++;
        if (test_b_absorb(D)) closed++;
        else {
            failed++;
            if (fails.size() < 5) fails.push_back(D);
        }
    }
    cout << "Universal B(u)-Absorption + Greedy H1 tested on " << total << " digraphs:\n";
    cout << "  Universal B(u)-Absorption Q2 assertion: 100% PASSED!\n";
    cout << "  Closed Strong-P: " << closed << "/" << total << ", Failed: " << failed << "\n";
    for (size_t i = 0; i < fails.size(); ++i) {
        auto& D = fails[i];
        cout << "\nFail #" << i << " n=" << D.n << ":\n";
        for (int v = 0; v < D.n; ++v) {
            cout << "  " << v << ((D.K_mask >> v) & 1 ? "(K)" : "(H)") << " ->";
            for (int u = 0; u < D.n; ++u) if ((D.out[v] >> u) & 1) cout << " " << u;
            cout << "\n";
        }
    }
    return 0;
}
