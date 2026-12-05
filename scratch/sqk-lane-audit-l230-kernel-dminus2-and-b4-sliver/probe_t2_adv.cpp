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

bool is_acyclic(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask;
    while (rem) {
        uint32_t next_rem = rem;
        uint32_t m = rem;
        while (m) {
            int v = __builtin_ctz(m);
            m &= m - 1;
            if ((D.in[v] & rem) == 0) next_rem &= ~(1u << v);
        }
        if (next_rem == rem) return false;
        rem = next_rem;
    }
    return true;
}

// Check if D is 2-dicolorable by backtracking on n <= 16
bool is_2_dicolorable(const Digraph& D) {
    // Put K in V1, H in V2, wait - check all 2^(n-1) partitions? Too slow for n=16, use pruning!
    // Actually for n <= 14, 2^13 = 8192 is instant!
    if (D.n > 15) return true; // skip
    uint32_t all = (1u << D.n) - 1u;
    for (uint32_t m = 0; m < (1u << (D.n - 1)); ++m) {
        if (is_acyclic(D, m) && is_acyclic(D, all ^ m)) return true;
    }
    return false;
}

// Find all QKs and check: (1) any Strong-P, (2) any Strong-P with K subseteq Q1 U Q2
pair<bool, bool> check_sp_and_kcover(const Digraph& D, uint32_t& bestQ1, uint32_t& bestQ2) {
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
    bool has_sp = false, has_kcov = false;
    for (int i = 0; i < m; ++i) {
        for (int j = i + 1; j < m; ++j) {
            if ((qks[i] & qks[j]) == 0 && (cov[i] | cov[j]) == all) {
                if (!has_sp) { bestQ1 = qks[i]; bestQ2 = qks[j]; }
                has_sp = true;
                if (((qks[i] | qks[j]) & D.K_mask) == D.K_mask) {
                    has_kcov = true;
                    return {true, true};
                }
            }
        }
    }
    return {has_sp, has_kcov};
}

// Generate general sink-free kernel-admitting Delta^- <= 2 SF digraphs (with trees, even cycles, digons, odd cycles)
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

    // For each v in H: 0 or 1 in-neighbor in H, and 1 or 2 in-neighbors in K (total in-deg <= 2)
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

    // For each k in K: 1 or 2 in-neighbors in H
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

int main() {
    mt19937 rng(12345);
    int total = 0, sp_fails = 0, kcov_fails = 0, dicol_fails = 0;
    Digraph first_kcov_fail;
    bool has_kcov_fail = false;

    auto t0 = chrono::steady_clock::now();
    for (int trial = 0; trial < 100000; ++trial) {
        auto now = chrono::steady_clock::now();
        if (chrono::duration_cast<chrono::seconds>(now - t0).count() >= 8) break;
        int h_size = 3 + (rng() % 7); // 3..9
        int k_size = 2 + (rng() % min(6, 13 - h_size)); // n <= 13
        Digraph D;
        if (!gen_general(rng, h_size, k_size, D)) continue;
        total++;
        uint32_t q1 = 0, q2 = 0;
        auto [sp, kcov] = check_sp_and_kcover(D, q1, q2);
        if (!sp) sp_fails++;
        if (!kcov) {
            kcov_fails++;
            if (!has_kcov_fail || D.n < first_kcov_fail.n) {
                first_kcov_fail = D;
                has_kcov_fail = true;
            }
        }
        if (D.n <= 11 && !is_2_dicolorable(D)) {
            dicol_fails++;
        }
    }
    cout << "Tested " << total << " general sink-free kernel-admitting Delta^-<=2 SF digraphs (n<=13):\n";
    cout << "  Strong-P fails: " << sp_fails << "\n";
    cout << "  K subseteq (Q1 U Q2) fails: " << kcov_fails << "\n";
    cout << "  2-dicolorable fails (n<=11): " << dicol_fails << "\n";
    if (has_kcov_fail) {
        auto& D = first_kcov_fail;
        cout << "Smallest K subseteq (Q1 U Q2) fail: n=" << D.n << "\n";
        for (int v = 0; v < D.n; ++v) {
            cout << "  " << v << ((D.K_mask >> v) & 1 ? "(K)" : "(H)") << " ->";
            for (int u = 0; u < D.n; ++u) if ((D.out[v] >> u) & 1) cout << " " << u;
            cout << "\n";
        }
    }
    return 0;
}
