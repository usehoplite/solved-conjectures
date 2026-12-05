#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_edge(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void toggle_edge(int u, int v) {
        if (u == v) return;
        out[u] ^= (1u << v);
        in[v] ^= (1u << u);
    }
    bool is_sf() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
};

bool is_dag(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask;
    while (rem) {
        uint32_t srcs = 0;
        for (uint32_t m = rem; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            if ((D.in[v] & rem) == 0) srcs |= (1u << v);
        }
        if (!srcs) return false;
        rem &= ~srcs;
    }
    return true;
}

uint32_t out_kernel(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask, K = 0;
    while (rem) {
        uint32_t srcs = 0;
        for (uint32_t m = rem; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            if ((D.in[v] & rem) == 0) srcs |= (1u << v);
        }
        K |= srcs;
        uint32_t del = srcs;
        for (uint32_t m = srcs; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            del |= (D.out[v] & rem);
        }
        rem &= ~del;
    }
    return K;
}

vector<uint32_t> all_qks(const Digraph& D, int cap = 50000) {
    vector<uint32_t> res;
    uint32_t full = (1u << D.n) - 1;
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forbidden) {
        if ((int)res.size() >= cap) return;
        if (idx == D.n) {
            uint32_t n1 = cur;
            for (uint32_t m = cur; m; m &= m - 1) n1 |= D.out[__builtin_ctz(m)];
            uint32_t n2 = n1;
            for (uint32_t m = n1; m; m &= m - 1) n2 |= D.out[__builtin_ctz(m)];
            if (n2 == full) res.push_back(cur);
            return;
        }
        dfs(idx + 1, cur, forbidden);
        if (!(forbidden & (1u << idx))) {
            dfs(idx + 1, cur | (1u << idx), forbidden | D.out[idx] | D.in[idx]);
        }
    };
    dfs(0, 0, 0);
    return res;
}

int count_disjoint_pairs(const vector<uint32_t>& qks, const Digraph& D, int& sp_pairs) {
    sp_pairs = 0;
    int dp = 0;
    uint32_t full = (1u << D.n) - 1;
    vector<uint32_t> n1(qks.size());
    for (size_t i = 0; i < qks.size(); ++i) {
        uint32_t c = qks[i];
        for (uint32_t m = qks[i]; m; m &= m - 1) c |= D.out[__builtin_ctz(m)];
        n1[i] = c;
    }
    for (size_t i = 0; i < qks.size(); ++i) {
        for (size_t j = i + 1; j < qks.size(); ++j) {
            if ((qks[i] & qks[j]) == 0) {
                dp++;
                if ((n1[i] | n1[j]) == full) sp_pairs++;
            }
        }
    }
    return dp;
}

// Check if a 3-dicoloring (V1, V2, V3) saturated into V3 gives |K3| <= n/2,
// or if we try all 3 rotations (saturate V1, V2, or V3)!
bool test_3rot_sat(const Digraph& D, uint32_t c0, uint32_t c1, uint32_t c2,
                   int& best_k, bool& found_d2_from_rot) {
    uint32_t cols[3] = {c0, c1, c2};
    vector<uint32_t> ks(3);
    best_k = 999;
    for (int r = 0; r < 3; ++r) {
        uint32_t V3 = cols[r];
        uint32_t U = ((1u << D.n) - 1) ^ V3;
        bool changed = true;
        while (changed) {
            changed = false;
            for (uint32_t m = U; m; m &= m - 1) {
                int v = __builtin_ctz(m);
                if ((D.in[v] & V3) == 0) {
                    U ^= (1u << v);
                    V3 |= (1u << v);
                    changed = true;
                }
            }
        }
        uint32_t K3 = out_kernel(D, V3);
        ks[r] = K3;
        best_k = min(best_k, __builtin_popcount(K3));
    }
    found_d2_from_rot = ((ks[0] & ks[1]) == 0 || (ks[0] & ks[2]) == 0 || (ks[1] & ks[2]) == 0);
    return 2 * best_k <= D.n;
}

int main() {
    mt19937 rng(42);

    // 1. Adversarial SA hunting for D2 failure (dp == 0) in 3-dicolorable SF digraphs (n=7..11)
    int total_sa_evals = 0;
    int d2_fails = 0, sp_fails = 0;
    Digraph best_d2_fail, best_sp_fail;

    for (int n = 7; n <= 11; ++n) {
        for (int restart = 0; restart < 25; ++restart) {
            vector<int> col(n);
            for (int i = 0; i < n; ++i) col[i] = i % 3;
            Digraph D(n);
            // Start with sparse SF 3-dicolorable digraph
            for (int i = 0; i < n; ++i) {
                for (int j = 0; j < n; ++j) {
                    if (i == j) continue;
                    if (col[i] == col[j]) {
                        if (i < j && (rng() % 100) < 35) D.add_edge(i, j);
                    } else {
                        if ((rng() % 100) < 35) D.add_edge(i, j);
                    }
                }
            }
            for (int i = 0; i < n; ++i) {
                if (D.in[i] == 0) {
                    int u = (i + 1) % n;
                    while (col[u] == col[i] && u > i) u = (u + 1) % n;
                    D.add_edge(u, i);
                }
            }
            auto qks = all_qks(D);
            int sp = 0;
            int dp = count_disjoint_pairs(qks, D, sp);
            total_sa_evals++;
            if (dp == 0) { d2_fails++; if (best_d2_fail.n == 0) best_d2_fail = D; }
            if (sp == 0) { sp_fails++; if (best_sp_fail.n == 0) best_sp_fail = D; }

            for (int step = 0; step < 300; ++step) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if (col[u] == col[v] && u > v) continue; // keep color classes DAGs
                D.toggle_edge(u, v);
                if (!D.is_sf()) { D.toggle_edge(u, v); continue; }
                auto qks2 = all_qks(D);
                int sp2 = 0;
                int dp2 = count_disjoint_pairs(qks2, D, sp2);
                total_sa_evals++;
                if (dp2 == 0) {
                    d2_fails++;
                    if (best_d2_fail.n == 0) best_d2_fail = D;
                }
                if (sp2 == 0) {
                    sp_fails++;
                    if (best_sp_fail.n == 0) best_sp_fail = D;
                }
                // Accept if dp decreases (or equal with prob 0.5)
                if (dp2 < dp || (dp2 == dp && (rng() % 2 == 0)) || (dp2 <= dp + 2 && (rng() % 20 == 0))) {
                    dp = dp2; sp = sp2;
                } else {
                    D.toggle_edge(u, v);
                }
            }
        }
    }
    cout << "SA 3-dicolorable SF (n=7..11): evals=" << total_sa_evals
         << " d2_fails=" << d2_fails << " sp_fails=" << sp_fails << "\n";
    if (best_d2_fail.n > 0) {
        cout << "FOUND D2 FAILURE (n=" << best_d2_fail.n << ")!\n";
        for (int i = 0; i < best_d2_fail.n; ++i) {
            cout << "  " << i << " ->";
            for (int j = 0; j < best_d2_fail.n; ++j)
                if (best_d2_fail.out[i] & (1u << j)) cout << " " << j;
            cout << "\n";
        }
    }

    // 2. Test 3-rotation saturation on 10,000 random 3-dicolorable SF digraphs (n=6..14)
    int rot_total = 0, rot_sqk_fail = 0, rot_d2_fail = 0;
    int max_best_k_ratio_num = 0, max_best_k_ratio_den = 1;
    for (int n = 6; n <= 14; ++n) {
        for (int tr = 0; tr < 1200; ++tr) {
            uint32_t c[3] = {0, 0, 0};
            vector<int> col(n);
            for (int i = 0; i < n; ++i) { col[i] = rng() % 3; c[col[i]] |= (1u << i); }
            int p_same = rng() % 80;
            int p_cross = 10 + rng() % 80;
            Digraph D(n);
            for (int i = 0; i < n; ++i) {
                for (int j = 0; j < n; ++j) {
                    if (i == j) continue;
                    if (col[i] == col[j]) {
                        if (i < j && (int)(rng() % 100) < p_same) D.add_edge(i, j);
                    } else {
                        if ((int)(rng() % 100) < p_cross) D.add_edge(i, j);
                    }
                }
            }
            if (!D.is_sf()) continue;
            rot_total++;
            int best_k = 999;
            bool fd2 = false;
            if (!test_3rot_sat(D, c[0], c[1], c[2], best_k, fd2)) rot_sqk_fail++;
            if (!fd2) rot_d2_fail++;
            if (best_k * max_best_k_ratio_den > max_best_k_ratio_num * n) {
                max_best_k_ratio_num = best_k;
                max_best_k_ratio_den = n;
            }
        }
    }
    cout << "3-rot saturation (n=6..14): total=" << rot_total
         << " sqk_fail=" << rot_sqk_fail
         << " d2_fail=" << rot_d2_fail
         << " max_ratio=" << max_best_k_ratio_num << "/" << max_best_k_ratio_den << "\n";
    return 0;
}
