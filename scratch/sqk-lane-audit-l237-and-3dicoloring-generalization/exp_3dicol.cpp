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

vector<uint32_t> all_qks(const Digraph& D) {
    vector<uint32_t> res;
    uint32_t full = (1u << D.n) - 1;
    // Enumerate independent sets via recursion
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forbidden) {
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

struct Stats {
    bool has_sp = false;
    bool has_d2 = false;
    bool has_d3 = false;
    int min_qk = 999;
    int min_3qk_sum = 999;
    int n_qks = 0;
};

Stats analyze_qks(const Digraph& D) {
    auto qks = all_qks(D);
    Stats st;
    st.n_qks = (int)qks.size();
    uint32_t full = (1u << D.n) - 1;
    vector<uint32_t> n1(qks.size());
    for (size_t i = 0; i < qks.size(); ++i) {
        st.min_qk = min(st.min_qk, __builtin_popcount(qks[i]));
        uint32_t c = qks[i];
        for (uint32_t m = qks[i]; m; m &= m - 1) c |= D.out[__builtin_ctz(m)];
        n1[i] = c;
    }
    for (size_t i = 0; i < qks.size(); ++i) {
        for (size_t j = i + 1; j < qks.size(); ++j) {
            if ((qks[i] & qks[j]) == 0) {
                st.has_d2 = true;
                if ((n1[i] | n1[j]) == full) st.has_sp = true;
            }
        }
    }
    // Check D3 (3 pairwise disjoint QKs) and min sum of 3 QKs covering? Just D3:
    for (size_t i = 0; i < qks.size() && !st.has_d3; ++i) {
        for (size_t j = i + 1; j < qks.size() && !st.has_d3; ++j) {
            if (qks[i] & qks[j]) continue;
            uint32_t u = qks[i] | qks[j];
            for (size_t k = j + 1; k < qks.size(); ++k) {
                if ((u & qks[k]) == 0) {
                    st.has_d3 = true;
                    break;
                }
            }
        }
    }
    return st;
}

// Build C3[C3, C3, C3] (9v)
Digraph build_C3_blowup() {
    Digraph D(9);
    for (int g = 0; g < 3; ++g) {
        for (int i = 0; i < 3; ++i) {
            D.add_edge(3*g + i, 3*g + (i+1)%3);
            for (int j = 0; j < 3; ++j) {
                D.add_edge(3*g + i, 3*((g+1)%3) + j);
            }
        }
    }
    return D;
}

// Build Paley P7 (7v)
Digraph build_P7() {
    Digraph D(7);
    for (int i = 0; i < 7; ++i) {
        for (int r : {1, 2, 4}) D.add_edge(i, (i + r) % 7);
    }
    return D;
}

// Build C2 -> (P7 + v) or similar
Digraph build_C2_to_P7() {
    Digraph D(9);
    D.add_edge(0, 1); D.add_edge(1, 0);
    for (int i = 0; i < 7; ++i) {
        D.add_edge(0, 2 + i);
        for (int r : {1, 2, 4}) D.add_edge(2 + i, 2 + (i + r) % 7);
    }
    return D;
}

int main() {
    auto test_named = [](const string& name, const Digraph& D) {
        auto st = analyze_qks(D);
        cout << name << " (n=" << D.n << "): n_qks=" << st.n_qks
             << " min_qk=" << st.min_qk
             << " SP=" << st.has_sp << " D2=" << st.has_d2 << " D3=" << st.has_d3 << "\n";
    };
    test_named("C3[C3,C3,C3]", build_C3_blowup());
    test_named("Paley_P7", build_P7());
    test_named("C2->P7", build_C2_to_P7());

    // Test 15,000 random 3-dicolorable SF digraphs (n=6..12), including dense/digons/tournaments
    mt19937 rng(20261205);
    int total = 0, sp_fail = 0, d2_fail = 0, d3_fail = 0, sqk_fail = 0;
    int route31_k3_fail = 0; // Can we ALWAYS find a 3-dicoloring where K3 + something works?
    Digraph d2_witness;

    for (int n = 6; n <= 12; ++n) {
        int trials = (n <= 10) ? 2500 : 1000;
        for (int tr = 0; tr < trials; ++tr) {
            // Random 3-dicoloring partition
            vector<int> col(n);
            for (int i = 0; i < n; ++i) col[i] = i % 3;
            shuffle(col.begin(), col.end(), rng);
            int p_same = rng() % 80;
            int p_cross = 15 + rng() % 80;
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
            total++;
            auto st = analyze_qks(D);
            if (2 * st.min_qk > n) sqk_fail++;
            if (!st.has_sp) sp_fail++;
            if (!st.has_d2) {
                d2_fail++;
                if (d2_witness.n == 0) d2_witness = D;
            }
            if (!st.has_d3) d3_fail++;
        }
    }
    cout << "Random 3-dicolorable SF: total=" << total
         << " sqk_fail=" << sqk_fail
         << " sp_fail=" << sp_fail
         << " d2_fail=" << d2_fail
         << " d3_fail=" << d3_fail << "\n";
    if (d2_witness.n > 0) {
        cout << "D2 FAILURE WITNESS (n=" << d2_witness.n << "):\n";
        for (int i = 0; i < d2_witness.n; ++i) {
            cout << "  " << i << " ->";
            for (int j = 0; j < d2_witness.n; ++j) if (d2_witness.out[i] & (1u << j)) cout << " " << j;
            cout << "\n";
        }
    }
    return 0;
}
