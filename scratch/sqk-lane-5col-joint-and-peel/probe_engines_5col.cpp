#include <bits/stdc++.h>
using namespace std;

using u32 = uint32_t;

struct Digraph {
    int n;
    u32 out[32]{}, in[32]{};
    int col[32]{};

    void clear(int n_) {
        n = n_;
        for (int i = 0; i < n; ++i) { out[i] = in[i] = 0; col[i] = 0; }
    }
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    u32 Np(u32 S) const {
        u32 res = 0, x = S;
        while (x) { int v = __builtin_ctz(x); x &= x - 1; res |= out[v]; }
        return res;
    }
    u32 Np_closed(u32 S) const { return S | Np(S); }
    u32 Npp_closed(u32 S) const { return Np_closed(Np_closed(S)); }
    bool is_indep(u32 S) const {
        u32 x = S;
        while (x) { int v = __builtin_ctz(x); x &= x - 1; if (out[v] & S) return false; }
        return true;
    }
    bool is_qk(u32 S) const {
        u32 all = (1u << n) - 1u;
        return is_indep(S) && (Npp_closed(S) == all);
    }
};

void enum_qks(const Digraph& D, vector<u32>& qks) {
    qks.clear();
    u32 all = (1u << D.n) - 1u;
    u32 adj[32];
    for (int i = 0; i < D.n; ++i) adj[i] = D.out[i] | D.in[i];
    function<void(int, u32, u32)> dfs = [&](int idx, u32 cur, u32 avail) {
        if (D.Npp_closed(cur) == all) qks.push_back(cur);
        u32 rem = avail & (~((1u << idx) - 1u));
        while (rem) {
            int v = __builtin_ctz(rem);
            rem &= rem - 1;
            dfs(v + 1, cur | (1u << v), avail & ~adj[v] & ~(1u << v));
        }
    };
    dfs(0, 0, all);
}

u32 find_ok(const Digraph& D, u32 S) {
    if (S == 0) return 0;
    u32 adj[32];
    for (int i = 0; i < D.n; ++i) adj[i] = (D.out[i] | D.in[i]) & S;
    u32 ans = 0;
    bool found = false;
    function<void(int, u32, u32)> dfs = [&](int idx, u32 cur, u32 avail) {
        if (found) return;
        if ((D.Np_closed(cur) & S) == S) { ans = cur; found = true; return; }
        u32 rem = avail & (~((1u << idx) - 1u));
        while (rem && !found) {
            int v = __builtin_ctz(rem);
            rem &= rem - 1;
            dfs(v + 1, cur | (1u << v), avail & ~adj[v] & ~(1u << v));
        }
    };
    dfs(0, 0, S);
    assert(found);
    return ans;
}

// Lane 104 Thm 2: 2-Disjoint-QK N+-cover for source-free 2-OKP subdigraph H = A1 u A2
pair<u32, u32> lane104_2okp(const Digraph& D, u32 A1, u32 A2) {
    u32 H = A1 | A2;
    if (H == 0) return {0, 0};
    u32 X = A2 & ~D.Np(A1);
    u32 tA1 = A1 | X;
    u32 tA2 = A2 & ~X;
    u32 U = tA1 & ~D.Np(tA2);
    u32 KU = find_ok(D, U);
    u32 Wp = tA2 & ~D.Np(KU);
    u32 KW = find_ok(D, Wp);
    u32 Q1 = KU | KW;

    u32 B1 = tA1 & ~KU;
    u32 Y = tA2 & ~KW;
    u32 Y0 = Y & ~D.Np(B1);
    u32 KY0 = find_ok(D, Y0);
    u32 B1p = B1 & ~D.Np(KY0);
    u32 KB1p = find_ok(D, B1p);
    u32 Q2 = KY0 | KB1p;
    return {Q1, Q2};
}

// Engine 1A: Given I, peel D' = D - N^+[I] into K0 u A0 u H' (H' source-free 2-OKP)
// Returns min(|Q1|, |Q2|) over the two QKs built from (P1, P2) of H'
int engine1A_for_I(const Digraph& D, u32 I, u32 A1_full, u32 A2_full) {
    u32 all = (1u << D.n) - 1u;
    u32 Dp = all & ~D.Np_closed(I);
    u32 rem = Dp;
    u32 K0 = 0;
    while (true) {
        u32 srcs = 0;
        u32 x = rem;
        while (x) {
            int v = __builtin_ctz(x); x &= x - 1;
            if ((D.in[v] & rem) == 0) srcs |= (1u << v);
        }
        if (srcs == 0) break;
        // Take all current sources (they are independent since they have no in-neighbors in rem!)
        K0 |= srcs;
        rem &= ~(srcs | (D.Np(srcs) & rem));
    }
    u32 Hp = rem;
    auto [P1, P2] = lane104_2okp(D, A1_full & Hp, A2_full & Hp);
    u32 Qp1 = K0 | P1;
    u32 Qp2 = K0 | P2;
    u32 Q1 = (I & ~D.Np(Qp1)) | Qp1;
    u32 Q2 = (I & ~D.Np(Qp2)) | Qp2;
    assert(D.is_qk(Q1) && D.is_qk(Q2));
    return min(__builtin_popcount(Q1), __builtin_popcount(Q2));
}

// Clow Conj 5.1 condition: exists v with |N+(v) u N+(S(v))| >= |S(v)| + 1
// where S(v) = {u in V \ N+[v] : N-(u) <= N+[v]}
bool has_clow51_vertex(const Digraph& D) {
    u32 all = (1u << D.n) - 1u;
    for (int v = 0; v < D.n; ++v) {
        u32 Npv = D.Np_closed(1u << v);
        u32 rem = all & ~Npv;
        u32 Sv = 0;
        u32 x = rem;
        while (x) {
            int u = __builtin_ctz(x); x &= x - 1;
            if ((D.in[u] & rem) == 0) Sv |= (1u << u);
        }
        u32 lhs = D.Np(1u << v) | D.Np(Sv);
        if (__builtin_popcount(lhs) >= __builtin_popcount(Sv) + 1) return true;
    }
    return false;
}

Digraph random_5col(mt19937_64& rng, int n, double p, bool allow_digons) {
    Digraph D;
    while (true) {
        D.clear(n);
        for (int i = 0; i < n; ++i) D.col[i] = (i < 5) ? i : (int)(rng() % 5);
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v) {
                if (D.col[u] == D.col[v]) continue;
                if (allow_digons) {
                    if (uniform_real_distribution<double>(0,1)(rng) < p) D.add_arc(u, v);
                    if (uniform_real_distribution<double>(0,1)(rng) < p) D.add_arc(v, u);
                } else {
                    if (uniform_real_distribution<double>(0,1)(rng) < p) {
                        if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                    }
                }
            }
        if (D.source_free()) return D;
    }
}

bool is_all_case2(const Digraph& D) {
    u32 C[5]{};
    u32 all = (1u << D.n) - 1u;
    for (int i = 0; i < D.n; ++i) C[D.col[i]] |= (1u << i);
    for (int c = 0; c < 5; ++c) {
        u32 H = all & ~C[c];
        bool has_src = false;
        u32 x = H;
        while (x) { int v = __builtin_ctz(x); x &= x - 1; if ((D.in[v] & H) == 0) { has_src = true; break; } }
        if (!has_src) return false;
    }
    return true;
}

int main() {
    mt19937_64 rng(42);
    vector<u32> qks;

    int total = 0, all_c2 = 0;
    int j1_minqk_no_disj = 0, j1_minqk_no_npcov = 0;
    int j3_eng1A_best5_fail = 0, j3_eng1A_smallest_fail = 0;
    int j4_clow_fail = 0;
    bool printed_j1 = false, printed_j3 = false, printed_j4 = false;

    for (int n = 6; n <= 11; ++n) {
        for (int t = 0; t < 5000; ++t) {
            bool dig = (t % 2 == 1);
            double p = dig ? (0.15 + 0.35 * (t % 5) / 4.0) : (0.25 + 0.55 * (t % 5) / 4.0);
            Digraph D = random_5col(rng, n, p, dig);
            total++;
            bool ac2 = is_all_case2(D);
            if (ac2) all_c2++;

            // J1: Check if EVERY inclusion-minimal QK has a disjoint QK (and an N+-cover partner)
            if (n <= 10) {
                enum_qks(D, qks);
                u32 all = (1u << n) - 1u;
                vector<u32> np(qks.size());
                for (size_t i = 0; i < qks.size(); ++i) np[i] = D.Np_closed(qks[i]);
                for (size_t i = 0; i < qks.size(); ++i) {
                    bool minimal = true;
                    for (size_t j = 0; j < qks.size(); ++j) {
                        if (j != i && (qks[j] & qks[i]) == qks[j]) { minimal = false; break; }
                    }
                    if (!minimal) continue;
                    bool has_disj = false, has_cov = false;
                    for (size_t j = 0; j < qks.size(); ++j) {
                        if ((qks[i] & qks[j]) == 0) {
                            has_disj = true;
                            if ((np[i] | np[j]) == all) { has_cov = true; break; }
                        }
                    }
                    if (!has_disj) {
                        j1_minqk_no_disj++;
                        if (!printed_j1) {
                            printed_j1 = true;
                            cout << "[J1 FAIL no disj for minimal QK] n=" << n << " dig=" << dig << " Q1=" << qks[i] << "\n";
                        }
                        break;
                    }
                    if (!has_cov) j1_minqk_no_npcov++;
                }
            }

            // J3: Engine 1A on all 5 color classes
            u32 C[5]{};
            for (int i = 0; i < n; ++i) C[D.col[i]] |= (1u << i);
            int best_sz = 1e9;
            int min_c_sz = 1e9, min_c_idx = 0;
            for (int c = 0; c < 5; ++c) {
                int sz = __builtin_popcount(C[c]);
                if (sz < min_c_sz) { min_c_sz = sz; min_c_idx = c; }
            }
            int smallest_res = 1e9;
            for (int c = 0; c < 5; ++c) {
                int o[4], idx = 0;
                for (int k = 0; k < 5; ++k) if (k != c) o[idx++] = k;
                int res = engine1A_for_I(D, C[c], C[o[0]] | C[o[1]], C[o[2]] | C[o[3]]);
                best_sz = min(best_sz, res);
                if (c == min_c_idx) smallest_res = res;
            }
            if (best_sz > n / 2) {
                j3_eng1A_best5_fail++;
                if (!printed_j3) {
                    printed_j3 = true;
                    cout << "[J3 FAIL best5 > floor(n/2)] n=" << n << " dig=" << dig << " best_sz=" << best_sz << " > " << n/2 << "\n";
                }
            }
            if (smallest_res > n / 2) j3_eng1A_smallest_fail++;

            // J4: Clow Conj 5.1
            if (!has_clow51_vertex(D)) {
                j4_clow_fail++;
                if (!printed_j4) {
                    printed_j4 = true;
                    cout << "[J4 FAIL Clow 5.1] n=" << n << " dig=" << dig << "\n";
                }
            }
        }
    }

    cout << "Summary over " << total << " random 5-col digraphs (all_case2=" << all_c2 << "):\n";
    cout << "  J1 (min-QK has no disjoint QK, n<=10): " << j1_minqk_no_disj << "\n";
    cout << "  J1 (min-QK has no N+-cover partner, n<=10): " << j1_minqk_no_npcov << "\n";
    cout << "  J3 (Engine 1A best-of-5 > floor(n/2)): " << j3_eng1A_best5_fail << "\n";
    cout << "  J3 (Engine 1A smallest-class > floor(n/2)): " << j3_eng1A_smallest_fail << "\n";
    cout << "  J4 (Clow 5.1 fails): " << j4_clow_fail << "\n";
    return 0;
}
