#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
};

uint64_t out_kernel_acyclic(const Digraph& D, uint64_t mask, const vector<int>& topo) {
    uint64_t K = 0, dom = 0;
    for (int u : topo) {
        if (!((mask >> u) & 1ULL)) continue;
        if (!((dom >> u) & 1ULL)) {
            K |= (1ULL << u);
            dom |= (1ULL << u) | (D.out[u] & mask);
        }
    }
    return K;
}

uint64_t nplus(const Digraph& D, uint64_t Q) {
    uint64_t res = 0;
    for (uint64_t q = Q; q; q &= q - 1) res |= D.out[__builtin_ctzll(q)];
    return res;
}
uint64_t nplus_closed(const Digraph& D, uint64_t Q) {
    return Q | nplus(D, Q);
}

bool is_qk(const Digraph& D, uint64_t Q) {
    for (uint64_t q = Q; q; q &= q - 1)
        if (D.out[__builtin_ctzll(q)] & Q) return false;
    uint64_t n1 = nplus(D, Q);
    uint64_t n2 = nplus(D, n1);
    uint64_t all = (1ULL << D.n) - 1ULL;
    return ((Q | n1 | n2) & all) == all;
}

uint64_t build_2okp_qk(const Digraph& D, uint64_t M, uint64_t A1, uint64_t A2,
                       const vector<int>& t1, const vector<int>& t2) {
    uint64_t K1 = out_kernel_acyclic(D, M & A1, t1);
    uint64_t K2 = out_kernel_acyclic(D, (M & A2) & ~nplus(D, K1), t2);
    return (K1 & ~nplus(D, K2)) | K2;
}

// NEW IDEA:
// Suppose Q1 = (K1 \ N+(K2)) u K2 is a 2-OKP QK on V = A1 u A2.
// What if we build Q2 by taking:
//   U1 = A1 \ Q1, U2 = A2 \ Q1.
// Notice that EVERY vertex of Q1 has an in-neighbor in V \ Q1!
// Wait: why did build_2okp_qk(D, V\Q1, A1, A2) fail?
// Let's diagnose BOTH failure modes: (1) Q2 not QK of D (misses some vertex in Q1), (2) N+[Q1] u N+[Q2] != V!
int main() {
    mt19937_64 rng(777);
    for (int digons = 0; digons <= 1; ++digons) {
        long long total = 0;
        long long same_not_qk = 0, same_not_cov = 0;
        long long rev_not_qk = 0, rev_not_cov = 0;
        long long Q1a_no_partner = 0;
        long long both_Q1a_Q1b_no_partner = 0;
        long long no_disj_pair_at_all = 0;
        // Test: what if Q1 is taken to be an INCLUSION-MINIMAL QK, or we take
        // Q1_clean = Q1a, and for Q2 we build a 2-OKP QK on V \ Q1a?
        // Wait: what if we take K1 = out_kernel(A1), K2 = out_kernel(A2), and combine them?!
        // CHECK THIS:
        // Let K1 = out_kernel(A1), K2 = out_kernel(A2)! (BOTH full out-kernels, NOT subtracting N+(K1)!)
        // Define:
        //   Q_A = (K1 \ N+(K2)) u K2  ... wait: is Q_A independent?
        //   Only if there are no arcs from K1\N+(K2) to K2!
        //   Wait: what if K1 = out_kernel(A1), K2 = out_kernel(A2 \ N+(K1)), Q1 = (K1\N+(K2)) u K2,
        //   and Q2 = (L2 \ N+(L1)) u L1 where L2 = out_kernel(A2 \ Q1)??
        //   We already tested that as `rev`!
        //   Wait: what if Q2 is built on V \ Q1, EXCEPT we only need Q2 to 1-dominate X = V \ N+[Q1]
        //   AND 2-dominate ALL of V!
        //   Notice: EVERY vertex of Q1 has an in-neighbor in V \ Q1!
        //   If Q2 1-dominates V \ N+[Q1], does Q2 necessarily 2-dominate Q1?
        //   Let's check why `rev` failed!
        int printed_rev_fail = 0;
        int printed_no_Q1a_partner = 0;

        for (int n : {5, 6, 7, 8, 9}) {
            int trials = (n <= 8) ? 3000 : 1500;
            for (int tr = 0; tr < trials; ++tr) {
                int n1 = 1 + (rng() % (n - 1));
                uint64_t A1 = ((1ULL << n1) - 1ULL);
                uint64_t A2 = ((1ULL << n) - 1ULL) & ~A1;
                vector<int> t1(n1), t2(n - n1);
                iota(t1.begin(), t1.end(), 0);
                iota(t2.begin(), t2.end(), n1);
                Digraph D(n);
                int p_in = 20 + (rng() % 65);
                int p_cross = 20 + (rng() % 65);
                for (int i = 0; i < n1; ++i)
                    for (int j = i + 1; j < n1; ++j)
                        if ((int)(rng() % 100) < p_in) D.add_arc(i, j);
                for (int i = n1; i < n; ++i)
                    for (int j = i + 1; j < n; ++j)
                        if ((int)(rng() % 100) < p_in) D.add_arc(i, j);
                for (int i = 0; i < n1; ++i)
                    for (int j = n1; j < n; ++j) {
                        if (digons) {
                            if ((int)(rng() % 100) < p_cross) D.add_arc(i, j);
                            if ((int)(rng() % 100) < p_cross) D.add_arc(j, i);
                        } else {
                            int r = rng() % 100;
                            if (r < p_cross / 2) D.add_arc(i, j);
                            else if (r < p_cross) D.add_arc(j, i);
                        }
                    }
                bool sf = true;
                for (int u = 0; u < n; ++u) if (D.in[u] == 0) { sf = false; break; }
                if (!sf) continue;
                total++;
                uint64_t all = (1ULL << n) - 1ULL;

                uint64_t Q1a = build_2okp_qk(D, all, A1, A2, t1, t2);
                uint64_t Q2s = build_2okp_qk(D, all & ~Q1a, A1, A2, t1, t2);
                uint64_t Q2r = build_2okp_qk(D, all & ~Q1a, A2, A1, t2, t1);
                if (!is_qk(D, Q2s)) same_not_qk++;
                if ((nplus_closed(D, Q1a) | nplus_closed(D, Q2s)) != all) same_not_cov++;
                if (!is_qk(D, Q2r)) rev_not_qk++;
                if ((nplus_closed(D, Q1a) | nplus_closed(D, Q2r)) != all) rev_not_cov++;

                if (n <= 8 && (!is_qk(D, Q2r) || (nplus_closed(D, Q1a) | nplus_closed(D, Q2r)) != all)) {
                    uint64_t Q1b = build_2okp_qk(D, all, A2, A1, t2, t1);
                    vector<uint64_t> qks;
                    for (uint64_t m = 1; m <= all; ++m) if (is_qk(D, m)) qks.push_back(m);
                    bool pa = false, pb = false, anyp = false;
                    for (auto q : qks) {
                        if ((q & Q1a) == 0 && (nplus_closed(D, Q1a) | nplus_closed(D, q)) == all) pa = true;
                        if ((q & Q1b) == 0 && (nplus_closed(D, Q1b) | nplus_closed(D, q)) == all) pb = true;
                    }
                    if (!pa) {
                        Q1a_no_partner++;
                        if (!pb) both_Q1a_Q1b_no_partner++;
                        if (printed_no_Q1a_partner < 2) {
                            printed_no_Q1a_partner++;
                            cout << "  [Q1a HAS NO PARTNER! digons=" << digons << " n=" << n << " n1=" << n1 << " pb=" << pb << "]\n";
                            cout << "    Q1a=" << bitset<9>(Q1a) << " N+[Q1a]=" << bitset<9>(nplus_closed(D, Q1a)) << "\n";
                            for (int u = 0; u < n; ++u) {
                                cout << "    " << u << " -> {";
                                for (int v = 0; v < n; ++v) if ((D.out[u]>>v)&1) cout << v << ",";
                                cout << "}\n";
                            }
                        }
                    }
                    for (size_t i = 0; i < qks.size() && !anyp; ++i)
                        for (size_t j = i + 1; j < qks.size() && !anyp; ++j)
                            if ((qks[i] & qks[j]) == 0 && (nplus_closed(D, qks[i]) | nplus_closed(D, qks[j])) == all)
                                anyp = true;
                    if (!anyp) no_disj_pair_at_all++;
                }
            }
        }
        cout << "digons=" << digons << ": total=" << total
             << " same(not_qk=" << same_not_qk << ", not_cov=" << same_not_cov << ")"
             << " rev(not_qk=" << rev_not_qk << ", not_cov=" << rev_not_cov << ")\n";
        cout << "  (on n<=8 rev-fails): Q1a_no_partner=" << Q1a_no_partner
             << " both_no_partner=" << both_Q1a_Q1b_no_partner
             << " no_disj_pair_at_all=" << no_disj_pair_at_all << "\n";
    }
    return 0;
}
