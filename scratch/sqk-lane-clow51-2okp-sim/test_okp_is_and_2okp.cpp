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

uint64_t nplus(const Digraph& D, uint64_t Q) {
    uint64_t res = 0;
    for (uint64_t q = Q; q; q &= q - 1) res |= D.out[__builtin_ctzll(q)];
    return res;
}

bool is_qk(const Digraph& D, uint64_t Q) {
    for (uint64_t q = Q; q; q &= q - 1)
        if (D.out[__builtin_ctzll(q)] & Q) return false;
    uint64_t n1 = nplus(D, Q);
    uint64_t n2 = nplus(D, n1);
    uint64_t all = (1ULL << D.n) - 1ULL;
    return ((Q | n1 | n2) & all) == all;
}

void enum_qks_rec(const Digraph& D, int idx, uint64_t cur, uint64_t blocked, vector<uint64_t>& out_qks) {
    if (idx == D.n) {
        uint64_t n1 = nplus(D, cur);
        uint64_t n2 = nplus(D, n1);
        uint64_t all = (1ULL << D.n) - 1ULL;
        if (((cur | n1 | n2) & all) == all) out_qks.push_back(cur);
        return;
    }
    enum_qks_rec(D, idx + 1, cur, blocked, out_qks);
    if (!((blocked >> idx) & 1ULL)) {
        enum_qks_rec(D, idx + 1, cur | (1ULL << idx), blocked | D.out[idx] | D.in[idx] | (1ULL << idx), out_qks);
    }
}

uint64_t out_kernel_acyclic(const Digraph& D, uint64_t mask, int lo, int hi) {
    uint64_t K = 0, dom = 0;
    for (int u = lo; u < hi; ++u) {
        if (!((mask >> u) & 1ULL)) continue;
        if (!((dom >> u) & 1ULL)) {
            K |= (1ULL << u);
            dom |= (1ULL << u) | (D.out[u] & mask);
        }
    }
    return K;
}

uint64_t shrink_to_min_qk(const Digraph& D, uint64_t Q) {
    for (int u = 0; u < D.n; ++u) {
        if (((Q >> u) & 1ULL) && is_qk(D, Q ^ (1ULL << u))) {
            Q ^= (1ULL << u);
        }
    }
    return Q;
}

int main() {
    mt19937_64 rng(20261204);

    cout << "=== TEST 1: Acyclic + IS ===\n";
    for (int digons = 0; digons <= 1; ++digons) {
        long long tot = 0, ok_L1_alone = 0, ok_I_first_2step = 0, ok_shrunk_Q1_has_partner = 0;
        for (int n : {6, 7, 8, 9}) {
            for (int tr = 0; tr < 1500; ++tr) {
                int n1 = 2 + (rng() % (n - 2));
                Digraph D(n);
                int p = 30 + (rng() % 50);
                for (int i = 0; i < n1; ++i)
                    for (int j = i + 1; j < n1; ++j)
                        if ((int)(rng() % 100) < p) D.add_arc(i, j);
                for (int i = 0; i < n1; ++i)
                    for (int j = n1; j < n; ++j) {
                        if (digons) {
                            if ((int)(rng() % 100) < p) D.add_arc(i, j);
                            if ((int)(rng() % 100) < p) D.add_arc(j, i);
                        } else {
                            int r = rng() % 100;
                            if (r < p / 2) D.add_arc(i, j);
                            else if (r < p) D.add_arc(j, i);
                        }
                    }
                bool sf = true;
                for (int u = 0; u < n; ++u) if (D.in[u] == 0) sf = false;
                if (!sf) continue;
                tot++;
                uint64_t all = (1ULL << n) - 1ULL;
                uint64_t A1 = (1ULL << n1) - 1ULL, I = all & ~A1;

                uint64_t K1 = out_kernel_acyclic(D, A1 & ~nplus(D, I), 0, n1);
                uint64_t Q1 = (I & ~nplus(D, K1)) | K1;
                uint64_t L1 = out_kernel_acyclic(D, A1 & ~Q1, 0, n1);
                if (is_qk(D, L1) && ((Q1 | nplus(D, Q1) | L1 | nplus(D, L1)) == all)) ok_L1_alone++;

                uint64_t I2 = (I & ~Q1) & ~nplus(D, L1);
                uint64_t Q2 = (L1 & ~nplus(D, I2)) | I2;
                if (is_qk(D, Q2) && ((Q1 | nplus(D, Q1) | Q2 | nplus(D, Q2)) == all)) ok_I_first_2step++;

                uint64_t Q1s = shrink_to_min_qk(D, Q1);
                vector<uint64_t> qks;
                enum_qks_rec(D, 0, 0, 0, qks);
                bool has_p = false;
                uint64_t c1 = Q1s | nplus(D, Q1s);
                for (auto q : qks)
                    if ((q & Q1s) == 0 && ((c1 | q | nplus(D, q)) == all)) { has_p = true; break; }
                if (has_p) ok_shrunk_Q1_has_partner++;
            }
        }
        cout << "dig=" << digons << " tot=" << tot << " L1_alone=" << ok_L1_alone
             << " I_first_2step=" << ok_I_first_2step
             << " shrunk_Q1_partner=" << ok_shrunk_Q1_has_partner << "\n";
    }

    cout << "\n=== TEST 2: 2-Acyclic Q1 Selection Rules ===\n";
    for (int digons = 0; digons <= 1; ++digons) {
        long long tot = 0, maxcov_fail = 0, minsz_fail = 0, shrunk_q1a_fail = 0, shrunk_both_fail = 0;
        for (int n : {6, 7, 8, 9}) {
            for (int tr = 0; tr < 1500; ++tr) {
                int n1 = 1 + (rng() % (n - 1));
                Digraph D(n);
                int p = 25 + (rng() % 55);
                for (int i = 0; i < n1; ++i)
                    for (int j = i + 1; j < n1; ++j)
                        if ((int)(rng() % 100) < p) D.add_arc(i, j);
                for (int i = n1; i < n; ++i)
                    for (int j = i + 1; j < n; ++j)
                        if ((int)(rng() % 100) < p) D.add_arc(i, j);
                for (int i = 0; i < n1; ++i)
                    for (int j = n1; j < n; ++j) {
                        if (digons) {
                            if ((int)(rng() % 100) < p) D.add_arc(i, j);
                            if ((int)(rng() % 100) < p) D.add_arc(j, i);
                        } else {
                            int r = rng() % 100;
                            if (r < p / 2) D.add_arc(i, j);
                            else if (r < p) D.add_arc(j, i);
                        }
                    }
                bool sf = true;
                for (int u = 0; u < n; ++u) if (D.in[u] == 0) sf = false;
                if (!sf) continue;
                tot++;
                uint64_t all = (1ULL << n) - 1ULL;
                uint64_t A1 = (1ULL << n1) - 1ULL, A2 = all & ~A1;
                vector<uint64_t> qks;
                enum_qks_rec(D, 0, 0, 0, qks);
                auto has_p = [&](uint64_t q) -> bool {
                    uint64_t cq = q | nplus(D, q);
                    for (auto q2 : qks)
                        if ((q2 & q) == 0 && ((cq | q2 | nplus(D, q2)) == all)) return true;
                    return false;
                };
                uint64_t best_mc = 0, best_ms = 0;
                pair<int,int> mc_key = {-1, 1e9}, ms_key = {1e9, -1};
                for (auto q : qks) {
                    int c = __builtin_popcountll(q | nplus(D, q));
                    int s = __builtin_popcountll(q);
                    if (make_pair(c, -s) > make_pair(mc_key.first, -mc_key.second)) { mc_key = {c, s}; best_mc = q; }
                    if (make_pair(s, -c) < make_pair(ms_key.first, -ms_key.second)) { ms_key = {s, c}; best_ms = q; }
                }
                if (!has_p(best_mc)) maxcov_fail++;
                if (!has_p(best_ms)) minsz_fail++;

                uint64_t K1 = out_kernel_acyclic(D, A1, 0, n1);
                uint64_t K2 = out_kernel_acyclic(D, A2 & ~nplus(D, K1), n1, n);
                uint64_t Q1a = shrink_to_min_qk(D, (K1 & ~nplus(D, K2)) | K2);
                uint64_t L2 = out_kernel_acyclic(D, A2, n1, n);
                uint64_t L1 = out_kernel_acyclic(D, A1 & ~nplus(D, L2), 0, n1);
                uint64_t Q1b = shrink_to_min_qk(D, (L2 & ~nplus(D, L1)) | L1);
                bool pa = has_p(Q1a), pb = has_p(Q1b);
                if (!pa) shrunk_q1a_fail++;
                if (!pa && !pb) shrunk_both_fail++;
            }
        }
        cout << "dig=" << digons << " tot=" << tot
             << " maxcov_fail=" << maxcov_fail
             << " minsz_fail=" << minsz_fail
             << " shrunk_q1a_fail=" << shrunk_q1a_fail
             << " shrunk_both_fail=" << shrunk_both_fail << "\n";
    }
    return 0;
}
