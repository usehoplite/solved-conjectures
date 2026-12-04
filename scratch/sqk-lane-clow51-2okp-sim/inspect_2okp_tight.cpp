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
    void del_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
    }
};

uint64_t nplus(const Digraph& D, uint64_t Q) {
    uint64_t res = 0;
    for (uint64_t q = Q; q; q &= q - 1) res |= D.out[__builtin_ctzll(q)];
    return res;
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

void print_set(uint64_t m, int n) {
    cout << "{";
    bool first = true;
    for (int i = 0; i < n; ++i) if ((m >> i) & 1ULL) {
        if (!first) cout << ",";
        cout << i;
        first = false;
    }
    cout << "}";
}

int main() {
    mt19937_64 rng(999);
    int printed = 0;
    // Find several tight n=7,8,9 oriented sink-free 2-acyclic graphs with ONLY 1 disjoint covering pair!
    for (int n : {6, 7, 8, 9}) {
        for (int tr = 0; tr < 3000 && printed < 6; ++tr) {
            int n1 = n / 2;
            Digraph D(n);
            int p = 35 + (rng() % 40);
            for (int i = 0; i < n1; ++i)
                for (int j = i + 1; j < n1; ++j)
                    if ((int)(rng() % 100) < p) D.add_arc(i, j);
            for (int i = n1; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if ((int)(rng() % 100) < p) D.add_arc(i, j);
            for (int i = 0; i < n1; ++i)
                for (int j = n1; j < n; ++j) {
                    int r = rng() % 100;
                    if (r < p / 2) D.add_arc(i, j);
                    else if (r < p) D.add_arc(j, i);
                }
            bool ok = true;
            for (int u = 0; u < n; ++u) if (D.in[u] == 0 || D.out[u] == 0) ok = false;
            if (!ok) continue;

            vector<uint64_t> qks;
            enum_qks_rec(D, 0, 0, 0, qks);
            uint64_t all = (1ULL << n) - 1ULL;
            vector<pair<uint64_t, uint64_t>> pairs;
            for (size_t i = 0; i < qks.size(); ++i)
                for (size_t j = i + 1; j < qks.size(); ++j)
                    if ((qks[i] & qks[j]) == 0 && ((qks[i] | nplus(D, qks[i]) | qks[j] | nplus(D, qks[j])) == all))
                        pairs.push_back({qks[i], qks[j]});
            if (pairs.size() == 1 && qks.size() <= 8) {
                printed++;
                uint64_t A1 = (1ULL << n1) - 1ULL, A2 = all & ~A1;
                uint64_t K1 = out_kernel_acyclic(D, A1, 0, n1);
                uint64_t K2 = out_kernel_acyclic(D, A2, n1, n);
                cout << "\n--- Tight 2-acyclic n=" << n << " n1=" << n1 << " #QKs=" << qks.size() << " ---\n";
                cout << "K1="; print_set(K1, n); cout << " K2="; print_set(K2, n); cout << "\n";
                cout << "Unique pair: Q1="; print_set(pairs[0].first, n);
                cout << " Q2="; print_set(pairs[0].second, n); cout << "\n";
                cout << "All QKs: ";
                for (auto q : qks) { print_set(q, n); cout << " "; }
                cout << "\n";
                for (int u = 0; u < n; ++u) {
                    cout << "  " << u << " -> "; print_set(D.out[u], n); cout << "\n";
                }
            }
        }
    }

    // Also test a SPECIFIC hypothesis:
    // In a 2-OKP digraph D = A1 u A2, does there ALWAYS exist a disjoint covering pair (Q1, Q2)
    // such that Q1 u Q2 <= K1 u K2? (NO? Let's check!)
    // Wait: what about Q1 = out-kernel of A1 u ... ?
    // Let's check on 5,000 random 2-acyclic digraphs:
    // (H1) exists covering pair with Q1 u Q2 <= K1 u K2?
    // (H2) exists covering pair where Q1 is an out-kernel of some induced subgraph?
    // (H3) exists covering pair where EVERY vertex of Q1 is in K1 or K2?
    long long tot = 0, h1_ok = 0, q1_in_k1k2 = 0, both_subset_k1k2 = 0;
    for (int n : {6, 7, 8, 9}) {
        for (int tr = 0; tr < 1500; ++tr) {
            int n1 = 1 + (rng() % (n - 1));
            Digraph D(n);
            int p = 30 + (rng() % 50);
            for (int i = 0; i < n1; ++i)
                for (int j = i + 1; j < n1; ++j)
                    if ((int)(rng() % 100) < p) D.add_arc(i, j);
            for (int i = n1; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if ((int)(rng() % 100) < p) D.add_arc(i, j);
            for (int i = 0; i < n1; ++i)
                for (int j = n1; j < n; ++j) {
                    int r = rng() % 100;
                    if (r < p / 2) D.add_arc(i, j);
                    else if (r < p) D.add_arc(j, i);
                }
            bool ok = true;
            for (int u = 0; u < n; ++u) if (D.in[u] == 0) ok = false;
            if (!ok) continue;
            tot++;
            uint64_t all = (1ULL << n) - 1ULL;
            uint64_t A1 = (1ULL << n1) - 1ULL, A2 = all & ~A1;
            uint64_t K1 = out_kernel_acyclic(D, A1, 0, n1);
            uint64_t K2 = out_kernel_acyclic(D, A2, n1, n);
            vector<uint64_t> qks;
            enum_qks_rec(D, 0, 0, 0, qks);
            bool ok_h1 = false, ok_one = false;
            for (size_t i = 0; i < qks.size(); ++i)
                for (size_t j = i + 1; j < qks.size(); ++j)
                    if ((qks[i] & qks[j]) == 0 && ((qks[i] | nplus(D, qks[i]) | qks[j] | nplus(D, qks[j])) == all)) {
                        if (((qks[i] | qks[j]) & ~(K1 | K2)) == 0) ok_h1 = true;
                        if ((qks[i] & ~(K1 | K2)) == 0 || (qks[j] & ~(K1 | K2)) == 0) ok_one = true;
                    }
            if (ok_h1) h1_ok++;
            if (ok_one) q1_in_k1k2++;
        }
    }
    cout << "\nStats over " << tot << " random 2-acyclic: Q1uQ2<=K1uK2: " << h1_ok << "/" << tot
         << ", at least one <= K1uK2: " << q1_in_k1k2 << "/" << tot << "\n";
    return 0;
}
