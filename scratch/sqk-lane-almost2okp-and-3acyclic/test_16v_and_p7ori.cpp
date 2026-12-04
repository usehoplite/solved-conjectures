#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1ULL << v); in[v] |= (1ULL << u); } }
    bool is_sc() const {
        auto reach = [&](const vector<u64>& adj) {
            u64 vis = 1ULL, q = 1ULL;
            while (q) { int u = __builtin_ctzll(q); q &= q - 1; u64 nxt = adj[u] & ~vis; vis |= nxt; q |= nxt; }
            return vis == ((1ULL << n) - 1ULL);
        };
        return reach(out) && reach(in);
    }
    bool is_sf_mask(u64 mask) const {
        u64 tmp = mask;
        while (tmp) { int v = __builtin_ctzll(tmp); tmp &= tmp - 1; if ((in[v] & mask) == 0) return false; }
        return true;
    }
    u64 reach2(u64 Q) const {
        u64 r1 = Q;
        for (int u = 0; u < n; u++) if ((Q >> u) & 1ULL) r1 |= out[u];
        u64 r2 = r1;
        for (int u = 0; u < n; u++) if ((r1 >> u) & 1ULL) r2 |= out[u];
        return r2;
    }
    bool is_qk(u64 Q) const {
        for (int u = 0; u < n; u++) if (((Q >> u) & 1ULL) && (out[u] & Q)) return false;
        return reach2(Q) == ((1ULL << n) - 1ULL);
    }
};

bool has_case1_partition(const Digraph& D) {
    int n = D.n, N = 1 << n;
    vector<uint8_t> acyc(N, 0);
    acyc[0] = 1;
    for (int m = 1; m < N; m++) {
        for (int v = 0; v < n; v++) {
            if (((m >> v) & 1) && (D.in[v] & m) == 0 && acyc[m ^ (1 << v)]) { acyc[m] = 1; break; }
        }
    }
    int all = N - 1;
    for (int a3 = 0; a3 < N; a3++) {
        if (!acyc[a3]) continue;
        int H = all ^ a3;
        if (H == 0 || !D.is_sf_mask(H)) continue;
        for (int a1 = H; ; a1 = (a1 - 1) & H) {
            if (acyc[a1] && acyc[H ^ a1]) return true;
            if (a1 == 0) break;
        }
    }
    return false;
}

int count_disj_qk_pairs(const Digraph& D) {
    int n = D.n;
    vector<u64> qks;
    // Backtrack independent sets? For n<=15, 2^15=32768 is instant!
    for (u64 m = 1; m < (1ULL << n); m++) {
        if (D.is_qk(m)) qks.push_back(m);
    }
    int pairs = 0;
    for (size_t i = 0; i < qks.size(); i++)
        for (size_t j = i + 1; j < qks.size(); j++)
            if ((qks[i] & qks[j]) == 0) pairs++;
    return pairs;
}

int main() {
    // Exact P7^ori (n=15): P7 on 0..6, i -> 7+i -> 14, and 14 -> 0!
    // Also test m = 1..7 leaves (n = 8+m) with 14 -> 0!
    for (int m = 1; m <= 7; m++) {
        int n = 8 + m;
        int hub = 7 + m;
        Digraph G(n);
        for (int i = 0; i < 7; i++)
            for (int d : {1, 2, 4}) G.add_arc(i, (i + d) % 7);
        for (int i = 0; i < m; i++) {
            G.add_arc(i, 7 + i);
            G.add_arc(7 + i, hub);
        }
        G.add_arc(hub, 0);
        int dp = count_disj_qk_pairs(G);
        bool c1 = has_case1_partition(G);
        cout << "P7^ori_exact(m=" << m << ", n=" << n << "): SC=" << G.is_sc()
             << " disj_pairs=" << dp << " has_case1=" << c1 << "\n";
    }
    // Also check P7 with m=4,5,6 leaves chosen as specific subsets of {0..6} (e.g. non-2-acyclic sets)!
    // Wait: in P7, EVERY 3-acyclic partition of P7 has A3 non-empty, and any 2-acyclic induced subdigraph of P7 has size <= 6!
    // For P7^ori_m to fail Case-1, H = D - A3 must fail to be source-free 2-acyclic for EVERY acyclic A3!
    // Test all subsets of {0..6} of size 4, 5, 6 as leaf-attachment sets!
    for (int m = 3; m <= 6; m++) {
        int found_no_c1 = 0;
        for (int sub = 0; sub < (1 << 7); sub++) {
            if (__builtin_popcount(sub) != m) continue;
            int n = 8 + m, hub = 7 + m;
            Digraph G(n);
            for (int i = 0; i < 7; i++)
                for (int d : {1, 2, 4}) G.add_arc(i, (i + d) % 7);
            int idx = 7;
            for (int i = 0; i < 7; i++) if ((sub >> i) & 1) {
                G.add_arc(i, idx);
                G.add_arc(idx, hub);
                idx++;
            }
            G.add_arc(hub, 0);
            if (!has_case1_partition(G)) {
                found_no_c1++;
                if (found_no_c1 == 1) {
                    cout << "FOUND NO-CASE-1 at n=" << n << " (m=" << m << ", sub=" << sub
                         << ", SC=" << G.is_sc() << ", disj_pairs=" << count_disj_qk_pairs(G) << ")\n";
                }
            }
        }
        cout << "m=" << m << " (n=" << 8 + m << "): no_case1_subsets=" << found_no_c1 << "\n";
    }
    return 0;
}
