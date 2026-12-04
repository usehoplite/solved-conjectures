#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    void rebuild_in() {
        in.assign(n, 0);
        for (int u = 0; u < n; ++u) {
            u64 m = out[u];
            while (m) { int v = __builtin_ctzll(m); m &= m - 1; in[v] |= (1ULL << u); }
        }
    }
    bool is_source_free(u64 sub) const {
        u64 m = sub;
        while (m) { int v = __builtin_ctzll(m); m &= m - 1; if ((in[v] & sub) == 0) return false; }
        return true;
    }
    u64 nplus(u64 S) const {
        u64 res = 0, m = S;
        while (m) { int u = __builtin_ctzll(m); m &= m - 1; res |= out[u]; }
        return res;
    }
    bool is_indep(u64 S) const { return (nplus(S) & S) == 0; }
    bool is_qk(u64 Q) const {
        if (!is_indep(Q)) return false;
        u64 d1 = Q | nplus(Q);
        u64 d2 = d1 | nplus(d1);
        u64 all = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
        return (d2 & all) == all;
    }
};

// Enumerate QKs of D (capped at limit) and check if any two are disjoint
void enum_qks(const Digraph& D, u64 allowed, u64 Q, u64 target, vector<u64>& out_qks, int limit) {
    if ((int)out_qks.size() >= limit) return;
    u64 d1 = Q | D.nplus(Q);
    u64 d2 = d1 | D.nplus(d1);
    u64 uncov = target & ~d2;
    if (uncov == 0) {
        out_qks.push_back(Q);
        return;
    }
    int best_cnt = 1000; u64 best_cands = 0;
    u64 m = uncov;
    while (m) {
        int v = __builtin_ctzll(m); m &= m - 1;
        u64 cands = (1ULL << v) | D.in[v];
        u64 in1 = D.in[v];
        while (in1) { int u = __builtin_ctzll(in1); in1 &= in1 - 1; cands |= D.in[u]; }
        cands &= allowed;
        int cnt = __builtin_popcountll(cands);
        if (cnt == 0) return;
        if (cnt < best_cnt) { best_cnt = cnt; best_cands = cands; if (cnt == 1) break; }
    }
    // To avoid duplicates, branch by forcing v's cover? Actually, standard branching without dedup is fine if we fix order,
    // or simply deduplicate via branching on one candidate u: either u in Q or u excluded from allowed!
    int u = __builtin_ctzll(best_cands);
    // Branch 1: include u
    enum_qks(D, allowed & ~((1ULL << u) | D.out[u] | D.in[u]), Q | (1ULL << u), target, out_qks, limit);
    // Branch 2: exclude u
    enum_qks(D, allowed & ~(1ULL << u), Q, target, out_qks, limit);
}

bool has_two_disjoint_qks(const Digraph& D, bool* has_np_cover = nullptr) {
    u64 all = (1ULL << D.n) - 1;
    vector<u64> qks;
    enum_qks(D, all, 0, all, qks, 5000);
    bool disj = false, np = false;
    for (size_t i = 0; i < qks.size(); ++i) {
        u64 d1_i = qks[i] | D.nplus(qks[i]);
        for (size_t j = i + 1; j < qks.size(); ++j) {
            if ((qks[i] & qks[j]) == 0) {
                disj = true;
                if (!has_np_cover) return true;
                u64 d1_j = qks[j] | D.nplus(qks[j]);
                if (((d1_i | d1_j) & all) == all) {
                    np = true;
                    *has_np_cover = true;
                    return true;
                }
            }
        }
    }
    if (has_np_cover) *has_np_cover = np;
    return disj;
}

mt19937_64 rng(999);

int main() {
    // 1. Test K_5 (regular tournament T_5) + private sinks!
    {
        // T_5: i -> i+1, i+2 (mod 5). Attach 1 private sink to each vertex (n=10).
        Digraph D(10);
        for (int i = 0; i < 5; ++i) {
            D.add_arc(i, (i + 1) % 5);
            D.add_arc(i, (i + 2) % 5);
            D.add_arc(i, 5 + i);
        }
        bool np = false;
        bool disj = has_two_disjoint_qks(D, &np);
        cout << "T_5 + 5 private sinks (n=10): disj=" << disj << " np_cover=" << np << "\n";
    }
    // 2. Test T_5 + 2-step sink trees? Wait: if each vertex i has a sink z_i, what if each vertex i has a 2-path? No, sinks only.
    // 3. Test 10,000 random 5-colorable digraphs (with high sink probability and digons/oriented) n=5..14
    int total = 0, no_disj = 0, no_np = 0;
    for (int t = 0; t < 10000; ++t) {
        int n = 5 + (rng() % 10);
        bool dig = (rng() & 1);
        double p = 0.15 + 0.65 * uniform_real_distribution<double>(0, 1)(rng);
        vector<int> col(n);
        for (int i = 0; i < n; ++i) col[i] = (i < 5) ? i : (rng() % 5);
        Digraph D(n);
        // Optionally make some vertices sinks (out-degree 0)
        int nsinks = rng() % (n / 2 + 1);
        for (int u = 0; u < n; ++u) {
            if (u >= n - nsinks) continue; // sink
            for (int v = 0; v < n; ++v) {
                if (u == v || col[u] == col[v]) continue;
                if (!dig && ((D.out[v] >> u) & 1)) continue;
                if (uniform_real_distribution<double>(0, 1)(rng) < p) D.add_arc(u, v);
            }
        }
        for (int v = 0; v < n; ++v) {
            if (D.in[v] == 0) {
                vector<int> cand;
                for (int u = 0; u < n - nsinks; ++u) if (u != v && col[u] != col[v]) cand.push_back(u);
                if (cand.empty()) { D.n = 0; break; }
                int u = cand[rng() % cand.size()];
                D.add_arc(u, v);
                if (!dig) { D.out[v] &= ~(1ULL << u); D.in[u] &= ~(1ULL << v); }
            }
        }
        if (D.n == 0 || !D.is_source_free((1ULL << n) - 1)) continue;
        total++;
        bool np = false;
        bool disj = has_two_disjoint_qks(D, &np);
        if (!disj) {
            no_disj++;
            cout << "FOUND 5-col WITHOUT TWO DISJOINT QKs! n=" << n << " dig=" << dig << "\n";
            break;
        }
        if (!np) no_np++;
    }
    cout << "Random 5-col (" << total << " digraphs): no_disj=" << no_disj << ", no_np_cover=" << no_np << "\n";
    return 0;
}
