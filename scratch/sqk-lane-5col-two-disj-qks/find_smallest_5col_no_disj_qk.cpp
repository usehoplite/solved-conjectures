#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1ULL << v); in[v] |= (1ULL << u); } }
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
};

void enum_indep_ext(const Digraph& D, u64 allowed, u64 Q, vector<u64>& out_qks) {
    out_qks.push_back(Q);
    while (allowed) {
        int u = __builtin_ctzll(allowed);
        allowed &= allowed - 1;
        enum_indep_ext(D, allowed & ~(D.out[u] | D.in[u]), Q | (1ULL << u), out_qks);
    }
}

void enum_all_qks(const Digraph& D, u64 allowed, u64 Q, u64 target, vector<u64>& out_qks) {
    u64 d1 = Q | D.nplus(Q);
    u64 d2 = d1 | D.nplus(d1);
    u64 uncov = target & ~d2;
    if (!uncov) { enum_indep_ext(D, allowed, Q, out_qks); return; }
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
    int u = __builtin_ctzll(best_cands);
    enum_all_qks(D, allowed & ~((1ULL << u) | D.out[u] | D.in[u]), Q | (1ULL << u), target, out_qks);
    enum_all_qks(D, allowed & ~(1ULL << u), Q, target, out_qks);
}

bool has_np_cover(const Digraph& D, int& num_qks) {
    u64 all = (1ULL << D.n) - 1;
    vector<u64> qks;
    enum_all_qks(D, all, 0, all, qks);
    num_qks = (int)qks.size();
    for (size_t i = 0; i < qks.size(); ++i) {
        u64 d1_i = qks[i] | D.nplus(qks[i]);
        for (size_t j = i + 1; j < qks.size(); ++j) {
            if ((qks[i] & qks[j]) == 0) {
                u64 d1_j = qks[j] | D.nplus(qks[j]);
                if (((d1_i | d1_j) & all) == all) return true;
            }
        }
    }
    return false;
}

mt19937_64 rng(42);

int main() {
    // Search for smallest sink-free 5-colorable K with NO 2-disjoint-QK N^+-cover!
    // (Also check sink-bearing K)
    for (int sf = 1; sf >= 0; --sf) {
        cout << "=== Searching " << (sf ? "SINK-FREE" : "SINK-BEARING") << " oriented 5-colorable K with NO 2-disj-QK N+-cover ===\n";
        bool found = false;
        for (int n = 5; n <= 12 && !found; ++n) {
            for (int trial = 0; trial < 40000 && !found; ++trial) {
                vector<int> col(n);
                for (int i = 0; i < n; ++i) col[i] = (i < 5) ? i : (rng() % 5);
                Digraph D(n);
                double p = 0.25 + 0.55 * uniform_real_distribution<double>(0, 1)(rng);
                for (int u = 0; u < n; ++u) for (int v = u + 1; v < n; ++v) {
                    if (col[u] == col[v]) continue;
                    if (uniform_real_distribution<double>(0, 1)(rng) < p) {
                        if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                    }
                }
                if (!D.is_source_free((1ULL << n) - 1)) continue;
                if (sf) {
                    bool ok_sf = true;
                    for (int v = 0; v < n; ++v) if (D.out[v] == 0) { ok_sf = false; break; }
                    if (!ok_sf) continue;
                }
                int nq = 0;
                if (!has_np_cover(D, nq)) {
                    found = true;
                    cout << "FOUND! n(K)=" << n << " (so n(K+)=" << 2*n << "), num_qks(K)=" << nq << "\n";
                    for (int u = 0; u < n; ++u) {
                        cout << "  v" << u << "(c" << col[u] << ") ->";
                        for (int v = 0; v < n; ++v) if ((D.out[u] >> v) & 1) cout << " " << v;
                        cout << "\n";
                    }
                    // Verify K+ directly has ZERO disjoint QK pairs!
                    // Actually minimize the number of private sinks needed!
                    vector<u64> qks;
                    u64 all = (1ULL << n) - 1;
                    enum_all_qks(D, all, 0, all, qks);
                    // Check K+ with all n private sinks (if 2*n <= 24)
                    Digraph Kplus(2 * n);
                    for (int u = 0; u < n; ++u) {
                        for (int v = 0; v < n; ++v) if ((D.out[u] >> v) & 1) Kplus.add_arc(u, v);
                        Kplus.add_arc(u, n + u);
                    }
                    // Check directly on Kplus: for every pair of QKs (Q1, Q2) of K, there is some v not in N^+[Q1] u N^+[Q2]!
                    // And let's also check if a SMALLER subset of sinks suffices!
                    int best_sinks = n;
                    u64 best_mask = all;
                    for (u64 mask = 1; mask < (1ULL << n); ++mask) {
                        if (__builtin_popcountll(mask) >= best_sinks) continue;
                        bool fails = true;
                        for (size_t i = 0; i < qks.size() && fails; ++i) {
                            u64 d1_i = qks[i] | D.nplus(qks[i]);
                            for (size_t j = i + 1; j < qks.size(); ++j) {
                                if ((qks[i] & qks[j]) == 0) {
                                    u64 d1_j = qks[j] | D.nplus(qks[j]);
                                    if (((d1_i | d1_j) & mask) == mask) { fails = false; break; }
                                }
                            }
                        }
                        if (fails) { best_sinks = __builtin_popcountll(mask); best_mask = mask; }
                    }
                    cout << "  Minimal private sinks needed: " << best_sinks << " (total order " << (n + best_sinks) << "), vertices:";
                    for (int v = 0; v < n; ++v) if (best_mask & (1ULL << v)) cout << " " << v;
                    cout << "\n";
                }
            }
        }
    }
    return 0;
}
