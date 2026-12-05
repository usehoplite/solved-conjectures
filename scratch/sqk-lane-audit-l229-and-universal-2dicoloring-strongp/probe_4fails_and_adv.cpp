#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_sf() const { for (int i = 0; i < n; i++) if (in[i] == 0) return false; return true; }
    bool is_sc() const {
        if (n <= 1) return true;
        uint32_t vis = 1u, q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = out[u] & ~vis; vis |= nxt; q |= nxt; }
        if (vis != ((1u << n) - 1u)) return false;
        vis = 1u; q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = in[u] & ~vis; vis |= nxt; q |= nxt; }
        return vis == ((1u << n) - 1u);
    }
};

bool is_acyclic(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask;
    while (rem) {
        uint32_t s = 0;
        for (uint32_t m = rem; m; m &= m - 1) { int v = __builtin_ctz(m); if ((D.in[v] & rem) == 0) s |= (1u << v); }
        if (!s) return false;
        rem &= ~s;
    }
    return true;
}
uint32_t dag_kernel(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask, K = 0;
    while (rem) {
        uint32_t s = 0;
        for (uint32_t m = rem; m; m &= m - 1) { int v = __builtin_ctz(m); if ((D.in[v] & rem) == 0) s |= (1u << v); }
        K |= s;
        uint32_t cov = s;
        for (uint32_t m = s; m; m &= m - 1) cov |= (D.out[__builtin_ctz(m)] & rem);
        rem &= ~cov;
    }
    return K;
}
uint32_t n_plus_closed(const Digraph& D, uint32_t S) {
    uint32_t r = S; for (uint32_t m = S; m; m &= m - 1) r |= D.out[__builtin_ctz(m)]; return r;
}
uint32_t n_minus_open(const Digraph& D, uint32_t S) {
    uint32_t r = 0; for (uint32_t m = S; m; m &= m - 1) r |= D.in[__builtin_ctz(m)]; return r;
}
uint32_t n_plus2_closed(const Digraph& D, uint32_t S) { return n_plus_closed(D, n_plus_closed(D, S)); }
bool is_indep(const Digraph& D, uint32_t S) {
    for (uint32_t m = S; m; m &= m - 1) if (D.out[__builtin_ctz(m)] & S) return false; return true;
}
bool is_strong_p(const Digraph& D, uint32_t Q1, uint32_t Q2) {
    uint32_t all = (1u << D.n) - 1u;
    if ((Q1 & Q2) || !is_indep(D, Q1) || !is_indep(D, Q2)) return false;
    if ((n_plus_closed(D, Q1) | n_plus_closed(D, Q2)) != all) return false;
    return n_plus2_closed(D, Q1) == all && n_plus2_closed(D, Q2) == all;
}
bool v1_in_covered_by_v2(const Digraph& D, uint32_t V1) {
    uint32_t V2 = ((1u << D.n) - 1u) ^ V1;
    for (uint32_t m = V1; m; m &= m - 1) if ((D.in[__builtin_ctz(m)] & V2) == 0) return false;
    return true;
}
bool test_thm33_gen(const Digraph& D, uint32_t V1, uint32_t& K1star, uint32_t& K2, uint32_t& U) {
    uint32_t all = (1u << D.n) - 1u;
    uint32_t V2 = all ^ V1;
    uint32_t K1 = dag_kernel(D, V1);
    K2 = dag_kernel(D, V2);
    uint32_t W = V2 & ~(K2 | n_plus_closed(D, K1) | n_minus_open(D, K1));
    K1star = K1 | dag_kernel(D, W);
    U = all & ~n_plus2_closed(D, K1star);
    return is_strong_p(D, K1star, K2);
}

bool run_repair_grow(const Digraph& D, uint32_t V1_init, uint32_t& outQ1, uint32_t& outQ2) {
    uint32_t all = (1u << D.n) - 1u;
    uint32_t V1 = V1_init;
    for (int step = 0; step <= D.n; step++) {
        uint32_t K1s, K2, U;
        if (v1_in_covered_by_v2(D, V1) && test_thm33_gen(D, V1, K1s, K2, U)) {
            outQ1 = K1s; outQ2 = K2; return true;
        }
        uint32_t V2 = all ^ V1;
        uint32_t cands[3] = { U & V2, n_minus_open(D, U) & V2, V2 };
        bool moved = false;
        for (int p = 0; p < 3 && !moved; p++) {
            for (uint32_t m = cands[p]; m; m &= m - 1) {
                int x = __builtin_ctz(m);
                uint32_t nV1 = V1 | (1u << x);
                if (is_acyclic(D, nV1) && v1_in_covered_by_v2(D, nV1)) {
                    V1 = nV1; moved = true; break;
                }
            }
        }
        if (!moved) break;
    }
    return false;
}

bool run_grow_swap(const Digraph& D, uint32_t A, uint32_t& outQ1, uint32_t& outQ2) {
    uint32_t all = (1u << D.n) - 1u;
    uint32_t B = all ^ A;
    uint32_t V1 = A, V2 = B;
    for (int v = 0; v < D.n; v++)
        if (((V1 >> v) & 1u) && is_acyclic(D, V2 | (1u << v))) { V1 &= ~(1u << v); V2 |= (1u << v); }
    if (run_repair_grow(D, V1, outQ1, outQ2)) return true;
    V1 = B; V2 = A;
    for (int v = 0; v < D.n; v++)
        if (((V1 >> v) & 1u) && is_acyclic(D, V2 | (1u << v))) { V1 &= ~(1u << v); V2 |= (1u << v); }
    if (run_repair_grow(D, V1, outQ1, outQ2)) return true;
    return false;
}

// NEW IDEA: What if we don't even shrink A to minimal FVS first — just grow A directly if A <= N^+(B),
// OR even simpler: Iterative Bi-Kernel / Alternating-Grow!
// WAIT: What if we also test if EVERY 2-dicoloring (A, B) has a Strong-P pair via:
//   Given ANY 2-dicoloring (A, B), take K1 = ker(D[A]) and K2 = ker(D[B])!
//   Wait: does (K1, K2) fail only on vertices in A\N^+2[K2] or B\N^+2[K1]?
//   Let's also test: "Does there exist ANY 2-dicolorable SF digraph that FAILS Grow+Swap on a planted (A, B)?"
//   AND "Does there exist ANY 2-dicolorable SF digraph that FAILS Thm 3.3 across ALL 2-dicolorings?"

uint64_t canon6(const Digraph& D) {
    int p[6] = {0,1,2,3,4,5}; uint64_t best = UINT64_MAX;
    do {
        uint64_t code = 0;
        for (int i = 0; i < 6; i++) { uint32_t o = D.out[p[i]]; for (int j = 0; j < 6; j++) if ((o >> p[j]) & 1u) code |= (1ULL << (i*6 + j)); }
        if (code < best) best = code;
    } while (next_permutation(p, p+6));
    return best;
}

void print_graph(const Digraph& D, const string& label) {
    cout << "=== " << label << " (n=" << D.n << ") ===\n";
    for (int i = 0; i < D.n; i++) {
        cout << "  " << i << " -> {";
        bool f = true;
        for (int j = 0; j < D.n; j++) if (D.has_arc(i, j)) { if (!f) cout << ","; cout << j; f = false; }
        cout << "}\n";
    }
}

int main() {
    // 1. Inspect the 4 n=6 OriSC graphs where SOME 2-dicoloring failed Grow+Swap
    vector<pair<int,int>> pairs6;
    for (int i = 0; i < 6; i++) for (int j = i+1; j < 6; j++) pairs6.push_back({i, j});
    unordered_set<uint64_t> seen;
    vector<Digraph> graphs6;
    int out_deg[6] = {0};
    Digraph cur(6);
    function<void(int)> dfs6 = [&](int idx) {
        if (idx == 15) {
            if (!cur.is_sf() || !cur.is_sc()) return;
            if (seen.insert(canon6(cur)).second) graphs6.push_back(cur);
            return;
        }
        int u = pairs6[idx].first, v = pairs6[idx].second;
        dfs6(idx + 1);
        if (out_deg[u] < 2) { out_deg[u]++; cur.out[u] |= (1u << v); cur.in[v] |= (1u << u); dfs6(idx + 1); cur.out[u] &= ~(1u << v); cur.in[v] &= ~(1u << u); out_deg[u]--; }
        if (out_deg[v] < 2) { out_deg[v]++; cur.out[v] |= (1u << u); cur.in[u] |= (1u << v); dfs6(idx + 1); cur.out[v] &= ~(1u << u); cur.in[u] &= ~(1u << v); out_deg[v]--; }
    };
    dfs6(0);

    for (size_t gi = 0; gi < graphs6.size(); gi++) {
        const auto& D = graphs6[gi];
        for (uint32_t A = 1; A < 63; A++) {
            if (is_acyclic(D, A) && is_acyclic(D, 63u ^ A)) {
                uint32_t Q1, Q2;
                if (!run_grow_swap(D, A, Q1, Q2)) {
                    print_graph(D, "n=6 FAIL #" + to_string(gi) + " A=" + bitset<6>(A).to_string());
                    // Show what happened on Side 1 and Side 2
                    for (int side = 0; side < 2; side++) {
                        uint32_t V1 = (side == 0 ? A : (63u ^ A)), V2 = 63u ^ V1;
                        for (int v = 0; v < 6; v++) if (((V1 >> v) & 1u) && is_acyclic(D, V2 | (1u << v))) { V1 &= ~(1u << v); V2 |= (1u << v); }
                        uint32_t K1s, K2, U;
                        test_thm33_gen(D, V1, K1s, K2, U);
                        cout << "  side " << side << ": shrunk V1=" << bitset<6>(V1) << " K1*=" << bitset<6>(K1s) << " K2=" << bitset<6>(K2) << " U=" << bitset<6>(U) << "\n";
                    }
                    break;
                }
            }
        }
    }

    // 2. Heavy stress test on 2-dicolorable SF digraphs (trying hard to break Grow+Swap!)
    // Include: sparse, 2-out-regular, 2-in-regular, bipartite-like, long-path DAGs!
    mt19937 rng(2026);
    int fail_gs = 0, tested_gs = 0;
    int fail_any_t33 = 0;
    for (int n : {6, 7, 8, 9, 10, 12}) {
        int f_n = 0, t_n = 0;
        for (int trial = 0; trial < 5000; trial++) {
            Digraph D(n);
            int k = 1 + (rng() % (n - 1));
            // Make sparse or path-heavy DAGs to create long distances!
            int mode = trial % 3;
            if (mode == 0) {
                // Long directed paths in A and B
                for (int i = 0; i + 1 < k; i++) D.add_arc(i, i + 1);
                for (int i = k; i + 1 < n; i++) D.add_arc(i, i + 1);
                // Add minimal cross arcs to make SF
                for (int i = 0; i < n; i++) {
                    if (D.in[i] == 0) {
                        int u = (i < k) ? (k + rng() % (n - k)) : (rng() % k);
                        D.add_arc(u, i);
                    }
                }
                // Plus a few random extra arcs preserving acyclicity of A and B
                int extra = rng() % n;
                for (int e = 0; e < extra; e++) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    if ((u < k && v < k && u > v) || (u >= k && v >= k && u > v)) continue;
                    if (!D.has_arc(v, u)) D.add_arc(u, v);
                }
            } else if (mode == 1) {
                // Random sparse 2-dicolorable
                for (int i = 0; i < k; i++) for (int j = i + 1; j < k; j++) if ((rng() % 100) < 25) D.add_arc(i, j);
                for (int i = k; i < n; i++) for (int j = i + 1; j < n; j++) if ((rng() % 100) < 25) D.add_arc(i, j);
                for (int i = 0; i < k; i++) for (int j = k; j < n; j++) {
                    int r = rng() % 100;
                    if (r < 12) D.add_arc(i, j);
                    else if (r < 24) D.add_arc(j, i);
                }
                for (int i = 0; i < n; i++) if (D.in[i] == 0) {
                    int u = (i < k) ? (k + rng() % (n - k)) : (rng() % k);
                    D.add_arc(u, i);
                }
            } else {
                // With digons!
                for (int i = 0; i + 1 < k; i++) D.add_arc(i, i + 1);
                for (int i = k; i + 1 < n; i++) D.add_arc(i, i + 1);
                for (int i = 0; i < k; i++) for (int j = k; j < n; j++) {
                    if ((rng() % 100) < 15) D.add_arc(i, j);
                    if ((rng() % 100) < 15) D.add_arc(j, i);
                }
                for (int i = 0; i < n; i++) if (D.in[i] == 0) {
                    int u = (i < k) ? (k + rng() % (n - k)) : (rng() % k);
                    D.add_arc(u, i);
                }
            }
            if (!D.is_sf()) continue;
            t_n++; tested_gs++;
            uint32_t A = (1u << k) - 1u;
            uint32_t Q1, Q2;
            if (!run_grow_swap(D, A, Q1, Q2)) {
                f_n++; fail_gs++;
                if (f_n == 1 && n <= 8) {
                    print_graph(D, "ADV Grow+Swap FAIL n=" + to_string(n) + " k=" + to_string(k));
                    // Check if ANY 2-dicoloring works!
                    uint32_t all = (1u << n) - 1u;
                    bool any = false;
                    for (uint32_t V1 = 1; V1 < all; V1++) {
                        if (is_acyclic(D, V1) && is_acyclic(D, all ^ V1) && v1_in_covered_by_v2(D, V1)) {
                            uint32_t K1s, K2, U;
                            if (test_thm33_gen(D, V1, K1s, K2, U)) { any = true; break; }
                        }
                    }
                    cout << "  exists_gen_Thm33 on this graph? " << (any ? "YES" : "NO") << "\n";
                    if (!any) fail_any_t33++;
                }
            }
        }
        cout << "[ADV 2-dicol SF n=" << n << "] tested=" << t_n << ", Grow+Swap fails=" << f_n << "\n";
    }
    return 0;
}
