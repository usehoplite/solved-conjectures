#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    void rem_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_sf() const { for (int i = 0; i < n; i++) if (in[i] == 0) return false; return true; }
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

// Enhanced Grow + 1-1 Swap repair:
// Starting from (V1, V2) with V1 <= N^+(V2):
// 1. Try Thm 3.3. If U != 0:
// 2. Try moving any x in V2 (preferring U, N^-(U)) to V1 keeping V1 acyclic & V1 <= N^+(V2).
// 3. If stuck, try a 1-1 swap: pick x in U (or N^-(U)) and y in V1 whose ONLY V2-in-neighbor is x,
//    and swap x <-> y (keeping both V1' and V2' acyclic and V1' <= N^+(V2'))!
bool run_repair_grow_11(const Digraph& D, uint32_t V1_init, uint32_t& outQ1, uint32_t& outQ2) {
    uint32_t all = (1u << D.n) - 1u;
    uint32_t V1 = V1_init;
    unordered_set<uint32_t> vis;
    for (int step = 0; step <= 2 * D.n; step++) {
        if (!vis.insert(V1).second) break;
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
                if (!vis.count(nV1) && is_acyclic(D, nV1) && v1_in_covered_by_v2(D, nV1)) {
                    V1 = nV1; moved = true; break;
                }
            }
        }
        if (moved) continue;
        // Try 1-1 swap (x in U or N^-(U), y in V1)
        uint32_t xc = (U | n_minus_open(D, U)) & V2;
        for (uint32_t mx = xc; mx && !moved; mx &= mx - 1) {
            int x = __builtin_ctz(mx);
            for (uint32_t my = V1; my && !moved; my &= my - 1) {
                int y = __builtin_ctz(my);
                uint32_t nV1 = (V1 & ~(1u << y)) | (1u << x);
                uint32_t nV2 = all ^ nV1;
                if (!vis.count(nV1) && is_acyclic(D, nV1) && is_acyclic(D, nV2) && v1_in_covered_by_v2(D, nV1)) {
                    V1 = nV1; moved = true; break;
                }
            }
        }
        if (!moved) break;
    }
    return false;
}

bool run_grow11_swap(const Digraph& D, uint32_t A, uint32_t& outQ1, uint32_t& outQ2) {
    uint32_t all = (1u << D.n) - 1u;
    uint32_t B = all ^ A;
    uint32_t V1 = A, V2 = B;
    for (int v = 0; v < D.n; v++)
        if (((V1 >> v) & 1u) && is_acyclic(D, V2 | (1u << v))) { V1 &= ~(1u << v); V2 |= (1u << v); }
    if (run_repair_grow_11(D, V1, outQ1, outQ2)) return true;
    V1 = B; V2 = A;
    for (int v = 0; v < D.n; v++)
        if (((V1 >> v) & 1u) && is_acyclic(D, V2 | (1u << v))) { V1 &= ~(1u << v); V2 |= (1u << v); }
    if (run_repair_grow_11(D, V1, outQ1, outQ2)) return true;
    return false;
}

// Count how many valid 2-dicolorings pass gen-Thm3.3
int count_gen_thm33(const Digraph& D, int& total_2dc) {
    uint32_t all = (1u << D.n) - 1u;
    int pass = 0;
    total_2dc = 0;
    for (uint32_t V1 = 1; V1 < all; V1++) {
        uint32_t V2 = all ^ V1;
        if (is_acyclic(D, V1) && is_acyclic(D, V2)) {
            total_2dc++;
            if (v1_in_covered_by_v2(D, V1)) {
                uint32_t K1s, K2, U;
                if (test_thm33_gen(D, V1, K1s, K2, U)) pass++;
            }
        }
    }
    return pass;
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
    mt19937 rng(9999);
    // 1. Test Grow11+Swap on the exact 30,000 adversarial 2-dicolorable SF graphs from before!
    for (int n : {6, 7, 8, 9, 10, 12}) {
        int fails = 0, tested = 0;
        for (int trial = 0; trial < 3000; trial++) {
            Digraph D(n);
            int k = 1 + (rng() % (n - 1));
            for (int i = 0; i + 1 < k; i++) D.add_arc(i, i + 1);
            for (int i = k; i + 1 < n; i++) D.add_arc(i, i + 1);
            for (int i = 0; i < n; i++) if (D.in[i] == 0) {
                int u = (i < k) ? (k + rng() % (n - k)) : (rng() % k);
                D.add_arc(u, i);
            }
            int extra = rng() % (2 * n);
            for (int e = 0; e < extra; e++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if ((u < k && v < k && u > v) || (u >= k && v >= k && u > v)) continue;
                D.add_arc(u, v);
            }
            if (!D.is_sf()) continue;
            tested++;
            uint32_t Q1, Q2;
            if (!run_grow11_swap(D, (1u << k) - 1u, Q1, Q2)) {
                fails++;
                if (fails == 1 && n <= 8) print_graph(D, "Grow11+Swap FAIL n=" + to_string(n));
            }
        }
        cout << "[ADV Grow11+Swap n=" << n << "] tested=" << tested << ", fails=" << fails << "\n";
    }

    // 2. SA search for a 2-dicolorable SF digraph with 0 passing gen-Thm3.3 2-dicolorings (n=6, 7, 8, 9)!
    for (int n : {6, 7, 8, 9}) {
        int best_score = 1e9;
        Digraph bestD(n);
        for (int restart = 0; restart < 40; restart++) {
            Digraph D(n);
            int k = n / 2;
            for (int i = 0; i + 1 < k; i++) D.add_arc(i, i + 1);
            for (int i = k; i + 1 < n; i++) D.add_arc(i, i + 1);
            D.add_arc(n - 1, 0);
            D.add_arc(k - 1, k);
            int tot;
            int cur_score = count_gen_thm33(D, tot);
            if (cur_score < best_score) { best_score = cur_score; bestD = D; }
            for (int iter = 0; iter < 300 && best_score > 0; iter++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                // Keep planted 2-dicoloring acyclic!
                if ((u < k && v < k && u > v) || (u >= k && v >= k && u > v)) continue;
                Digraph cand = D;
                if (cand.has_arc(u, v)) cand.rem_arc(u, v);
                else cand.add_arc(u, v);
                if (!cand.is_sf()) continue;
                int ctot;
                int sc = count_gen_thm33(cand, ctot);
                if (sc <= cur_score || (rng() % 100) < 10) {
                    D = cand; cur_score = sc;
                    if (sc < best_score) { best_score = sc; bestD = D; }
                }
            }
        }
        cout << "[SA n=" << n << "] min passing gen-Thm3.3 2-dicolorings = " << best_score << "\n";
        if (best_score <= 1) print_graph(bestD, "SA MIN n=" + to_string(n) + " score=" + to_string(best_score));
    }
    return 0;
}
