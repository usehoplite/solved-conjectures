#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void rem_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_sf() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    bool is_sc() const {
        if (n <= 1) return true;
        uint32_t vis = 1u, q = 1u;
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            uint32_t nxt = out[u] & ~vis;
            vis |= nxt; q |= nxt;
        }
        if (vis != ((1u << n) - 1u)) return false;
        vis = 1u; q = 1u;
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            uint32_t nxt = in[u] & ~vis;
            vis |= nxt; q |= nxt;
        }
        return vis == ((1u << n) - 1u);
    }
};

bool is_acyclic(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask;
    while (rem) {
        uint32_t sources = 0;
        for (uint32_t m = rem; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            if ((D.in[v] & rem) == 0) sources |= (1u << v);
        }
        if (!sources) return false;
        rem &= ~sources;
    }
    return true;
}

uint32_t dag_kernel(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask;
    uint32_t K = 0;
    while (rem) {
        uint32_t srcs = 0;
        for (uint32_t m = rem; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            if ((D.in[v] & rem) == 0) srcs |= (1u << v);
        }
        K |= srcs;
        uint32_t covered = srcs;
        for (uint32_t m = srcs; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            covered |= (D.out[v] & rem);
        }
        rem &= ~covered;
    }
    return K;
}

uint32_t n_plus_closed(const Digraph& D, uint32_t S) {
    uint32_t res = S;
    for (uint32_t m = S; m; m &= m - 1) res |= D.out[__builtin_ctz(m)];
    return res;
}
uint32_t n_minus_open(const Digraph& D, uint32_t S) {
    uint32_t res = 0;
    for (uint32_t m = S; m; m &= m - 1) res |= D.in[__builtin_ctz(m)];
    return res;
}
uint32_t n_plus2_closed(const Digraph& D, uint32_t S) {
    return n_plus_closed(D, n_plus_closed(D, S));
}
bool is_indep(const Digraph& D, uint32_t S) {
    for (uint32_t m = S; m; m &= m - 1) if (D.out[__builtin_ctz(m)] & S) return false;
    return true;
}
bool is_strong_p(const Digraph& D, uint32_t Q1, uint32_t Q2) {
    uint32_t all = (1u << D.n) - 1u;
    if (Q1 & Q2) return false;
    if (!is_indep(D, Q1) || !is_indep(D, Q2)) return false;
    if ((n_plus_closed(D, Q1) | n_plus_closed(D, Q2)) != all) return false;
    if (n_plus2_closed(D, Q1) != all || n_plus2_closed(D, Q2) != all) return false;
    return true;
}

bool v1_in_covered_by_v2(const Digraph& D, uint32_t V1) {
    uint32_t V2 = ((1u << D.n) - 1u) ^ V1;
    for (uint32_t m = V1; m; m &= m - 1) {
        int v = __builtin_ctz(m);
        if ((D.in[v] & V2) == 0) return false;
    }
    return true;
}

bool test_thm33_gen(const Digraph& D, uint32_t V1, uint32_t& K1star, uint32_t& K2, uint32_t& U) {
    uint32_t all = (1u << D.n) - 1u;
    uint32_t V2 = all ^ V1;
    uint32_t K1 = dag_kernel(D, V1);
    K2 = dag_kernel(D, V2);
    uint32_t W = V2 & ~(K2 | n_plus_closed(D, K1) | n_minus_open(D, K1));
    uint32_t KW = dag_kernel(D, W);
    K1star = K1 | KW;
    U = all & ~n_plus2_closed(D, K1star);
    return is_strong_p(D, K1star, K2);
}

// Grow V1 from a starting 2-dicoloring (V1, V2) with V1 <= N^+(V2)
bool run_repair_grow(const Digraph& D, uint32_t V1_init, uint32_t& outQ1, uint32_t& outQ2) {
    uint32_t all = (1u << D.n) - 1u;
    uint32_t V1 = V1_init;
    for (int step = 0; step <= D.n; step++) {
        uint32_t K1s, K2, U;
        if (v1_in_covered_by_v2(D, V1) && test_thm33_gen(D, V1, K1s, K2, U)) {
            outQ1 = K1s; outQ2 = K2;
            return true;
        }
        uint32_t V2 = all ^ V1;
        uint32_t cands[3] = { U & V2, n_minus_open(D, U) & V2, V2 };
        bool moved = false;
        for (int p = 0; p < 3 && !moved; p++) {
            for (uint32_t m = cands[p]; m; m &= m - 1) {
                int x = __builtin_ctz(m);
                uint32_t nV1 = V1 | (1u << x);
                if (is_acyclic(D, nV1) && v1_in_covered_by_v2(D, nV1)) {
                    V1 = nV1;
                    moved = true;
                    break;
                }
            }
        }
        if (!moved) break;
    }
    return false;
}

// Given ANY 2-dicoloring (A, B) of D, run Grow+Swap!
bool run_grow_swap(const Digraph& D, uint32_t A, uint32_t& outQ1, uint32_t& outQ2) {
    uint32_t all = (1u << D.n) - 1u;
    uint32_t B = all ^ A;
    // Side 1: shrink A to minimal FVS V1 (grow B to maximal acyclic V2)
    uint32_t V1 = A, V2 = B;
    for (int v = 0; v < D.n; v++) {
        if (((V1 >> v) & 1u) && is_acyclic(D, V2 | (1u << v))) {
            V1 &= ~(1u << v); V2 |= (1u << v);
        }
    }
    if (run_repair_grow(D, V1, outQ1, outQ2)) return true;
    // Side 2: shrink B to minimal FVS (grow A to maximal acyclic)
    V1 = B; V2 = A;
    for (int v = 0; v < D.n; v++) {
        if (((V1 >> v) & 1u) && is_acyclic(D, V2 | (1u << v))) {
            V1 &= ~(1u << v); V2 |= (1u << v);
        }
    }
    if (run_repair_grow(D, V1, outQ1, outQ2)) return true;
    return false;
}

uint64_t canon6(const Digraph& D) {
    int p[6] = {0,1,2,3,4,5};
    uint64_t best = UINT64_MAX;
    do {
        uint64_t code = 0;
        for (int i = 0; i < 6; i++) {
            uint32_t o = D.out[p[i]];
            for (int j = 0; j < 6; j++) if ((o >> p[j]) & 1u) code |= (1ULL << (i*6 + j));
        }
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
    // 1. Exhaustive n=6 OriSC Delta^+<=2: test 1-minFVS + Grow + Swap AND ALL-minFVS + Grow + Swap!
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
        if (out_deg[u] < 2) {
            out_deg[u]++; cur.out[u] |= (1u << v); cur.in[v] |= (1u << u);
            dfs6(idx + 1);
            cur.out[u] &= ~(1u << v); cur.in[v] &= ~(1u << u); out_deg[u]--;
        }
        if (out_deg[v] < 2) {
            out_deg[v]++; cur.out[v] |= (1u << u); cur.in[u] |= (1u << v);
            dfs6(idx + 1);
            cur.out[v] &= ~(1u << u); cur.in[u] &= ~(1u << v); out_deg[v]--;
        }
    };
    dfs6(0);

    int gs_1 = 0, gs_all_2dc = 0;
    int fail_printed = 0;
    for (size_t gi = 0; gi < graphs6.size(); gi++) {
        const auto& D = graphs6[gi];
        uint32_t V2 = 0;
        for (int v = 0; v < 6; v++) if (is_acyclic(D, V2 | (1u << v))) V2 |= (1u << v);
        uint32_t V1 = 63u ^ V2;
        uint32_t Q1, Q2;
        if (run_grow_swap(D, V1, Q1, Q2)) gs_1++;
        else if (fail_printed < 3) {
            fail_printed++;
            print_graph(D, "n=6 1-minFVS Grow+Swap FAIL #" + to_string(gi));
        }

        bool all_ok = true;
        for (uint32_t A = 1; A < 63; A++) {
            if (is_acyclic(D, A) && is_acyclic(D, 63u ^ A)) {
                if (!run_grow_swap(D, A, Q1, Q2)) { all_ok = false; break; }
            }
        }
        if (all_ok) gs_all_2dc++;
    }
    cout << "[n=6 OriSC Delta^+<=2 (638)] 1-minFVS Grow+Swap=" << gs_1 << "/638, ALL-2dicol Grow+Swap=" << gs_all_2dc << "/638\n";

    // 2. Test SPARSE oriented Delta^+<=2 SF n=7..14 (1000 each) with 1 deterministic greedy 2-dicoloring + Grow+Swap!
    mt19937 rng(777);
    for (int n : {7, 8, 9, 10, 12, 14}) {
        int tested = 0, ok_t33 = 0, ok_gs = 0, ok_20 = 0;
        int printed = 0;
        while (tested < 500) {
            Digraph D(n);
            for (int u = 0; u < n; u++) {
                int d = (rng() % 2) + 1;
                vector<int> cands;
                for (int v = 0; v < n; v++) if (v != u && !D.has_arc(v, u)) cands.push_back(v);
                shuffle(cands.begin(), cands.end(), rng);
                for (int i = 0; i < min(d, (int)cands.size()); i++) D.add_arc(u, cands[i]);
            }
            if (!D.is_sf()) continue;
            // Find 1 greedy minimal FVS that is acyclic
            uint32_t all = (1u << n) - 1u;
            uint32_t V2 = 0;
            for (int v = 0; v < n; v++) if (is_acyclic(D, V2 | (1u << v))) V2 |= (1u << v);
            uint32_t V1 = all ^ V2;
            if (!is_acyclic(D, V1)) continue;
            tested++;
            uint32_t K1s, K2, U, Q1, Q2;
            if (test_thm33_gen(D, V1, K1s, K2, U)) ok_t33++;
            bool gs = run_grow_swap(D, V1, Q1, Q2);
            if (gs) ok_gs++;
            else if (printed < 1 && n <= 8) {
                printed++;
                print_graph(D, "Sparse Delta^+<=2 n=" + to_string(n) + " Grow+Swap FAIL (V1=" + to_string(V1) + ")");
            }
            bool ok = gs;
            for (int tr = 0; tr < 20 && !ok; tr++) {
                vector<int> ord(n); iota(ord.begin(), ord.end(), 0);
                shuffle(ord.begin(), ord.end(), rng);
                uint32_t rV2 = 0;
                for (int v : ord) if (is_acyclic(D, rV2 | (1u << v))) rV2 |= (1u << v);
                uint32_t rV1 = all ^ rV2;
                if (is_acyclic(D, rV1) && run_grow_swap(D, rV1, Q1, Q2)) ok = true;
            }
            if (ok) ok_20++;
        }
        cout << "[Sparse Ori SF Delta^+<=2 n=" << n << "] 1-T3.3=" << ok_t33
             << "/500, 1-Grow+Swap=" << ok_gs << "/500, 20-Grow+Swap=" << ok_20 << "/500\n";
    }

    // 3. Adversarial search on 2-dicolorable SF digraphs (trying to fail exists_gen_Thm33!)
    // Test 20,000 sparse random 2-dicolorable SF digraphs at n=7, 8, 9 (checking if ANY fails ALL 2-dicolorings!)
    for (int n : {7, 8}) {
        int fail_all = 0;
        int tested = 0;
        uint32_t all = (1u << n) - 1u;
        for (int t = 0; t < 2000; t++) {
            Digraph D(n);
            int k = 1 + (rng() % (n - 1));
            int p_int = 10 + (rng() % 40);
            int p_cross = 15 + (rng() % 40);
            for (int i = 0; i < k; i++) for (int j = i+1; j < k; j++) if ((int)(rng()%100) < p_int) D.add_arc(i, j);
            for (int i = k; i < n; i++) for (int j = i+1; j < n; j++) if ((int)(rng()%100) < p_int) D.add_arc(i, j);
            for (int i = 0; i < k; i++) for (int j = k; j < n; j++) {
                int r = rng() % 100;
                if (r < p_cross / 2) D.add_arc(i, j);
                else if (r < p_cross) D.add_arc(j, i);
            }
            if (!D.is_sf()) continue;
            tested++;
            uint32_t Q1, Q2;
            if (run_grow_swap(D, (1u << k) - 1u, Q1, Q2)) continue;
            // Check ALL 2-dicolorings
            bool found = false;
            for (uint32_t V1 = 1; V1 < all; V1++) {
                uint32_t V2 = all ^ V1;
                if (is_acyclic(D, V1) && is_acyclic(D, V2) && v1_in_covered_by_v2(D, V1)) {
                    uint32_t K1s, K2, U;
                    if (test_thm33_gen(D, V1, K1s, K2, U)) { found = true; break; }
                }
            }
            if (!found) {
                fail_all++;
                if (fail_all <= 2) print_graph(D, "NO-GEN-THM33 2-dicol SF n=" + to_string(n));
            }
        }
        cout << "[Sparse 2-dicol SF n=" << n << "] tested=" << tested << ", fail_ALL_gen_Thm33=" << fail_all << "\n";
    }
    return 0;
}
