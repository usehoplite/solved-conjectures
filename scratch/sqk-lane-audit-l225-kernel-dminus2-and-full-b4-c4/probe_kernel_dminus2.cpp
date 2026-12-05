#include <bits/stdc++.h>
using namespace std;

// Fast bitmask ops for n <= 20
using Mask = uint32_t;

struct Digraph {
    int n;
    vector<Mask> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_edge(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    Mask n1(Mask S) const {
        Mask res = S;
        for (int u = 0; u < n; u++) if (S & (1u << u)) res |= out[u];
        return res;
    }
    Mask n2(Mask S) const {
        return n1(n1(S));
    }
    bool is_indep(Mask S) const {
        for (int u = 0; u < n; u++) if ((S & (1u << u)) && (out[u] & S)) return false;
        return true;
    }
    bool is_qk(Mask S) const {
        return is_indep(S) && n2(S) == ((1u << n) - 1);
    }
};

// Check if induced subgraph on `verts` has an outward kernel
Mask find_kernel(const Digraph& D, Mask verts) {
    // Backtracking on independent sets covering verts
    vector<int> vs;
    for (int i = 0; i < D.n; i++) if (verts & (1u << i)) vs.push_back(i);
    int m = vs.size();
    Mask found = 0;
    bool ok = false;
    function<void(int, Mask, Mask)> dfs = [&](int idx, Mask cur, Mask cov) {
        if (ok) return;
        if (cov == verts) { found = cur; ok = true; return; }
        if (idx == m) return;
        int v = vs[idx];
        // Option 1: include v if independent of cur
        if (((D.out[v] | D.in[v]) & cur) == 0) {
            dfs(idx + 1, cur | (1u << v), cov | ((D.out[v] | (1u << v)) & verts));
        }
        if (ok) return;
        // Option 2: skip v (only feasible if v can still be covered by later vertices)
        // Prune: check if v is covered or has an in-neighbor among remaining vertices
        Mask rem = 0;
        for (int j = idx + 1; j < m; j++) rem |= (1u << vs[j]);
        if ((cov & (1u << v)) || (D.in[v] & rem)) {
            dfs(idx + 1, cur, cov);
        }
    };
    dfs(0, 0, 0);
    return ok ? found : 0;
}

// Find all odd directed cycles in H = D - K (since Delta^-(H) <= 1, components are disjoint!)
vector<vector<int>> get_odd_cycles(const Digraph& D, Mask K) {
    int n = D.n;
    Mask H = ((1u << n) - 1) ^ K;
    vector<int> par(n, -1);
    for (int v = 0; v < n; v++) {
        if (!(H & (1u << v))) continue;
        Mask inH = D.in[v] & H;
        if (inH) par[v] = __builtin_ctz(inH);
    }
    vector<int> state(n, 0); // 0=unvisited, 1=visiting, 2=done
    vector<vector<int>> odd_cycles;
    for (int v = 0; v < n; v++) {
        if (!(H & (1u << v)) || state[v]) continue;
        vector<int> path;
        int cur = v;
        while (cur != -1 && state[cur] == 0) {
            state[cur] = 1;
            path.push_back(cur);
            cur = par[cur];
        }
        if (cur != -1 && state[cur] == 1) {
            // Found cycle!
            vector<int> cyc;
            for (int i = (int)path.size() - 1; i >= 0; i--) {
                cyc.push_back(path[i]);
                if (path[i] == cur) break;
            }
            if (cyc.size() % 2 == 1) odd_cycles.push_back(cyc);
        }
        for (int x : path) state[x] = 2;
    }
    return odd_cycles;
}

// Build almost-kernel Q1 of H = D - K missing exactly U (one vertex per odd cycle)
Mask build_almost_kernel(const Digraph& D, Mask K, Mask U) {
    int n = D.n;
    Mask H = ((1u << n) - 1) ^ K;
    Mask rem = H ^ U;
    // H \ U has no odd cycles and Delta^- <= 1, so it has a unique/greedy kernel!
    // Compute kernel of DAG / even-cycle components of H \ U:
    Mask Q1 = 0;
    Mask active = rem;
    // 1. Peel sources iteratively (acyclic part)
    while (true) {
        Mask sources = 0;
        for (int v = 0; v < n; v++) {
            if ((active & (1u << v)) && ((D.in[v] & active) == 0)) {
                sources |= (1u << v);
            }
        }
        if (!sources) break;
        Q1 |= sources;
        Mask cov = sources;
        for (int v = 0; v < n; v++) if (sources & (1u << v)) cov |= (D.out[v] & active);
        active &= ~cov;
    }
    // 2. Remaining active vertices are pure even cycles (and trees off them): pick alternating on each even cycle
    while (active) {
        int start = __builtin_ctz(active);
        // Walk back to find cycle
        int cur = start;
        vector<int> vis(n, 0);
        while (!vis[cur]) {
            vis[cur] = 1;
            cur = __builtin_ctz(D.in[cur] & active);
        }
        // cur is on an even cycle; add cur to Q1, remove cur and N+(cur), then peel sources again!
        Q1 |= (1u << cur);
        active &= ~((1u << cur) | (D.out[cur] & active));
        while (true) {
            Mask sources = 0;
            for (int v = 0; v < n; v++) {
                if ((active & (1u << v)) && ((D.in[v] & active) == 0)) {
                    sources |= (1u << v);
                }
            }
            if (!sources) break;
            Q1 |= sources;
            Mask cov = sources;
            for (int v = 0; v < n; v++) if (sources & (1u << v)) cov |= (D.out[v] & active);
            active &= ~cov;
        }
    }
    return Q1;
}

// Test:
// (1) Fixed K mate: Q0 = K, Q1 = build_almost_kernel(H, U)
// (2) B_K-transfer: Q0 = K \ B_K, Q1 = build_almost_kernel(H, U) U B_K
// (3) General Strong-P via B_K-transfer OR single-vertex K-drop with kernel/almost-kernel
int test_mechanisms(const Digraph& D, Mask K) {
    auto ocs = get_odd_cycles(D, K);
    int r = ocs.size();
    if (r == 0) return 1; // H is odd-cycle-free -> kernel of H is Strong-P mate!
    // Enumerate transversals U (product of cycle sizes; small since r <= 3, |C|=3 -> <= 27)
    bool fixed_ok = false, bk_ok = false;
    function<void(int, Mask)> enum_U = [&](int idx, Mask U) {
        if (fixed_ok) return;
        if (idx == r) {
            Mask Q1 = build_almost_kernel(D, K, U);
            Mask BK = 0;
            for (int q = 0; q < D.n; q++) {
                if ((K & (1u << q)) && ((D.in[q] & ~U) == 0)) BK |= (1u << q);
            }
            if (BK == 0) {
                if (D.is_qk(Q1)) fixed_ok = true;
                return;
            }
            Mask Q0p = K ^ BK;
            Mask Q1p = Q1 | BK;
            if (D.is_qk(Q0p) && D.is_qk(Q1p) && ((D.n1(Q0p) | D.n1(Q1p)) == ((1u << D.n) - 1))) {
                bk_ok = true;
            }
            return;
        }
        for (int u : ocs[idx]) enum_U(idx + 1, U | (1u << u));
    };
    enum_U(0, 0);
    if (fixed_ok) return 1;
    if (bk_ok) return 2;
    return 0;
}

bool has_any_strong_p(const Digraph& D);
bool test_ku_move(const Digraph& D, Mask K);

int main() {
    mt19937 rng(20261205);

    // Test 1: Lane 225's 15-vertex 2-in-regular witness Z1 U Z2 + {q_{i,j}}
    {
        Digraph D(15);
        // Z1 = {0,1,2} C3, Z2 = {3,4,5} C3
        D.add_edge(0,1); D.add_edge(1,2); D.add_edge(2,0);
        D.add_edge(3,4); D.add_edge(4,5); D.add_edge(5,3);
        // K = {6..14}: q_{i,j} = 6 + 3*i + (j-3)
        Mask K = 0;
        for (int i = 0; i < 3; i++) {
            for (int j = 0; j < 3; j++) {
                int q = 6 + 3*i + j;
                K |= (1u << q);
                D.add_edge(i, q);
                D.add_edge(3 + j, q);
            }
        }
        // K -> H arcs so every v in {0..5} has 1 in-neighbor in K (total in-deg = 2 everywhere!)
        D.add_edge(6, 0); D.add_edge(7, 1); D.add_edge(8, 2);
        D.add_edge(9, 3); D.add_edge(10, 4); D.add_edge(11, 5);
        // Check 2-in-regular
        bool reg2 = true;
        for (int v = 0; v < 15; v++) if (__builtin_popcount(D.in[v]) != 2) reg2 = false;
        int res = test_mechanisms(D, K);
        cout << "15v 2-in-reg witness: 2-in-reg=" << reg2
             << " K_is_kernel=" << (D.is_indep(K) && D.n1(K) == ((1u<<15)-1))
             << " mechanism=" << res << " (1=fixedK, 2=BK-transfer)\n";
    }

    // Test 2: Adversarial multi-odd-cycle kernel-admitting Delta^- <= 2 SF digraphs (n = 8..16)
    // Specifically force 2 or 3 odd cycles C3 in H = D - K, and pack K with d^-=1 and d^-=2 vertices!
    int total = 0, c_fixed = 0, c_bk = 0, c_ku = 0, c_fail = 0, c_sp_fail = 0;
    int total_2in = 0, c2_fixed = 0, c2_bk = 0, c2_ku = 0, c2_fail = 0;
    for (int trial = 0; trial < 25000; trial++) {
        int r = (trial % 3 == 0) ? 1 : (trial % 3 == 1 ? 2 : 3); // number of C3s in H
        int h_sz = 3 * r + (rng() % 3);
        int k_sz = max(2, min(16 - h_sz, 2 + (int)(rng() % 7)));
        int n = h_sz + k_sz;
        if (n > 16) continue;
        Digraph D(n);
        Mask K = 0;
        for (int i = h_sz; i < n; i++) K |= (1u << i);
        // Build r disjoint C3s in H = {0..h_sz-1}
        for (int c = 0; c < r; c++) {
            int a = 3*c, b = 3*c+1, d = 3*c+2;
            D.add_edge(a, b); D.add_edge(b, d); D.add_edge(d, a);
        }
        // Extra vertices in H hang off random earlier vertices in H (optional)
        for (int v = 3*r; v < h_sz; v++) {
            if (rng() % 2) D.add_edge(rng() % v, v);
        }
        // Make K a kernel: each v in H gets 1 in-neighbor in K (so d^-(v) <= 2!)
        for (int v = 0; v < h_sz; v++) {
            int q = h_sz + (rng() % k_sz);
            D.add_edge(q, v);
            if (__builtin_popcount(D.in[v]) < 2 && (rng() % 3 == 0)) {
                int q2 = h_sz + (rng() % k_sz);
                if (q2 != q) D.add_edge(q2, v);
            }
        }
        // Give each q in K 1 or 2 in-neighbors in H
        bool make_2in = (trial % 2 == 0);
        for (int q = h_sz; q < n; q++) {
            int u1 = rng() % h_sz;
            D.add_edge(u1, q);
            if (make_2in || (rng() % 2 == 0)) {
                int u2 = rng() % h_sz;
                if (u2 != u1) D.add_edge(u2, q);
                else D.add_edge((u1 + 1) % h_sz, q);
            }
        }
        // Verify source-free, Delta^- <= 2, K is kernel
        bool ok_g = D.is_indep(K) && D.n1(K) == ((1u << n) - 1);
        bool is_2in = true;
        for (int v = 0; v < n; v++) {
            int d = __builtin_popcount(D.in[v]);
            if (d < 1 || d > 2) ok_g = false;
            if (d != 2) is_2in = false;
        }
        if (!ok_g) continue;
        total++;
        if (is_2in) total_2in++;

        int res = test_mechanisms(D, K);
        if (res == 1) { c_fixed++; if (is_2in) c2_fixed++; }
        else if (res == 2) { c_bk++; if (is_2in) c2_bk++; }
        else {
            if (test_ku_move(D, K)) { c_ku++; if (is_2in) c2_ku++; }
            else {
                c_fail++; if (is_2in) c2_fail++;
                bool sp = (n <= 14) ? has_any_strong_p(D) : true;
                if (!sp) c_sp_fail++;
                if (c_fail <= 3) {
                    cout << "fixedK/BK/ku-move FAILED at n=" << n << " r=" << r << " k_sz=" << k_sz << " 2in=" << is_2in << " has_SP=" << sp << "\n";
                }
            }
        }
    }
    cout << "Random multi-C3 kernel-admitting Delta^-<=2: total=" << total
         << " fixedK=" << c_fixed << " BK-transfer=" << c_bk << " ku-move=" << c_ku
         << " fail=" << c_fail << " SP_fail(n<=14)=" << c_sp_fail << "\n";
    cout << "  2-in-regular subset: total=" << total_2in
         << " fixedK=" << c2_fixed << " BK-transfer=" << c2_bk << " ku-move=" << c2_ku << " fail=" << c2_fail << "\n";
    return 0;
}
// Check if D has ANY Strong-P pair (exact backtracking for n <= 16)
bool has_any_strong_p(const Digraph& D) {
    int n = D.n;
    Mask all = (1u << n) - 1;
    // Enumerate all QKs? For n <= 14, fast enough; or find QKs with kernel in complement first!
    // Actually let's test: (a) swap 1 vertex per blocked odd cycle (k_u -> Q1), (b) drop 1 vertex of K per cycle
    // First try: for every v in V(H), Q0 = (K \ N(v)) U {v} or Q0 = K \ {k(u)}!
    // Even simpler: for n <= 14, enumerate all QKs via independent set backtracking
    vector<Mask> qks;
    function<void(int, Mask, Mask)> enum_qk = [&](int v, Mask cur, Mask forb) {
        if (qks.size() > 50000) return;
        if (v == n) {
            if (cur && D.n2(cur) == all) qks.push_back(cur);
            return;
        }
        // Skip v
        enum_qk(v + 1, cur, forb);
        // Include v if not forbidden
        if (!(forb & (1u << v))) {
            enum_qk(v + 1, cur | (1u << v), forb | D.out[v] | D.in[v]);
        }
    };
    enum_qk(0, 0, 0);
    for (size_t i = 0; i < qks.size(); i++) {
        Mask c1 = D.n1(qks[i]);
        for (size_t j = i + 1; j < qks.size(); j++) {
            if ((qks[i] & qks[j]) == 0 && ((c1 | D.n1(qks[j])) == all)) return true;
        }
    }
    return false;
}

// Also test k_u-move: for each odd cycle C_i, either leave u_i uncovered OR move k(u_i) from K to Q1!
bool test_ku_move(const Digraph& D, Mask K) {
    auto ocs = get_odd_cycles(D, K);
    int r = ocs.size();
    int n = D.n;
    Mask all = (1u << n) - 1;
    bool ok = false;
    function<void(int, Mask, Mask)> dfs = [&](int idx, Mask U, Mask moveK) {
        if (ok) return;
        if (idx == r) {
            Mask Q1 = build_almost_kernel(D, K, U);
            // Any q in K with N^-(q) <= U \ N^+(moveK) also needs to be moved (or check)
            Mask covered_by_move = D.n1(moveK);
            Mask U_rem = U & ~covered_by_move;
            Mask BK = 0;
            for (int q = 0; q < n; q++) {
                if ((K & (1u << q)) && !(moveK & (1u << q)) && ((D.in[q] & ~U_rem) == 0)) BK |= (1u << q);
            }
            Mask M_all = moveK | BK;
            Mask Q0p = K ^ M_all;
            Mask Q1p = Q1 | M_all;
            if (D.is_qk(Q0p) && D.is_qk(Q1p) && ((D.n1(Q0p) | D.n1(Q1p)) == all)) {
                ok = true;
            }
            return;
        }
        for (int u : ocs[idx]) {
            // Option A: leave u uncovered
            dfs(idx + 1, U | (1u << u), moveK);
            if (ok) return;
            // Option B: move u's unique K-in-neighbor k(u) into Q1!
            Mask inK = D.in[u] & K;
            if (inK) {
                int ku = __builtin_ctz(inK);
                dfs(idx + 1, U | (1u << u), moveK | (1u << ku));
                if (ok) return;
            }
        }
    };
    dfs(0, 0, 0);
    return ok;
}
