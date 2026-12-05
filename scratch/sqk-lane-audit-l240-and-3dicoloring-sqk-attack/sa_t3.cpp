#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void rem(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool has(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_sf() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
};

uint32_t dag_out_kernel(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask, K = 0;
    while (rem) {
        uint32_t srcs = 0, m = rem;
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            if ((D.in[v] & rem) == 0) srcs |= (1u << v);
        }
        if (srcs == 0) return 0;
        K |= srcs;
        uint32_t dom = srcs; m = srcs;
        while (m) { int v = __builtin_ctz(m); m &= m - 1; dom |= (D.out[v] & rem); }
        rem &= ~dom;
    }
    return K;
}

void enum_qks(const Digraph& D, vector<uint32_t>& qks) {
    qks.clear();
    int n = D.n;
    uint32_t all_mask = (1u << n) - 1;
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forb) {
        if (idx == n) {
            uint32_t d1 = cur, m = cur;
            while (m) { int v = __builtin_ctz(m); m &= m - 1; d1 |= D.out[v]; }
            uint32_t d2 = d1; m = d1;
            while (m) { int v = __builtin_ctz(m); m &= m - 1; d2 |= D.out[v]; }
            if (d2 == all_mask) qks.push_back(cur);
            return;
        }
        dfs(idx + 1, cur, forb);
        if (!(forb & (1u << idx))) {
            dfs(idx + 1, cur | (1u << idx), forb | (1u << idx) | D.out[idx] | D.in[idx]);
        }
    };
    dfs(0, 0, 0);
}

int count_disjoint_qk_pairs(const Digraph& D) {
    vector<uint32_t> qks;
    enum_qks(D, qks);
    int m = qks.size(), cnt = 0;
    for (int i = 0; i < m; i++)
        for (int j = i + 1; j < m; j++)
            if ((qks[i] & qks[j]) == 0) cnt++;
    return cnt;
}

bool has_kernel(const Digraph& D, uint32_t mask) {
    vector<int> verts;
    for (int i = 0; i < D.n; i++) if (mask & (1u << i)) verts.push_back(i);
    int k = verts.size();
    bool found = false;
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t forb, uint32_t cov) {
        if (found) return;
        if (cov == mask) { found = true; return; }
        if (idx == k) return;
        int v = verts[idx];
        if (!(forb & (1u << v))) {
            dfs(idx + 1, forb | (1u << v) | D.out[v] | D.in[v], cov | (1u << v) | (D.out[v] & mask));
        }
        dfs(idx + 1, forb, cov);
    };
    dfs(0, 0, 0);
    return found;
}

struct T3AResult { uint32_t Kk, W; int steps; bool ok; };

T3AResult run_thm3A(const Digraph& D, vector<uint32_t> V) {
    int k = V.size(), n = D.n;
    bool changed = true;
    while (changed) {
        changed = false;
        for (int i = 0; i < k - 1; i++) {
            uint32_t m = V[i];
            while (m) {
                int v = __builtin_ctz(m); m &= m - 1;
                if ((D.in[v] & V[k - 1]) == 0) {
                    V[i] &= ~(1u << v); V[k - 1] |= (1u << v); changed = true;
                }
            }
        }
    }
    int steps = 0;
    while (true) {
        uint32_t U = 0;
        for (int i = 0; i < k - 1; i++) U |= V[i];
        uint32_t Kk = dag_out_kernel(D, V[k - 1]);
        uint32_t U_out = U, m = U;
        while (m) { int v = __builtin_ctz(m); m &= m - 1; U_out |= D.out[v]; }
        uint32_t X = V[k - 1] & ~U_out;
        uint32_t srcX = 0; m = X;
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            if ((D.in[v] & X) == 0) srcX |= (1u << v);
        }
        uint32_t P = Kk & srcX;
        if (P == 0) return {Kk, U | (X & ~Kk), steps, true};
        uint32_t cum = V[k - 1];
        vector<uint32_t> S(k - 1, 0);
        for (int i = 0; i < k - 1; i++) {
            uint32_t mi = V[i];
            while (mi) {
                int v = __builtin_ctz(mi); mi &= mi - 1;
                if (((D.in[v] & cum) & ~P) == 0) S[i] |= (1u << v);
            }
            cum |= S[i];
        }
        uint32_t allS = 0;
        for (int i = 0; i < k - 1; i++) { V[i] &= ~S[i]; allS |= S[i]; }
        V[0] |= P;
        V[k - 1] = (V[k - 1] & ~P) | allS;
        steps++;
        if (steps > n + 2) return {0, 0, steps, false};
    }
}

// Helper: print digraph
void print_digraph(const Digraph& D, const vector<int>& col) {
    for (int i = 0; i < D.n; i++) {
        cout << "  " << i << " (c=" << col[i] << ") ->";
        for (int j = 0; j < D.n; j++) if (D.has(i, j)) cout << " " << j;
        cout << "\n";
    }
}

int main() {
    mt19937 rng(12345);

    // === TEST 1: SA for Conjecture 3.1 (D2 fail in 3-dicolorable SF, n=7..12) ===
    cout << "=== SA Test 1: Conjecture 3.1 (D2 for 3-dicolorable SF) ===\n";
    int best_d2 = 1e9;
    int evals_d2 = 0;
    for (int n : {7, 8, 9, 10, 11}) {
        for (int restart = 0; restart < 40; restart++) {
            Digraph D(n);
            vector<int> col(n);
            for (int i = 0; i < n; i++) col[i] = i % 3;
            // Random initial valid 3-dicolorable SF
            for (int i = 0; i < n; i++)
                for (int j = 0; j < n; j++)
                    if (i != j) {
                        if (col[i] == col[j]) { if (i < j && (rng() % 3 == 0)) D.add(i, j); }
                        else if (rng() % 4 == 0) D.add(i, j);
                    }
            for (int v = 0; v < n; v++) if (D.in[v] == 0) D.add((v + 1) % n, v);
            int cur = count_disjoint_qk_pairs(D);
            evals_d2++;
            if (cur < best_d2) best_d2 = cur;
            if (cur == 0) {
                cout << "FOUND D2 COUNTEREXAMPLE at n=" << n << "!\n";
                print_digraph(D, col);
                break;
            }
            for (int step = 0; step < 300; step++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if (col[u] == col[v] && u > v) continue; // keep acyclic
                bool had = D.has(u, v);
                if (had) D.rem(u, v); else D.add(u, v);
                if (!D.is_sf()) { if (had) D.add(u, v); else D.rem(u, v); continue; }
                int nxt = count_disjoint_qk_pairs(D);
                evals_d2++;
                if (nxt < best_d2) best_d2 = nxt;
                if (nxt == 0) {
                    cout << "FOUND D2 COUNTEREXAMPLE at n=" << n << "!\n";
                    print_digraph(D, col);
                    goto done_d2;
                }
                double T = 2.0 * pow(0.05, (double)step / 300.0);
                if (nxt <= cur || (double)rng() / rng.max() < exp((cur - nxt) / T)) {
                    cur = nxt;
                } else {
                    if (had) D.add(u, v); else D.rem(u, v);
                }
            }
        }
    }
done_d2:
    cout << "  D2 SA evals=" << evals_d2 << " min_disjoint_qk_pairs=" << best_d2 << "\n";

    // === TEST 2: SA for Conjecture 3.2 (All 3 rotations of Thm 3.A have |K_i|>n/2 AND D[W_i] kernel-free) ===
    cout << "=== SA Test 2: Conjecture 3.2 (3-Rotation Thm 3.A all bad) ===\n";
    bool found_rot3_bad = false;
    int evals_rot3 = 0;
    for (int n : {9, 10, 11, 12, 13, 14, 15}) {
        if (found_rot3_bad) break;
        for (int restart = 0; restart < 120; restart++) {
            if (found_rot3_bad) break;
            Digraph D(n);
            vector<int> col(n);
            vector<uint32_t> V(3, 0);
            for (int i = 0; i < n; i++) { col[i] = i % 3; V[col[i]] |= (1u << i); }
            for (int i = 0; i < n; i++)
                for (int j = 0; j < n; j++)
                    if (i != j) {
                        if (col[i] == col[j]) { if (i < j && (rng() % 4 == 0)) D.add(i, j); }
                        else if (rng() % 5 == 0) D.add(i, j);
                    }
            for (int v = 0; v < n; v++) if (D.in[v] == 0) D.add((v + 1) % n, v);

            auto score = [&](const Digraph& G) -> int {
                int sc = 0;
                int bad_cnt = 0;
                for (int rot = 0; rot < 3; rot++) {
                    auto res = run_thm3A(G, {V[(rot+1)%3], V[(rot+2)%3], V[rot]});
                    int szK = __builtin_popcount(res.Kk);
                    sc += szK * 10;
                    if (2 * szK > G.n) {
                        sc += 50;
                        if (!has_kernel(G, res.W)) {
                            sc += 200;
                            bad_cnt++;
                        }
                    }
                }
                if (bad_cnt == 3) return 100000;
                return sc;
            };

            int cur = score(D);
            evals_rot3++;
            for (int step = 0; step < 400; step++) {
                if (cur >= 100000) {
                    cout << "FOUND CONJ 3.2 COUNTEREXAMPLE at n=" << n << "!\n";
                    print_digraph(D, col);
                    for (int rot = 0; rot < 3; rot++) {
                        auto res = run_thm3A(D, {V[(rot+1)%3], V[(rot+2)%3], V[rot]});
                        cout << "  rot " << rot << ": |K|=" << __builtin_popcount(res.Kk)
                             << " |W|=" << __builtin_popcount(res.W)
                             << " has_ker(W)=" << has_kernel(D, res.W) << "\n";
                    }
                    found_rot3_bad = true;
                    break;
                }
                int u = rng() % n, v = rng() % n;
                if (u == v || (col[u] == col[v] && u > v)) continue;
                bool had = D.has(u, v);
                if (had) D.rem(u, v); else D.add(u, v);
                if (!D.is_sf()) { if (had) D.add(u, v); else D.rem(u, v); continue; }
                int nxt = score(D);
                evals_rot3++;
                double T = 30.0 * pow(0.05, (double)step / 400.0);
                if (nxt >= cur || (double)rng() / rng.max() < exp((nxt - cur) / T)) {
                    cur = nxt;
                } else {
                    if (had) D.add(u, v); else D.rem(u, v);
                }
            }
        }
    }
    cout << "  Rot3 SA evals=" << evals_rot3 << " found_all3_bad=" << found_rot3_bad << "\n";

    // === TEST 3: Check 27v 3-rotation saturation witness from Lane 240 ===
    // C3 = {0,1,2} (0->1->2->0), chains 0->3->A_s(6), 1->4->B_s(6), 2->5->C_s(6) => n=24 or 27
    {
        int s = 7; // 3 + 3 + 3*7 = 27
        int n = 6 + 3 * s;
        Digraph D(n);
        D.add(0, 1); D.add(1, 2); D.add(2, 0);
        D.add(0, 3); D.add(1, 4); D.add(2, 5);
        vector<uint32_t> V(3, 0);
        // V0 = {0, 4, C_s}, V1 = {1, 5, A_s}, V2 = {2, 3, B_s}
        V[0] |= (1u << 0) | (1u << 4);
        V[1] |= (1u << 1) | (1u << 5);
        V[2] |= (1u << 2) | (1u << 3);
        for (int i = 0; i < s; i++) {
            int a = 6 + i, b = 6 + s + i, c = 6 + 2 * s + i;
            D.add(3, a); D.add(4, b); D.add(5, c);
            V[1] |= (1u << a); V[2] |= (1u << b); V[0] |= (1u << c);
        }
        cout << "=== Test 3: 27v C3 + 2-step sink chains ===\n";
        for (int rot = 0; rot < 3; rot++) {
            auto res = run_thm3A(D, {V[(rot+1)%3], V[(rot+2)%3], V[rot]});
            cout << "  rot " << rot << ": |K|=" << __builtin_popcount(res.Kk)
                 << " |W|=" << __builtin_popcount(res.W)
                 << " has_ker(W)=" << has_kernel(D, res.W) << "\n";
        }
    }

    // === TEST 4: Check (1,2)-dicolorable D2 via SA ===
    cout << "=== SA Test 4: (1,2)-dicolorable D2 ===\n";
    int best_12_d2 = 1e9, evals_12 = 0;
    for (int n : {7, 8, 9, 10, 11}) {
        for (int restart = 0; restart < 30; restart++) {
            Digraph D(n);
            vector<int> col(n);
            for (int i = 0; i < n; i++) col[i] = i % 3;
            for (int i = 0; i < n; i++)
                for (int j = 0; j < n; j++)
                    if (i != j) {
                        if (col[i] == col[j]) { if (col[i] < 2 && i < j && (rng() % 3 == 0)) D.add(i, j); }
                        else if (rng() % 4 == 0) D.add(i, j);
                    }
            for (int v = 0; v < n; v++) if (D.in[v] == 0) D.add((v + 1) % n, v);
            int cur = count_disjoint_qk_pairs(D);
            evals_12++;
            if (cur < best_12_d2) best_12_d2 = cur;
            for (int step = 0; step < 250; step++) {
                int u = rng() % n, v = rng() % n;
                if (u == v || (col[u] == 2 && col[v] == 2) || (col[u] == col[v] && u > v)) continue;
                bool had = D.has(u, v);
                if (had) D.rem(u, v); else D.add(u, v);
                if (!D.is_sf()) { if (had) D.add(u, v); else D.rem(u, v); continue; }
                int nxt = count_disjoint_qk_pairs(D);
                evals_12++;
                if (nxt < best_12_d2) best_12_d2 = nxt;
                if (nxt == 0) {
                    cout << "FOUND (1,2)-DIC D2 COUNTEREXAMPLE at n=" << n << "!\n";
                    print_digraph(D, col);
                    goto done_12;
                }
                double T = 2.0 * pow(0.05, (double)step / 250.0);
                if (nxt <= cur || (double)rng() / rng.max() < exp((cur - nxt) / T)) cur = nxt;
                else { if (had) D.add(u, v); else D.rem(u, v); }
            }
        }
    }
done_12:
    cout << "  (1,2)-dic D2 SA evals=" << evals_12 << " min_disjoint_qk_pairs=" << best_12_d2 << "\n";
    return 0;
}
