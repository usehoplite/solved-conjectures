#include <bits/stdc++.h>
using namespace std;

struct Digraph64 {
    int n; vector<uint64_t> out, in;
    Digraph64(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1ULL << v); in[v] |= (1ULL << u); } }
    int max_out() const {
        int m = 0; for (int i = 0; i < n; i++) m = max(m, __builtin_popcountll(out[i])); return m;
    }
    bool ok(bool ori) const {
        for (int i = 0; i < n; i++) {
            if (!in[i] || !out[i] || __builtin_popcountll(out[i]) > 4) return false;
            if (ori && (out[i] & in[i])) return false;
        }
        return true;
    }
};

tuple<int,int,int> eval_t2(const Digraph64& D) {
    int n = D.n, t1 = -1e9, t2i = -1e9, t2a = -1e9;
    for (int v = 0; v < n; v++) {
        uint64_t np = (1ULL << v) | D.out[v], S = 0;
        for (int u = 0; u < n; u++) if (!((np >> u) & 1ULL) && (D.in[u] & ~np) == 0) S |= (1ULL << u);
        uint64_t nps = 0, tmp = S;
        while (tmp) { int s = __builtin_ctzll(tmp); tmp &= tmp - 1; nps |= D.out[s]; }
        int a = ((nps >> v) & 1ULL) ? 0 : 1;
        t1 = max(t1, __builtin_popcountll(np | S | nps) - 2 * (__builtin_popcountll(S) + a));
    }
    for (int u = 0; u < n; u++) for (int v = u + 1; v < n; v++) {
        bool uv = (D.out[u] >> v) & 1ULL, vu = (D.out[v] >> u) & 1ULL;
        uint64_t np = (1ULL << u) | (1ULL << v) | D.out[u] | D.out[v], S = 0;
        for (int w = 0; w < n; w++) if (!((np >> w) & 1ULL) && (D.in[w] & ~np) == 0) S |= (1ULL << w);
        uint64_t nps = 0, tmp = S;
        while (tmp) { int s = __builtin_ctzll(tmp); tmp &= tmp - 1; nps |= D.out[s]; }
        int sc = __builtin_popcountll(S), uc = __builtin_popcountll(np | S | nps);
        if (!uv && !vu) {
            int a = (((nps >> u) & 1ULL) ? 0 : 1) + (((nps >> v) & 1ULL) ? 0 : 1);
            t2i = max(t2i, uc - 2 * (sc + a));
        } else {
            int a = (((nps >> u) & 1ULL) && ((nps >> v) & 1ULL)) ? 0 : 1;
            t2a = max(t2a, uc - 2 * (sc + a));
        }
    }
    return {t1, t2i, t2a};
}

void test_delta4_exotic() {
    cout << "=== Exotic Delta^+ <= 4 Families for t<=2 ===\n";
    // 1. C_k[I_2] + 2 leaves/v where leaves of (i,a) have 2nd-level leaves? (No, leaves need out-arcs to core or partner)
    // What about C_k[I_2] + 2 partner-leaves where EACH core vertex ALSO has... already d+=4.
    // 2. Bipartite K_{2,2} chains / 4-out-regular circulants C_n(1,2,3,4), C_n(1,2,4,8), etc.
    for (int n : {9, 11, 13, 15, 17, 19, 21}) {
        vector<vector<int>> sets = {{1,2,3,4}, {1,2,4,5}, {1,3,4,5}};
        for (auto S : sets) {
            Digraph64 D(n);
            for (int i = 0; i < n; i++) for (int s : S) D.add_arc(i, (i + s) % n);
            if (!D.ok(true)) continue;
            auto [t1, t2i, t2a] = eval_t2(D);
            if (max({t1, t2i, t2a}) <= 3)
                cout << "4-reg Circ n=" << n << ": t1=" << t1 << " t2i=" << t2i << " t2a=" << t2a << "\n";
        }
    }
    // 3. Digon blowup: K_4<-> + 1 digon-leaf (n=8), C_k[I_2] with digons?
    // What about K_3<-> + 2 leaves where leaf of i points to BOTH j != i (still d+=2 for leaf, d+=4 for core)?
    for (int k : {3, 4, 5}) {
        int n = k * 3;
        Digraph64 D(n);
        for (int i = 0; i < k; i++) {
            D.add_arc(i, (i + 1) % k);
            D.add_arc(i, (i + k - 1) % k);
            for (int l = 0; l < 2; l++) {
                int lf = k + 2 * i + l;
                D.add_arc(i, lf);
                D.add_arc(lf, (i + 1) % k);
                D.add_arc(lf, (i + k - 1) % k);
            }
        }
        auto [t1, t2i, t2a] = eval_t2(D);
        cout << "C_" << k << "<->+2lf(->nbrs) n=" << n << " D+=" << D.max_out()
             << " -> t1=" << t1 << " t2i=" << t2i << " t2a=" << t2a << "\n";
    }
    // 4. Oriented: C_k[I_2] where part i has 2 vertices, and we attach 2 leaves/v, AND try ALL partner-leaf + cross-leaf patterns!
    // Also test: 2-level gadget! Core C_k[I_2] (d+=2 to next part, + 2 to level-1 leaves);
    // Wait: what if level-1 leaf of (i, a) points to partner (i, 1-a) AND to 2 level-2 leaves?
    // Check: n = 3 * 2 * (1 + 2 + 4) = 42!
    for (int k : {3, 4}) {
        int r = 2;
        // core: k*2, L1: k*2*2, L2: k*2*2*2 (too big for k=4: 56 <= 64!)
        int n = k * r * (1 + 2 + 4);
        Digraph64 D(n);
        auto core = [&](int i, int a) { return i * r + a; };
        auto l1 = [&](int i, int a, int j) { return k * r + (i * r + a) * 2 + j; };
        auto l2 = [&](int i, int a, int j, int q) { return k * r * 3 + ((i * r + a) * 2 + j) * 2 + q; };
        for (int i = 0; i < k; i++) {
            int ni = (i + 1) % k;
            for (int a = 0; a < r; a++) {
                for (int b = 0; b < r; b++) D.add_arc(core(i, a), core(ni, b));
                for (int j = 0; j < 2; j++) {
                    D.add_arc(core(i, a), l1(i, a, j));
                    D.add_arc(l1(i, a, j), core(i, 1 - a));
                    for (int q = 0; q < 2; q++) {
                        D.add_arc(l1(i, a, j), l2(i, a, j, q));
                        D.add_arc(l2(i, a, j, q), l1(i, a, 1 - j));
                    }
                }
            }
        }
        if (D.ok(true)) {
            auto [t1, t2i, t2a] = eval_t2(D);
            cout << "2-level C_" << k << "[I_2] n=" << n << " D+=" << D.max_out()
                 << " -> t1=" << t1 << " t2i=" << t2i << " t2a=" << t2a << "\n";
        }
    }
    // 5. Same 2-level gadget on K_3<-> (digons, n = 3*(1+2+4) = 21, and C_4<-> n = 28)!
    for (int k : {3, 4, 5}) {
        int n = k * (1 + 2 + 4);
        Digraph64 D(n);
        auto l1 = [&](int i, int j) { return k + i * 2 + j; };
        auto l2 = [&](int i, int j, int q) { return 3 * k + (i * 2 + j) * 2 + q; };
        for (int i = 0; i < k; i++) {
            D.add_arc(i, (i + 1) % k);
            D.add_arc(i, (i + k - 1) % k);
            for (int j = 0; j < 2; j++) {
                D.add_arc(i, l1(i, j));
                D.add_arc(l1(i, j), i);
                for (int q = 0; q < 2; q++) {
                    D.add_arc(l1(i, j), l2(i, j, q));
                    D.add_arc(l2(i, j, q), l1(i, j));
                }
            }
        }
        if (D.ok(false)) {
            auto [t1, t2i, t2a] = eval_t2(D);
            cout << "2-level C_" << k << "<-> n=" << n << " D+=" << D.max_out()
                 << " -> t1=" << t1 << " t2i=" << t2i << " t2a=" << t2a << "\n";
        }
    }
}

int main() {
    test_delta4_exotic();
    return 0;
}
