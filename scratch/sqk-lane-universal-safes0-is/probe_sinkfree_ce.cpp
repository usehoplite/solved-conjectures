#include <bits/stdc++.h>
using namespace std;

using Mask = uint64_t;

struct Digraph {
    int n;
    vector<Mask> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    bool source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    bool sink_free() const {
        for (int i = 0; i < n; i++) if (out[i] == 0) return false;
        return true;
    }
    bool is_oriented() const {
        for (int i = 0; i < n; i++) if (out[i] & in[i]) return false;
        return true;
    }
};

int eval_delta(const Digraph& D, Mask I) {
    int n = D.n;
    Mask all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    Mask Np = 0;
    for (Mask m = I; m; m &= m - 1) Np |= D.out[__builtin_ctzll(m)];
    Mask R = all & ~(I | Np);
    Mask S = 0;
    for (Mask m = R; m; m &= m - 1) {
        int v = __builtin_ctzll(m);
        if ((D.in[v] & R) == 0) S |= (1ULL << v);
    }
    Mask S0 = 0, Sp = 0, T = 0;
    for (Mask m = S; m; m &= m - 1) {
        int s = __builtin_ctzll(m);
        Mask outR = D.out[s] & R;
        if (outR == 0) S0 |= (1ULL << s);
        else { Sp |= (1ULL << s); T |= outR; }
    }
    Mask Yp = R & ~(S | T);
    Mask fixed_ev = Sp | Yp;
    Mask A = S0;
    while (true) {
        Mask S0rem = S0 & ~A;
        Mask ev = fixed_ev | S0rem;
        Mask Np_Isafe = 0;
        for (Mask m = I; m; m &= m - 1) {
            int x = __builtin_ctzll(m);
            if ((D.in[x] & ev) == 0) Np_Isafe |= D.out[x];
        }
        Mask newA = 0;
        for (Mask m = A; m; m &= m - 1) {
            int s = __builtin_ctzll(m);
            if (D.in[s] & Np_Isafe) newA |= (1ULL << s);
        }
        if (newA == A) break;
        A = newA;
    }
    Mask S0rem = S0 & ~A;
    Mask gQ = Sp | S0rem;
    int szIev = 0;
    for (Mask m = I; m; m &= m - 1) {
        int x = __builtin_ctzll(m);
        if (D.in[x] & gQ) szIev++;
    }
    return __builtin_popcountll(I) - 2 * szIev - __builtin_popcountll(Np)
         + __builtin_popcountll(Sp) + __builtin_popcountll(S0rem)
         - __builtin_popcountll(A) - __builtin_popcountll(T);
}

pair<int, Mask> exact_best(const Digraph& D, int max_k) {
    int n = D.n;
    vector<Mask> adj(n, 0);
    for (int i = 0; i < n; i++) adj[i] = D.out[i] | D.in[i] | (1ULL << i);
    int best_d = 1000000;
    Mask best_I = 0;
    function<void(int, int, Mask, Mask)> dfs = [&](int start, int depth, Mask I, Mask avail) {
        if (I) {
            int d = eval_delta(D, I);
            if (d < best_d) { best_d = d; best_I = I; }
        }
        if (max_k > 0 && depth == max_k) return;
        Mask m = avail;
        while (m) {
            int v = __builtin_ctzll(m);
            m &= m - 1;
            if (v < start) continue;
            dfs(v + 1, depth + 1, I | (1ULL << v), avail & ~adj[v]);
        }
    };
    Mask all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    dfs(0, 0, 0, all);
    return {best_d, best_I};
}

// C_3[K_2<->] + sinks with given counts
Digraph make_C3_K2_sinks(vector<int> cnt) {
    int n = 6;
    for (int c : cnt) n += c;
    Digraph D(n);
    for (int b = 0; b < 3; b++) {
        int u = 2 * b, v = 2 * b + 1;
        D.add_arc(u, v); D.add_arc(v, u);
        int nb = (b + 1) % 3;
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < 2; j++)
                D.add_arc(2 * b + i, 2 * nb + j);
    }
    int cur = 6;
    for (int i = 0; i < 6; i++)
        for (int j = 0; j < cnt[i]; j++) D.add_arc(i, cur++);
    return D;
}

// Paley p + m leaves per hub, leaf of i -> (i + shift) % p
Digraph make_Paley_leaves(int p, int m, int shift) {
    int n = p * (m + 1);
    Digraph D(n);
    set<int> qr;
    for (int x = 1; x < p; x++) qr.insert((x * x) % p);
    for (int i = 0; i < p; i++) {
        for (int d : qr) D.add_arc(i, (i + d) % p);
        for (int j = 0; j < m; j++) {
            int v = p + i * m + j;
            D.add_arc(i, v);
            D.add_arc(v, (i + shift) % p);
        }
    }
    return D;
}

// What if we take P_7 + m leaves/v, where leaf of i -> (i + 3) % 7?
// Wait: in P_7, N^-(0) = {3,5,6}. Earlier at m=5 we got d1=+4, d2=-4.
// What about P_11 + m leaves/v (n = 11*(m+1))?
// Also check: what if a leaf of i points to TWO hubs? Or 1 hub?
// Also check: in P_11 + m leaves/v, what does I = {11 leaves, one per hub} give?
// Let's evaluate it explicitly!

// WAIT: What about C_3[K_2<->] + m leaves/v (sink-free, digons)?
// In C_3[K_2<->], N^-(a_0) \ N^+(a_0) = {c_0, c_1} (size 2). Deleting 1 leaves 1 vertex (source!).
// What about C_3[K_3<->] (order 9, digons) + m leaves/v?!
// In C_3[K_3<->], N^-(a_0) \ N^+(a_0) = {c_0, c_1, c_2} = K_3<->! Deleting 1 leaves K_2<-> (SOURCE-FREE!!)!
// Let's test C_3[K_3<->] + m leaves/v (n = 9*(m+1))!
Digraph make_C3_K3_leaves(int m, int shift) {
    int H = 9;
    int n = H * (m + 1);
    Digraph D(n);
    for (int b = 0; b < 3; b++) {
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++) {
                if (i != j) D.add_arc(3 * b + i, 3 * b + j);
                D.add_arc(3 * b + i, 3 * ((b + 1) % 3) + j);
            }
    }
    for (int i = 0; i < H; i++) {
        int tgt = (i + shift) % H;
        // make sure tgt != i and not already out-neighbor of i? Wait: leaf->tgt is always ok!
        for (int j = 0; j < m; j++) {
            int v = H + i * m + j;
            D.add_arc(i, v);
            D.add_arc(v, tgt);
        }
    }
    return D;
}

int main() {
    cout << "=== 1. SMALLER DIGON SINK-BEARING ALL-IS CE ===\n";
    {
        auto D17 = make_C3_K2_sinks({2,2,2,2,2,1});
        auto [bd, bI] = exact_best(D17, 0);
        cout << "C3[K2<->] + (2,2,2,2,2,1) sinks: n=" << D17.n << " thr=0 best_ALL_IS=" << bd
             << " (|I|=" << __builtin_popcountll(bI) << ")" << (bd > 0 ? " *** REFUTED ALL IS!! ***" : "") << "\n";
    }

    cout << "\n=== 2. SINK-FREE ORIENTED P_11 + m LEAVES/V ===\n";
    for (int m : {2, 3, 4}) {
        auto D = make_Paley_leaves(11, m, 2); // 2 is non-QR mod 11 (QR={1,3,4,5,9}), so i->v->i+2 is oriented!
        int thr = (D.n % 2 == 0) ? 1 : 0;
        auto [d1, I1] = exact_best(D, 1);
        auto [d2, I2] = exact_best(D, 2);
        auto [d3, I3] = (D.n <= 44) ? exact_best(D, 3) : make_pair(999, (Mask)0);
        // Also check the 11-leaf cycle IS!
        Mask I11 = 0;
        for (int i = 0; i < 11; i++) I11 |= (1ULL << (11 + i * m));
        int d11 = eval_delta(D, I11);
        cout << "P11 + " << m << " leaves (shift=2) n=" << D.n << " thr=" << thr
             << " ori=" << D.is_oriented() << " skf=" << D.sink_free()
             << " | d1=" << d1 << " d2=" << d2 << " d3=" << d3 << " d(11-leaves)=" << d11
             << (d2 > thr ? "  *** |I|<=2 REFUTED!! ***" : "")
             << (d3 > thr ? "  *** |I|<=3 REFUTED!! ***" : "") << "\n";
    }

    cout << "\n=== 3. SINK-FREE DIGON C_3[K_3<->] + m LEAVES/V ===\n";
    for (int m : {2, 3, 4}) {
        auto D = make_C3_K3_leaves(m, 6); // block b -> block (b+2)%3 (in-neighbor block)
        // Wait: shift=6 gives 3-cycles (0->6->3->0)! Use shift=7 (9-cycle: gcd(7,9)=1)!
        auto D9 = make_C3_K3_leaves(m, 7);
        int thr = (D9.n % 2 == 0) ? 1 : 0;
        auto [d1, I1] = exact_best(D9, 1);
        auto [d2, I2] = exact_best(D9, 2);
        auto [d3, I3] = (D9.n <= 45) ? exact_best(D9, 3) : make_pair(999, (Mask)0);
        Mask I9 = 0;
        for (int i = 0; i < 9; i++) I9 |= (1ULL << (9 + i * m));
        int d9 = eval_delta(D9, I9);
        cout << "C3[K3<->] + " << m << " leaves (shift=7) n=" << D9.n << " thr=" << thr
             << " ori=" << D9.is_oriented() << " skf=" << D9.sink_free()
             << " | d1=" << d1 << " d2=" << d2 << " d3=" << d3 << " d(9-leaves)=" << d9
             << (d2 > thr ? "  *** |I|<=2 REFUTED!! ***" : "")
             << (d3 > thr ? "  *** |I|<=3 REFUTED!! ***" : "") << "\n";
    }
    return 0;
}
