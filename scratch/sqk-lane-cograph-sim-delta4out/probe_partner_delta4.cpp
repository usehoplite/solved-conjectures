#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    int max_out() const {
        int m = 0;
        for (int i = 0; i < n; i++) m = max(m, __builtin_popcountll(out[i]));
        return m;
    }
    int max_in() const {
        int m = 0;
        for (int i = 0; i < n; i++) m = max(m, __builtin_popcountll(in[i]));
        return m;
    }
    bool is_sf_sinkfree(bool ori) const {
        for (int i = 0; i < n; i++) {
            if (in[i] == 0 || out[i] == 0) return false;
            if (ori && (out[i] & in[i])) return false;
        }
        return true;
    }
};

tuple<int,int,int> eval_all(const Digraph& D) {
    int n = D.n;
    int best_t1 = -1e9, best_t2_is = -1e9, best_t2_arc = -1e9;
    for (int v = 0; v < n; v++) {
        uint64_t np = (1ULL << v) | D.out[v];
        uint64_t S = 0;
        for (int u = 0; u < n; u++)
            if (!((np >> u) & 1ULL) && (D.in[u] & ~np) == 0) S |= (1ULL << u);
        uint64_t nps = 0, tmp = S;
        while (tmp) { int s = __builtin_ctzll(tmp); tmp &= tmp - 1; nps |= D.out[s]; }
        uint64_t U = np | S | nps;
        int a = ((nps >> v) & 1ULL) ? 0 : 1;
        best_t1 = max(best_t1, __builtin_popcountll(U) - 2 * (__builtin_popcountll(S) + a));
    }
    for (int u = 0; u < n; u++) {
        for (int v = u + 1; v < n; v++) {
            bool uv = (D.out[u] >> v) & 1ULL;
            bool vu = (D.out[v] >> u) & 1ULL;
            uint64_t np = (1ULL << u) | (1ULL << v) | D.out[u] | D.out[v];
            uint64_t S = 0;
            for (int w = 0; w < n; w++)
                if (!((np >> w) & 1ULL) && (D.in[w] & ~np) == 0) S |= (1ULL << w);
            uint64_t nps = 0, tmp = S;
            while (tmp) { int s = __builtin_ctzll(tmp); tmp &= tmp - 1; nps |= D.out[s]; }
            uint64_t U = np | S | nps;
            int sc = __builtin_popcountll(S), uc = __builtin_popcountll(U);
            if (!uv && !vu) {
                int a = (((nps >> u) & 1ULL) ? 0 : 1) + (((nps >> v) & 1ULL) ? 0 : 1);
                best_t2_is = max(best_t2_is, uc - 2 * (sc + a));
            } else {
                int a = (((nps >> u) & 1ULL) && ((nps >> v) & 1ULL)) ? 0 : 1;
                best_t2_arc = max(best_t2_arc, uc - 2 * (sc + a));
            }
        }
    }
    return {best_t1, best_t2_is, best_t2_arc};
}

int main() {
    // Test C_k[I_r] + m partner leaves (leaf of (i, a) points to (i, (a+1)%r) or ALL other in part i)
    for (int k : {3, 4, 5}) {
        for (int r : {2, 3}) {
            for (int m : {1, 2, 3}) {
                int n = k * r * (1 + m);
                if (n > 60) continue;
                // Mode A: leaf of (i,a) points to (i, (a+1)%r)
                // Mode B: leaf of (i,a) points to (i, (a+1)%r) AND (i+1, a)
                // Mode C: leaf of (i,a) points to ALL (i, b) for b != a
                for (int mode = 0; mode < 3; mode++) {
                    Digraph D(n);
                    auto core = [&](int i, int a) { return i * r + a; };
                    auto leaf = [&](int i, int a, int l) { return k * r + (i * r + a) * m + l; };
                    for (int i = 0; i < k; i++) {
                        int ni = (i + 1) % k;
                        for (int a = 0; a < r; a++) {
                            for (int b = 0; b < r; b++) D.add_arc(core(i, a), core(ni, b));
                            for (int l = 0; l < m; l++) {
                                D.add_arc(core(i, a), leaf(i, a, l));
                                if (mode == 0) D.add_arc(leaf(i, a, l), core(i, (a + 1) % r));
                                else if (mode == 1) {
                                    D.add_arc(leaf(i, a, l), core(i, (a + 1) % r));
                                    D.add_arc(leaf(i, a, l), core(ni, a));
                                } else {
                                    for (int b = 0; b < r; b++) if (b != a) D.add_arc(leaf(i, a, l), core(i, b));
                                }
                            }
                        }
                    }
                    if (!D.is_sf_sinkfree(true)) continue;
                    int dmax_out = D.max_out(), dmax_in = D.max_in();
                    if (dmax_out <= 4) {
                        auto [t1, t2i, t2a] = eval_all(D);
                        cout << "C_" << k << "[I_" << r << "]+" << m << "partner mode=" << mode
                             << " n=" << n << " D+=" << dmax_out << " D-=" << dmax_in
                             << " -> t1=" << t1 << " t2_is=" << t2i << " t2_arc=" << t2a << "\n";
                    }
                }
            }
        }
    }

    // Also test: C_k[I_2] with digon or smaller n! What about C_2[I_2] (K_{2,2} digons) + 2 partner leaves (n=12)?
    // Or T_3 (3-cycle) + leaves? Wait: C_3[I_1] is C_3.
    // Test C_2[I_2] (digons) + 2 partner leaves:
    for (int r : {2, 3}) {
        for (int m : {1, 2}) {
            int k = 2;
            int n = k * r * (1 + m);
            if (r + m > 4) continue;
            Digraph D(n);
            auto core = [&](int i, int a) { return i * r + a; };
            auto leaf = [&](int i, int a, int l) { return k * r + (i * r + a) * m + l; };
            for (int i = 0; i < k; i++) {
                int ni = 1 - i;
                for (int a = 0; a < r; a++) {
                    for (int b = 0; b < r; b++) D.add_arc(core(i, a), core(ni, b));
                    for (int l = 0; l < m; l++) {
                        D.add_arc(core(i, a), leaf(i, a, l));
                        D.add_arc(leaf(i, a, l), core(i, (a + 1) % r));
                    }
                }
            }
            auto [t1, t2i, t2a] = eval_all(D);
            cout << "DIGON C_2[I_" << r << "]+" << m << "partner n=" << n
                 << " D+=" << D.max_out() << " D-=" << D.max_in()
                 << " -> t1=" << t1 << " t2_is=" << t2i << " t2_arc=" << t2a << "\n";
        }
    }

    // Also test: Can we break t1 with SMALLER n (oriented or digons) using 2-leaf attachments on K_3^{<->}, C_3, T_4, etc.?
    // Wait: what if core is K_2^{<->} (n=2) with 3 leaves each? d+ = 1 + 3 = 4!
    // Leaf of 0 points to 1 (or 0?)! Wait: leaf of 0 points to 0 (digon) or 1!
    for (int c = 2; c <= 5; c++) {
        // K_c^{<->} + m leaves per vertex, leaf of i points to (i+1)%c or i
        int m = 4 - (c - 1);
        if (m < 1) continue;
        int n = c * (1 + m);
        for (int shift : {0, 1}) {
            Digraph D(n);
            for (int i = 0; i < c; i++) {
                for (int j = 0; j < c; j++) if (i != j) D.add_arc(i, j);
                for (int l = 0; l < m; l++) {
                    int lf = c + i * m + l;
                    D.add_arc(i, lf);
                    D.add_arc(lf, (i + shift) % c);
                }
            }
            auto [t1, t2i, t2a] = eval_all(D);
            cout << "DIGON K_" << c << "<->+" << m << "lf sh=" << shift << " n=" << n
                 << " D+=" << D.max_out() << " D-=" << D.max_in()
                 << " -> t1=" << t1 << " t2_is=" << t2i << " t2_arc=" << t2a << "\n";
        }
    }

    // What about C_3 + 3 leaves per vertex (d+=4, n=12, oriented)? Leaf of i points to i+2 (or i+1)?
    for (int k : {3, 4, 5}) {
        int m = 3; // d+ = 1 + 3 = 4
        int n = k * (1 + m);
        for (int sh = 1; sh < k; sh++) {
            Digraph D(n);
            for (int i = 0; i < k; i++) {
                D.add_arc(i, (i + 1) % k);
                for (int l = 0; l < m; l++) {
                    int lf = k + i * m + l;
                    D.add_arc(i, lf);
                    D.add_arc(lf, (i + sh) % k);
                }
            }
            auto [t1, t2i, t2a] = eval_all(D);
            if (t1 <= 0) {
                cout << "C_" << k << "+3lf sh=" << sh << " n=" << n
                     << " D+=" << D.max_out() << " D-=" << D.max_in()
                     << " -> t1=" << t1 << " t2_is=" << t2i << " t2_arc=" << t2a << "\n";
            }
        }
    }
    return 0;
}
