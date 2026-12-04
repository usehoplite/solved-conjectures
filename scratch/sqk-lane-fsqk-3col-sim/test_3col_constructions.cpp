#include <bits/stdc++.h>
using namespace std;
using u32 = uint32_t;

struct Digraph {
    int n;
    u32 out[32], in[32];
    int col[32];
    u32 cmask[3], all_mask;
    void init(int n_, const vector<int>& c) {
        n = n_;
        all_mask = (n == 32) ? ~0u : ((1u << n) - 1u);
        for (int i = 0; i < n; ++i) { out[i] = in[i] = 0; col[i] = c[i]; }
        cmask[0] = cmask[1] = cmask[2] = 0;
        for (int i = 0; i < n; ++i) cmask[col[i]] |= (1u << i);
    }
    void add_arc(int u, int v) {
        if (u == v || col[u] == col[v]) return;
        out[u] |= (1u << v); in[v] |= (1u << u);
    }
    void toggle_arc(int u, int v) {
        if (u == v || col[u] == col[v]) return;
        out[u] ^= (1u << v); in[v] ^= (1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    u32 Nplus(u32 S) const {
        u32 res = 0;
        for (u32 m = S; m; m &= m - 1) res |= out[__builtin_ctz(m)];
        return res;
    }
    u32 Nplus_closed(u32 S) const { return S | Nplus(S); }
    bool is_indep(u32 S) const { return (Nplus(S) & S) == 0; }
    bool is_qk(u32 S) const {
        if (!is_indep(S)) return false;
        u32 d1 = Nplus_closed(S);
        return (d1 | Nplus(d1)) == all_mask;
    }
    u32 bip_kernel_max(u32 X, u32 Y) const {
        u32 A = X, B = 0;
        while (true) {
            u32 newB = Y & ~Nplus(A);
            u32 newA = A & ~Nplus(newB);
            if (newA == A && newB == B) break;
            A = newA; B = newB;
        }
        return A | B;
    }
};

// Test Construction C: for each ordered (i, j) with k = 3-i-j:
//   Q1 = bip_kernel_max(C_i, C_j)  (which is a QK of D)
//   B = (D - Q1) - N^+[C_k]  (bipartite on R_i u R_j)
//   Try K = bip_kernel_max(B cap C_i, B cap C_j) and bip_kernel_max(B cap C_j, B cap C_i)
//   Q2 = K | (C_k \ N^+(K))
//   Check if Q2 is a QK of D! (Automatically disjoint from Q1!)
int test_construction_C(const Digraph& D) {
    int good = 0;
    for (int i = 0; i < 3; ++i) {
        for (int j = 0; j < 3; ++j) {
            if (i == j) continue;
            int k = 3 - i - j;
            u32 Q1 = D.bip_kernel_max(D.cmask[i], D.cmask[j]);
            u32 B = (D.all_mask & ~Q1) & ~D.Nplus_closed(D.cmask[k]);
            u32 Bi = B & D.cmask[i], Bj = B & D.cmask[j];
            for (int sw = 0; sw < 2; ++sw) {
                u32 K = sw ? D.bip_kernel_max(Bj, Bi) : D.bip_kernel_max(Bi, Bj);
                u32 Q2 = K | (D.cmask[k] & ~D.Nplus(K));
                assert((Q1 & Q2) == 0);
                if (D.is_qk(Q2)) good++;
            }
        }
    }
    return good;
}

// Also test Construction C2: instead of starting with C_k, what if we take
// Q1 = bip_kernel_max(C_i, C_j), and then in D - Q1 we apply Chvatal-Lovasz / kernel to
// C_k FIRST, or what if we take ANY Q2 from D - Q1?
Digraph random_3col_sf(int n, double p, bool oriented, mt19937& rng) {
    vector<int> c(n);
    for (int i = 0; i < n; ++i) c[i] = i % 3;
    Digraph D;
    D.init(n, c);
    uniform_real_distribution<double> U(0.0, 1.0);
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j) {
            if (c[i] == c[j]) continue;
            if (oriented) {
                if (U(rng) < p) { if (U(rng) < 0.5) D.add_arc(i, j); else D.add_arc(j, i); }
            } else {
                if (U(rng) < p) D.add_arc(i, j);
                if (U(rng) < p) D.add_arc(j, i);
            }
        }
    for (int v = 0; v < n; ++v) if (D.in[v] == 0) {
        vector<int> cands;
        for (int u = 0; u < n; ++u) if (c[u] != c[v] && (!oriented || !D.has_arc(v, u))) cands.push_back(u);
        if (cands.empty()) {
            for (int u = 0; u < n; ++u) if (c[u] != c[v]) cands.push_back(u);
            int u = cands[rng() % cands.size()];
            if (oriented && D.has_arc(v, u)) D.toggle_arc(v, u);
            D.add_arc(u, v);
        } else D.add_arc(cands[rng() % cands.size()], v);
    }
    return D;
}

int main() {
    mt19937 rng(777);
    for (int n : {9, 12, 15, 18}) {
        for (bool ori : {true, false}) {
            int fails = 0;
            int restarts = 50, steps = 3000;
            Digraph sample;
            bool has_sample = false;
            for (int r = 0; r < restarts; ++r) {
                Digraph D = random_3col_sf(n, 0.35 + 0.1 * (r % 5), ori, rng);
                int cur = test_construction_C(D);
                for (int s = 0; s < steps && cur > 0; ++s) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v || D.col[u] == D.col[v]) continue;
                    bool rev_was = false;
                    if (ori) {
                        if (D.has_arc(u, v)) {
                            D.toggle_arc(u, v);
                            if (!D.is_source_free()) { D.toggle_arc(u, v); continue; }
                        } else if (D.has_arc(v, u)) {
                            D.toggle_arc(v, u); D.add_arc(u, v); rev_was = true;
                            if (!D.is_source_free()) { D.toggle_arc(u, v); D.add_arc(v, u); continue; }
                        } else D.add_arc(u, v);
                    } else {
                        D.toggle_arc(u, v);
                        if (!D.is_source_free()) { D.toggle_arc(u, v); continue; }
                    }
                    int nxt = test_construction_C(D);
                    double temp = 1.0 * (1.0 - (double)s / steps) + 0.05;
                    uniform_real_distribution<double> U(0.0, 1.0);
                    if (nxt <= cur || U(rng) < exp((cur - nxt) / temp)) {
                        cur = nxt;
                    } else {
                        if (ori) {
                            if (rev_was) { D.toggle_arc(u, v); D.add_arc(v, u); }
                            else D.toggle_arc(u, v);
                        } else D.toggle_arc(u, v);
                    }
                }
                if (cur == 0) { fails++; if (!has_sample) { sample = D; has_sample = true; } }
            }
            cout << "[Construction C n=" << n << " ori=" << ori << "] fails=" << fails << "/" << restarts << "\n";
        }
    }
    return 0;
}
