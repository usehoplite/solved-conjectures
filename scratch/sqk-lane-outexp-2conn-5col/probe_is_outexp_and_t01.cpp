#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[32], in[32];
    Digraph(int n=0) : n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_sf() const { for (int i = 0; i < n; i++) if (!in[i]) return false; return true; }
    bool is_indep(uint32_t I) const {
        uint32_t m = I;
        while (m) {
            int u = __builtin_ctz(m); m &= m - 1;
            if (out[u] & I) return false;
        }
        return true;
    }
    // Check if IS I satisfies IS-Out-Expansion condition for Integral SQK:
    // |I| + |S(I)| + floor(|Y'|/2) <= floor(n/2)
    // Equivalently: floor((n + |I| - |N^+(I)| + |S(I)| - |T(I)|)/2) <= floor(n/2)
    bool is_good_IS(uint32_t I) const {
        uint32_t all = (1u << n) - 1;
        uint32_t nplus = 0, m = I;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; nplus |= out[u]; }
        nplus &= ~I;
        uint32_t R = all & ~(I | nplus);
        uint32_t S = 0;
        m = R;
        while (m) { int s = __builtin_ctz(m); m &= m - 1; if ((in[s] & R) == 0) S |= (1u << s); }
        uint32_t T = 0;
        m = S;
        while (m) { int s = __builtin_ctz(m); m &= m - 1; T |= (out[s] & R); }
        // Also check I_cov: vertices of I 1-dominated by S (guaranteed independent of Y'!)
        // Actually even without I_cov, use the universal bound:
        int szI = __builtin_popcount(I);
        int szNp = __builtin_popcount(nplus);
        int szS = __builtin_popcount(S);
        int szT = __builtin_popcount(T);
        // Note: |I_cov| >= |{x in I : S & in[x] != 0}|!
        int icov_guaranteed = 0;
        m = I;
        while (m) { int x = __builtin_ctz(m); m &= m - 1; if (S & in[x]) icov_guaranteed++; }
        int num = n + szI - 2 * icov_guaranteed - szNp + szS - szT;
        return (num / 2) <= (n / 2); // Note: num >= 0 always since szNp + szT + szI <= n + ... wait check negative
    }
    int is_margin(uint32_t I) const {
        uint32_t all = (1u << n) - 1;
        uint32_t nplus = 0, m = I;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; nplus |= out[u]; }
        nplus &= ~I;
        uint32_t R = all & ~(I | nplus);
        uint32_t S = 0;
        m = R;
        while (m) { int s = __builtin_ctz(m); m &= m - 1; if ((in[s] & R) == 0) S |= (1u << s); }
        uint32_t T = 0;
        m = S;
        while (m) { int s = __builtin_ctz(m); m &= m - 1; T |= (out[s] & R); }
        int szI = __builtin_popcount(I);
        int szNp = __builtin_popcount(nplus);
        int szS = __builtin_popcount(S);
        int szT = __builtin_popcount(T);
        int icov_g = 0;
        m = I;
        while (m) { int x = __builtin_ctz(m); m &= m - 1; if (S & in[x]) icov_g++; }
        int szY = __builtin_popcount(R & ~(S | T));
        int qbound = (szI - icov_g) + szS + (szY / 2);
        return qbound - (n / 2); // <= 0 means CLOSED!
    }
};

int main() {
    mt19937_64 rng(2026);

    // Test 1: Random 4-colorable + 1 vertex (n=15 and n=16, sparse p=0.1..0.5)
    cout << "=== Test 1: 4-col+1v (2-KP+1v) IS-Out-Expansion Benchmark ===\n";
    for (int n : {15, 16}) {
        int total = 10000;
        int pass_r_old = 0;    // Lane 87: |S(r)| <= d^+(r)
        int pass_r_sharp = 0;  // Sharp I={r}: is_margin({r}) <= 0
        int pass_2is = 0;      // Any 1- or 2-vertex IS containing r
        int pass_any_r_IS = 0; // Also try I = {r} U (S(r) \ N^-(r))
        for (int t = 0; t < total; t++) {
            Digraph D(n);
            double p = 0.08 + 0.42 * ((t % 6) / 5.0);
            int col[32];
            col[0] = 4; // r = 0
            for (int i = 1; i < n; i++) col[i] = (i - 1) % 4;
            bool ori = (t % 2 == 0);
            for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
                if (col[i] == col[j]) continue;
                if (ori) {
                    double r = uniform_real_distribution<double>(0,1)(rng);
                    if (r < p/2) D.add_arc(i, j); else if (r < p) D.add_arc(j, i);
                } else {
                    if (uniform_real_distribution<double>(0,1)(rng) < p) D.add_arc(i, j);
                    if (uniform_real_distribution<double>(0,1)(rng) < p) D.add_arc(j, i);
                }
            }
            while (!D.is_sf()) {
                for (int i = 0; i < n; i++) if (!D.in[i]) {
                    int u = rng() % n;
                    while (u == i || col[u] == col[i]) u = rng() % n;
                    if (ori && D.has_arc(i, u)) D.del_arc(i, u);
                    D.add_arc(u, i);
                }
            }
            // Old Lane 87: |S(r)| <= d^+(r)
            uint32_t R0 = ((1u << n) - 1) & ~((1u << 0) | D.out[0]);
            uint32_t S0 = 0, m = R0;
            while (m) { int s = __builtin_ctz(m); m &= m - 1; if ((D.in[s] & R0) == 0) S0 |= (1u << s); }
            if (__builtin_popcount(S0) <= __builtin_popcount(D.out[0])) pass_r_old++;

            bool ok = (D.is_margin(1u) <= 0);
            if (ok) pass_r_sharp++;
            if (!ok) {
                for (int u = 1; u < n && !ok; u++) {
                    if (!D.has_arc(0, u) && !D.has_arc(u, 0)) {
                        if (D.is_margin(1u | (1u << u)) <= 0) ok = true;
                    }
                }
            }
            if (ok) pass_2is++;
            if (!ok) {
                uint32_t Iext = 1u | (S0 & ~D.in[0]);
                if (D.is_indep(Iext) && D.is_margin(Iext) <= 0) ok = true;
            }
            if (ok) pass_any_r_IS++;
        }
        cout << "  n=" << n << " (" << total << " trials): old(|S|<=d+)=" << pass_r_old
             << ", sharp({r})=" << pass_r_sharp
             << ", 2-IS=" << pass_2is
             << ", +ext=" << pass_any_r_IS << "\n" << flush;
    }

    // Test 2: Random 5-colorable digraphs (n=15, 20)
    cout << "\n=== Test 2: 5-Colorable Color-Class IS-Out-Expansion Benchmark ===\n";
    for (int n : {15, 20}) {
        int total = 10000;
        int pass_sf_old = 0; // Lane 87: some C_i has S(C_i) == empty
        int pass_sharp = 0;  // Some C_i has is_margin(C_i) <= 0
        for (int t = 0; t < total; t++) {
            Digraph D(n);
            double p = 0.08 + 0.42 * ((t % 6) / 5.0);
            int col[32];
            uint32_t cmask[5] = {0,0,0,0,0};
            for (int i = 0; i < n; i++) { col[i] = i % 5; cmask[col[i]] |= (1u << i); }
            bool ori = (t % 2 == 0);
            for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
                if (col[i] == col[j]) continue;
                if (ori) {
                    double r = uniform_real_distribution<double>(0,1)(rng);
                    if (r < p/2) D.add_arc(i, j); else if (r < p) D.add_arc(j, i);
                } else {
                    if (uniform_real_distribution<double>(0,1)(rng) < p) D.add_arc(i, j);
                    if (uniform_real_distribution<double>(0,1)(rng) < p) D.add_arc(j, i);
                }
            }
            while (!D.is_sf()) {
                for (int i = 0; i < n; i++) if (!D.in[i]) {
                    int u = rng() % n;
                    while (u == i || col[u] == col[i]) u = rng() % n;
                    if (ori && D.has_arc(i, u)) D.del_arc(i, u);
                    D.add_arc(u, i);
                }
            }
            bool ok_old = false, ok_sharp = false;
            for (int c = 0; c < 5; c++) {
                uint32_t I = cmask[c];
                uint32_t nplus = 0, m = I;
                while (m) { int u = __builtin_ctz(m); m &= m - 1; nplus |= D.out[u]; }
                uint32_t R = ((1u << n) - 1) & ~(I | nplus);
                bool has_src = false; m = R;
                while (m) { int s = __builtin_ctz(m); m &= m - 1; if ((D.in[s] & R) == 0) { has_src = true; break; } }
                if (!has_src) ok_old = true;
                if (D.is_margin(I) <= 0) ok_sharp = true;
            }
            if (ok_old) pass_sf_old++;
            if (ok_sharp) pass_sharp++;
        }
        cout << "  n=" << n << " (" << total << " trials): old(S(C_i)==0)=" << pass_sf_old
             << ", sharp(IS-OutExp)=" << pass_sharp << "\n" << flush;
    }

    // Test 3: Check if ANY even-order source-free digraph G (n=6, 8) has gamma_QK(G) == n/2 AND a vertex missed by all size-(n/2) QKs!
    cout << "\n=== Test 3: Search for even-order G with gamma_QK(G)=n/2 and a vertex missed by all size-(n/2) QKs ===\n";
    for (int n : {6, 8}) {
        int k = n / 2;
        int found_tight = 0, found_missed = 0;
        for (int t = 0; t < 20000; t++) {
            Digraph D(n);
            // Bias toward sparse/low-outdeg graphs where gamma_QK can reach n/2
            double p = 0.05 + 0.25 * ((t % 4) / 3.0);
            for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (i != j && uniform_real_distribution<double>(0,1)(rng) < p) D.add_arc(i, j);
            while (!D.is_sf()) {
                for (int i = 0; i < n; i++) if (!D.in[i]) {
                    int u = rng() % (n - 1); if (u >= i) u++;
                    D.add_arc(u, i);
                }
            }
            // Enumerate all QKs of size <= k
            uint32_t all = (1u << n) - 1;
            uint32_t out2[12];
            for (int i = 0; i < n; i++) {
                uint32_t cov = (1u << i) | D.out[i], m = D.out[i];
                while (m) { int u = __builtin_ctz(m); m &= m - 1; cov |= D.out[u]; }
                out2[i] = cov;
            }
            int min_sz = n + 1;
            uint32_t union_k = 0;
            for (uint32_t mask = 1; mask < (1u << n); mask++) {
                int sz = __builtin_popcount(mask);
                if (sz > k) continue;
                if (!D.is_indep(mask)) continue;
                uint32_t cov = 0, m = mask;
                while (m) { int u = __builtin_ctz(m); m &= m - 1; cov |= out2[u]; }
                if (cov == all) {
                    if (sz < min_sz) min_sz = sz;
                    if (sz == k) union_k |= mask;
                }
            }
            if (min_sz == k) {
                found_tight++;
                if (union_k != all) {
                    found_missed++;
                    if (found_missed == 1) {
                        cout << "  [FOUND TIGHT-MISSED at n=" << n << "] missed mask=" << (all & ~union_k) << "\n";
                        for (int i = 0; i < n; i++) {
                            cout << "    " << i << " -> {";
                            for (int j = 0; j < n; j++) if (D.has_arc(i,j)) cout << j << ",";
                            cout << "}\n";
                        }
                    }
                }
            }
        }
        cout << "  n=" << n << ": tight(gamma=" << k << ")=" << found_tight << ", missed=" << found_missed << "\n" << flush;
    }
    return 0;
}
