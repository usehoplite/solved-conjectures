#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[20], in[20];
    Digraph(int n=0) : n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_sf() const { for (int i = 0; i < n; i++) if (!in[i]) return false; return true; }
    bool is_indep(uint32_t I) const {
        uint32_t m = I;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; if (out[u] & I) return false; }
        return true;
    }
    int is_margin(uint32_t I) const {
        uint32_t all = (1u << n) - 1;
        uint32_t nplus = 0, m = I;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; nplus |= out[u]; }
        nplus &= ~I;
        uint32_t R = all & ~(I | nplus);
        uint32_t S = 0; m = R;
        while (m) { int s = __builtin_ctz(m); m &= m - 1; if ((in[s] & R) == 0) S |= (1u << s); }
        uint32_t T = 0; m = S;
        while (m) { int s = __builtin_ctz(m); m &= m - 1; T |= (out[s] & R); }
        int szI = __builtin_popcount(I), szS = __builtin_popcount(S), icov_g = 0;
        m = I;
        while (m) { int x = __builtin_ctz(m); m &= m - 1; if (S & in[x]) icov_g++; }
        int szY = __builtin_popcount(R & ~(S | T));
        return (szI - icov_g) + szS + (szY / 2) - (n / 2);
    }
};

int count_avoid_qks(const Digraph& D, int v, int max_sz) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    uint32_t out2[12];
    for (int i = 0; i < n; i++) {
        uint32_t cov = (1u << i) | D.out[i], m = D.out[i];
        while (m) { int u = __builtin_ctz(m); m &= m - 1; cov |= D.out[u]; }
        out2[i] = cov;
    }
    int cnt = 0;
    for (uint32_t mask = 1; mask < (1u << n); mask++) {
        if ((mask >> v) & 1u) continue;
        if (__builtin_popcount(mask) > max_sz) continue;
        if (!D.is_indep(mask)) continue;
        uint32_t cov = 0, m = mask;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; cov |= out2[u]; }
        if (cov == all) cnt++;
    }
    return cnt;
}

int main() {
    mt19937_64 rng(999);
    cout << "=== Smooth-gradient SA for Vertex-Avoidance CE at n=5, 6 ===\n";
    for (int n : {5, 6}) {
        int lim = n / 2;
        int best = 100;
        Digraph bestD;
        for (int rep = 0; rep < 80 && best > 0; rep++) {
            Digraph D(n);
            // Seed with hub 0 -> 2..n-1, 1 -> 0
            D.add_arc(1, 0);
            for (int i = 2; i < n; i++) { D.add_arc(0, i); D.add_arc(i, 1); }
            int cur = count_avoid_qks(D, 0, lim);
            if (cur < best) { best = cur; bestD = D; }
            for (int st = 0; st < 3000 && best > 0; st++) {
                int u = rng() % n, v = rng() % (n - 1); if (v >= u) v++;
                bool had = D.has_arc(u, v);
                if (had) D.del_arc(u, v); else D.add_arc(u, v);
                if (!D.is_sf()) { if (had) D.add_arc(u, v); else D.del_arc(u, v); continue; }
                int nxt = count_avoid_qks(D, 0, lim);
                if (nxt <= cur || (rng() % 15 == 0)) {
                    cur = nxt;
                    if (cur < best) { best = cur; bestD = D; }
                } else {
                    if (had) D.add_arc(u, v); else D.del_arc(u, v);
                }
            }
        }
        cout << "  n=" << n << " (lim=" << lim << "): min_avoid_qks=" << best
             << (best == 0 ? " [FOUND VA CE!]" : " [0 CEs]") << "\n";
        if (best == 0) {
            for (int i = 0; i < n; i++) {
                cout << "    " << i << " -> {";
                for (int j = 0; j < n; j++) if (bestD.has_arc(i,j)) cout << j << ",";
                cout << "}\n";
            }
        }
    }

    cout << "\n=== Extracting n=9 sink-free 4-col+1v obstruction to ALL IS containing r ===\n";
    int nn = 9;
    int col[9] = {4, 0, 1, 2, 3, 0, 1, 2, 3};
    auto all_IS_fail = [&](const Digraph& G) {
        for (uint32_t mask = 1; mask < (1u << nn); mask += 2) { // contains 0
            if (G.is_indep(mask) && G.is_margin(mask) <= 0) return false;
        }
        return true;
    };
    for (int rep = 0; rep < 50; rep++) {
        Digraph D(nn);
        D.add_arc(0, 1);
        for (int i = 2; i < nn; i++) {
            if (col[i] != col[1]) D.add_arc(1, i); else D.add_arc(2, i);
            D.add_arc(i, 0);
        }
        if (!D.is_sf()) D.add_arc(2, 1);
        auto score = [&](const Digraph& G) {
            for (int i = 0; i < nn; i++) if (!G.in[i] || !G.out[i]) return -100;
            int mn = 100;
            for (uint32_t mask = 1; mask < (1u << nn); mask += 2) {
                if (G.is_indep(mask)) mn = min(mn, G.is_margin(mask));
            }
            return mn;
        };
        int cur = score(D);
        for (int st = 0; st < 8000; st++) {
            if (cur >= 1 && all_IS_fail(D)) {
                cout << "  FOUND n=9 sink-free 4-col+1v where EVERY IS I ni 0 has margin(I) >= " << cur << ":\n";
                for (int i = 0; i < nn; i++) {
                    cout << "    " << i << " (col=" << col[i] << ") -> {";
                    for (int j = 0; j < nn; j++) if (D.has_arc(i,j)) cout << j << ",";
                    cout << "}\n";
                }
                return 0;
            }
            int u = rng() % nn, v = rng() % nn;
            if (u == v || col[u] == col[v]) continue;
            bool had = D.has_arc(u, v);
            if (had) D.del_arc(u, v); else D.add_arc(u, v);
            int nxt = score(D);
            if (nxt >= cur || (nxt > -50 && (rng() % 20 == 0))) cur = nxt;
            else { if (had) D.add_arc(u, v); else D.del_arc(u, v); }
        }
    }
    cout << "  No all-IS obstruction at n=9\n";
    return 0;
}
