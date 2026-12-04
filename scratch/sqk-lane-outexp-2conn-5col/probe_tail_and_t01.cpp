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
        int szI = __builtin_popcount(I);
        int szS = __builtin_popcount(S);
        int icov_g = 0; m = I;
        while (m) { int x = __builtin_ctz(m); m &= m - 1; if (S & in[x]) icov_g++; }
        int szY = __builtin_popcount(R & ~(S | T));
        int qbound = (szI - icov_g) + szS + (szY / 2);
        return qbound - (n / 2);
    }
};

// Check if there exists ANY independent set I containing 0 with is_margin(I) <= 0
bool any_good_IS_containing_0(const Digraph& D) {
    if (D.is_margin(1u) <= 0) return true;
    // Try all 2-IS and 3-IS containing 0
    uint32_t cands = ((1u << D.n) - 1) & ~(1u | D.out[0] | D.in[0]);
    vector<int> vs;
    for (int u = 1; u < D.n; u++) if ((cands >> u) & 1u) vs.push_back(u);
    for (int u : vs) if (D.is_margin(1u | (1u << u)) <= 0) return true;
    for (size_t i = 0; i < vs.size(); i++) {
        for (size_t j = i + 1; j < vs.size(); j++) {
            int u = vs[i], w = vs[j];
            if (!D.has_arc(u, w) && !D.has_arc(w, u)) {
                if (D.is_margin(1u | (1u << u) | (1u << w)) <= 0) return true;
            }
        }
    }
    return false;
}

int main() {
    mt19937_64 rng(2026);

    // 1. Inspect the rare 4-col+1v instances where 2-IS fails!
    cout << "=== Part 1: Inspecting 4-col+1v (n=15) where 2-IS fails ===\n";
    int n = 15, fail_2is = 0, fail_3is = 0;
    for (int t = 0; t < 20000; t++) {
        Digraph D(n);
        double p = 0.08 + 0.42 * ((t % 6) / 5.0);
        int col[32]; col[0] = 4;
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
                int u = rng() % n; while (u == i || col[u] == col[i]) u = rng() % n;
                if (ori && D.has_arc(i, u)) D.del_arc(i, u);
                D.add_arc(u, i);
            }
        }
        bool ok2 = (D.is_margin(1u) <= 0);
        for (int u = 1; u < n && !ok2; u++) if (!D.has_arc(0, u) && !D.has_arc(u, 0)) if (D.is_margin(1u | (1u << u)) <= 0) ok2 = true;
        if (!ok2) {
            fail_2is++;
            bool ok3 = any_good_IS_containing_0(D);
            if (!ok3) {
                fail_3is++;
                if (fail_3is <= 3) {
                    int sinks = 0;
                    for (int i = 0; i < n; i++) if (!D.out[i]) sinks++;
                    cout << "  [3-IS FAIL] t=" << t << " d+(0)=" << __builtin_popcount(D.out[0])
                         << " d-(0)=" << __builtin_popcount(D.in[0])
                         << " sinks=" << sinks
                         << " margin({0})=" << D.is_margin(1u) << "\n";
                }
            }
        }
    }
    cout << "  20k trials at n=15: fail_2is=" << fail_2is << ", fail_3is=" << fail_3is << "\n";

    // 2. SA attack on 5-colorable IS-Out-Expansion: can ALL 5 color classes have is_margin(C_i) >= 1?
    cout << "\n=== Part 2: SA Attack on 5-Colorable IS-Out-Expansion (all 5 C_i fail) ===\n";
    for (int nn : {10, 12, 15, 16, 20}) {
        int best_min_margin = -100;
        Digraph bestD;
        uint32_t cmask[5] = {0,0,0,0,0};
        int col[32];
        for (int i = 0; i < nn; i++) { col[i] = i % 5; cmask[col[i]] |= (1u << i); }
        auto eval5 = [&](const Digraph& D) {
            if (!D.is_sf()) return -100;
            int mn = 100;
            for (int c = 0; c < 5; c++) mn = min(mn, D.is_margin(cmask[c]));
            return mn; // want >= 1!
        };
        for (int rep = 0; rep < 40 && best_min_margin < 1; rep++) {
            Digraph D(nn);
            for (int i = 0; i < nn; i++) D.add_arc(i, (i+1)%nn);
            int cur = eval5(D);
            if (cur > best_min_margin) { best_min_margin = cur; bestD = D; }
            for (int st = 0; st < 15000 && best_min_margin < 1; st++) {
                int u = rng() % nn, v = rng() % nn;
                if (u == v || col[u] == col[v]) continue;
                bool had = D.has_arc(u, v);
                if (had) D.del_arc(u, v); else D.add_arc(u, v);
                int nxt = eval5(D);
                if (nxt >= cur || (nxt > -50 && (rng() % 25 == 0))) {
                    cur = nxt;
                    if (cur > best_min_margin) { best_min_margin = cur; bestD = D; }
                } else {
                    if (had) D.add_arc(u, v); else D.del_arc(u, v);
                }
            }
        }
        cout << "  n=" << setw(2) << nn << ": max min_{i=1..5} margin(C_i) = " << best_min_margin
             << (best_min_margin >= 1 ? " [OBSTRUCTION FOUND!]" : " [0 obstructions]") << "\n" << flush;
    }

    // 3. SA attack on 4-col+1v: can EVERY IS I containing r fail is_margin(I) <= 0 (with NO sinks)?
    cout << "\n=== Part 3: SA Attack on 4-col+1v (sink-free) where ALL 1/2/3-IS containing r fail ===\n";
    for (int nn : {9, 10, 11, 12, 14, 15}) {
        bool found = false;
        int col[32]; col[0] = 4;
        for (int i = 1; i < nn; i++) col[i] = (i - 1) % 4;
        for (int rep = 0; rep < 30 && !found; rep++) {
            Digraph D(nn);
            // Seed with r=0 having out-degree 1 and many sources in R_r
            D.add_arc(0, 1);
            for (int i = 2; i < nn; i++) {
                if (col[i] != col[1]) D.add_arc(1, i);
                else D.add_arc(2, i);
                D.add_arc(i, 0);
            }
            if (!D.is_sf()) D.add_arc(2, 1);
            auto eval_r = [&](const Digraph& G) {
                for (int i = 0; i < nn; i++) if (!G.in[i] || !G.out[i]) return -100;
                int mn = G.is_margin(1u);
                uint32_t cands = ((1u << nn) - 1) & ~(1u | G.out[0] | G.in[0]);
                for (int u = 1; u < nn; u++) if ((cands >> u) & 1u) mn = min(mn, G.is_margin(1u | (1u << u)));
                return mn;
            };
            int cur = eval_r(D);
            for (int st = 0; st < 8000 && !found; st++) {
                if (cur >= 1 && !any_good_IS_containing_0(D)) { found = true; break; }
                int u = rng() % nn, v = rng() % nn;
                if (u == v || col[u] == col[v]) continue;
                bool had = D.has_arc(u, v);
                if (had) D.del_arc(u, v); else D.add_arc(u, v);
                int nxt = eval_r(D);
                if (nxt >= cur || (nxt > -50 && (rng() % 20 == 0))) cur = nxt;
                else { if (had) D.add_arc(u, v); else D.del_arc(u, v); }
            }
        }
        cout << "  n=" << setw(2) << nn << ": " << (found ? "FOUND 1/2/3-IS OBSTRUCTION!" : "0 obstructions") << "\n" << flush;
    }
    return 0;
}
