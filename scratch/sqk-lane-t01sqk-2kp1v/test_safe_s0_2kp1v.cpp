#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[24], in[24], all;
    void init(int n_) { n = n_; all = (1u << n) - 1u; for (int i = 0; i < n; i++) out[i] = in[i] = 0; }
    void add_arc(int u, int v) { if (u == v) return; out[u] |= (1u << v); in[v] |= (1u << u); }
    void rem_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool source_free() const { for (int i = 0; i < n; i++) if (in[i] == 0) return false; return true; }
    uint32_t cov1(uint32_t Q) const {
        uint32_t c1 = Q, t = Q;
        while (t) { int u = __builtin_ctz(t); t &= t - 1; c1 |= out[u]; }
        return c1;
    }
};

// 100% rigorous Safe-S0-Drop IS-Out-Expansion numerator
int safe_s0_num(const Digraph& D, uint32_t I) {
    uint32_t R = D.all & ~D.cov1(I);
    uint32_t S = 0, t = R;
    while (t) { int u = __builtin_ctz(t); t &= t - 1; if ((D.in[u] & R) == 0) S |= (1u << u); }
    uint32_t S0 = 0, Sp = 0; t = S;
    while (t) { int u = __builtin_ctz(t); t &= t - 1; if ((D.out[u] & R) == 0) S0 |= (1u << u); else Sp |= (1u << u); }
    uint32_t Tp = (D.cov1(Sp) & R) & ~Sp;
    uint32_t Yp = R & ~(S0 | Sp | Tp);
    // Fixed-point computation of S0_safe and S0_rem
    uint32_t S0_safe = S0, S0_rem = 0;
    while (true) {
        uint32_t evictors = Sp | Yp | S0_rem;
        uint32_t I_safe = 0;
        t = I;
        while (t) {
            int x = __builtin_ctz(t); t &= t - 1;
            if ((D.in[x] & evictors) == 0) I_safe |= (1u << x);
        }
        uint32_t N1_safe = D.cov1(I_safe) & ~I_safe;
        uint32_t new_safe = 0;
        t = S0_safe;
        while (t) {
            int s = __builtin_ctz(t); t &= t - 1;
            if (D.in[s] & N1_safe) new_safe |= (1u << s);
        }
        if (new_safe == S0_safe) break;
        S0_rem |= (S0_safe & ~new_safe);
        S0_safe = new_safe;
    }
    uint32_t I_evict = 0;
    uint32_t def_in_Q = Sp | S0_rem;
    t = I;
    while (t) {
        int x = __builtin_ctz(t); t &= t - 1;
        if (D.in[x] & def_in_Q) I_evict |= (1u << x);
    }
    return D.n + __builtin_popcount(I) - 2 * __builtin_popcount(I_evict)
           - __builtin_popcount(D.cov1(I) & ~I) - __builtin_popcount(S0_safe)
           + __builtin_popcount(S0_rem) + __builtin_popcount(Sp) - __builtin_popcount(Tp);
}

int best_is12_in_safe_s0_num(const Digraph& D, int r) {
    uint32_t starters = (1u << r) | D.in[r];
    int best = 1000;
    uint32_t ts = starters;
    while (ts) {
        int w = __builtin_ctz(ts); ts &= ts - 1;
        best = min(best, safe_s0_num(D, 1u << w));
        uint32_t nonadj = D.all & ~((1u << w) | D.out[w] | D.in[w]);
        uint32_t t2 = nonadj;
        while (t2) {
            int u = __builtin_ctz(t2); t2 &= t2 - 1;
            best = min(best, safe_s0_num(D, (1u << w) | (1u << u)));
        }
    }
    return best;
}

int main() {
    mt19937_64 rng(91202688ULL);
    cout << "=== Deep SA on RIGOROUS safe_s0_num (IS size <= 2 hitting N^-[r]) ===" << endl;
    for (int mode = 0; mode < 2; mode++) {
        cout << (mode == 0 ? "\n--- Mode 0: 4-col+1v ---" : "\n--- Mode 1: 2-acyclic+1v ---") << endl;
        for (int n : {9, 10, 11, 12, 14, 16}) {
            int thresh = (n % 2 == 0) ? (n + 1) : (n - 1);
            int max_mn = -100, fails = 0;
            bool printed = false;
            int restarts = 100, steps = 2500;
            for (int tr = 0; tr < restarts; tr++) {
                bool ori = (tr % 2 == 0);
                vector<int> part(n, -1);
                if (mode == 0) {
                    if (tr % 3 == 0) for (int i = 1; i < n; i++) part[i] = min(i - 1, 3);
                    else for (int i = 1; i < n; i++) part[i] = (i - 1) % 4;
                } else {
                    int k = (tr % 3 == 0) ? max(1, (n - 1) / 3) : (n - 1) / 2;
                    for (int i = 1; i < n; i++) part[i] = (i <= k ? 0 : 1);
                }
                auto allowed = [&](int a, int b) {
                    if (a == b) return false;
                    if (a == 0 || b == 0) return true;
                    if (mode == 0) return part[a] != part[b];
                    else return (part[a] != part[b]) || (a < b);
                };
                Digraph D; D.init(n);
                for (int i = 0; i < n; i++) {
                    vector<int> cs;
                    for (int u = 0; u < n; u++) if (allowed(u, i)) cs.push_back(u);
                    D.add_arc(cs[rng() % cs.size()], i);
                }
                for (int e = 0; e < n; e++) {
                    int a = rng() % n, b = rng() % n;
                    if (allowed(a, b) && !(ori && D.has_arc(b, a))) D.add_arc(a, b);
                }
                int cur = best_is12_in_safe_s0_num(D, 0);
                for (int s = 0; s < steps; s++) {
                    int a = rng() % n, b = rng() % n;
                    if (!allowed(a, b)) continue;
                    bool had_ab = D.has_arc(a, b), had_ba = D.has_arc(b, a);
                    if (had_ab) {
                        D.rem_arc(a, b);
                        if (D.in[b] == 0) { D.add_arc(a, b); continue; }
                    } else {
                        if (ori && had_ba) {
                            D.rem_arc(b, a);
                            if (D.in[a] == 0) { D.add_arc(b, a); continue; }
                        }
                        D.add_arc(a, b);
                    }
                    int nxt = best_is12_in_safe_s0_num(D, 0);
                    if (nxt >= cur || (rng() % 100 < 3)) {
                        cur = nxt;
                        if (cur > max_mn) max_mn = cur;
                        if (cur > thresh) {
                            fails++;
                            if (!printed) {
                                printed = true;
                                cout << "  !!! OBSTRUCTION at n=" << n << " (thresh=" << thresh
                                     << ", mn=" << cur << ", ori=" << ori << ")" << endl;
                                for (int i = 0; i < n; i++) {
                                    cout << "    " << i << " (p=" << part[i] << ") ->";
                                    for (int j = 0; j < n; j++) if (D.has_arc(i, j)) cout << " " << j;
                                    cout << endl;
                                }
                            }
                            break;
                        }
                    } else {
                        if (had_ab) D.add_arc(a, b);
                        else { D.rem_arc(a, b); if (ori && had_ba) D.add_arc(b, a); }
                    }
                }
            }
            cout << "n=" << n << " (thresh=" << thresh << "): max_mn=" << max_mn << " fails=" << fails << "/" << restarts << endl;
        }
    }
    return 0;
}
