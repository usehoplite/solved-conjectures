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

// S0-drop IS-Out-Expansion numerator for IS I (valid whenever R_I = D - N^+[I] is 2-KP, i.e., r in N^+[I])
int is_outexp_s0_num(const Digraph& D, uint32_t I) {
    uint32_t R = D.all & ~D.cov1(I);
    uint32_t S = 0, t = R;
    while (t) { int u = __builtin_ctz(t); t &= t - 1; if ((D.in[u] & R) == 0) S |= (1u << u); }
    uint32_t S0 = 0, Sp = 0; t = S;
    while (t) { int u = __builtin_ctz(t); t &= t - 1; if ((D.out[u] & R) == 0) S0 |= (1u << u); else Sp |= (1u << u); }
    uint32_t T = (D.cov1(Sp) & R) & ~Sp;
    uint32_t IS_hit = 0; t = I;
    while (t) { int x = __builtin_ctz(t); t &= t - 1; if (D.in[x] & Sp) IS_hit |= (1u << x); }
    return D.n + __builtin_popcount(I) - 2 * __builtin_popcount(IS_hit)
           - __builtin_popcount(D.cov1(I) & ~I) - __builtin_popcount(S0)
           + __builtin_popcount(Sp) - __builtin_popcount(T);
}

// Best S0-drop numerator over all IS I of size 1 or 2 hitting N^-[r] (so r in N^+[I], hence R_I is 2-KP!)
int best_is12_in_s0_num(const Digraph& D, int r) {
    uint32_t starters = (1u << r) | D.in[r];
    int best = 1000;
    uint32_t ts = starters;
    while (ts) {
        int w = __builtin_ctz(ts); ts &= ts - 1;
        best = min(best, is_outexp_s0_num(D, 1u << w));
        uint32_t nonadj = D.all & ~((1u << w) | D.out[w] | D.in[w]);
        uint32_t t2 = nonadj;
        while (t2) {
            int u = __builtin_ctz(t2); t2 &= t2 - 1;
            best = min(best, is_outexp_s0_num(D, (1u << w) | (1u << u)));
        }
    }
    return best;
}

// Also test: when D - {r} HAS sources S_dmr != empty, what is best_is12_in_s0_num(D, r)?
int main() {
    mt19937_64 rng(91202677ULL);
    cout << "=== SA Attack on best_is12_in_s0_num(D, r) for 4-col+1v & 2-acyclic+1v ===" << endl;
    for (int mode = 0; mode < 2; mode++) {
        cout << (mode == 0 ? "\n--- Mode 0: 4-col+1v ---" : "\n--- Mode 1: 2-acyclic+1v ---") << endl;
        for (int n : {9, 10, 11, 12, 14, 16}) {
            int thresh = (n % 2 == 0) ? (n + 1) : (n - 1);
            int max_mn = -100, fails_all = 0, fails_dmr_has_src = 0, fails_sinkfree = 0;
            bool printed = false;
            int restarts = 80, steps = 2000;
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
                int cur = best_is12_in_s0_num(D, 0);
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
                    int nxt = best_is12_in_s0_num(D, 0);
                    if (nxt >= cur || (rng() % 100 < 3)) {
                        cur = nxt;
                        if (cur > max_mn) max_mn = cur;
                        if (cur > thresh) {
                            fails_all++;
                            uint32_t sub = D.all & ~1u;
                            bool has_src = false;
                            for (int i = 1; i < n; i++) if ((D.in[i] & sub) == 0) has_src = true;
                            if (has_src) fails_dmr_has_src++;
                            bool sf_sink = true;
                            for (int i = 0; i < n; i++) if (D.out[i] == 0) sf_sink = false;
                            if (sf_sink) fails_sinkfree++;
                            if (!printed) {
                                printed = true;
                                cout << "  !!! OBSTRUCTION at n=" << n << " (thresh=" << thresh
                                     << ", mn=" << cur << ", ori=" << ori << ", dmr_has_src=" << has_src
                                     << ", sinkfree=" << sf_sink << ")" << endl;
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
            cout << "n=" << n << " (thresh=" << thresh << "): max_mn=" << max_mn
                 << " fails=" << fails_all << "/" << restarts
                 << " (dmr_has_src=" << fails_dmr_has_src << ", sinkfree=" << fails_sinkfree << ")" << endl;
        }
    }
    return 0;
}
