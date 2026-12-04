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

// Exact numerator of IS-out-expansion bound: we need floor(num / 2) <= floor(n / 2), i.e.,
// for even n: num <= n + 1; for odd n: num <= n - 1.
int is_outexp_num(const Digraph& D, uint32_t I) {
    uint32_t R = D.all & ~D.cov1(I);
    uint32_t S = 0, t = R;
    while (t) { int u = __builtin_ctz(t); t &= t - 1; if ((D.in[u] & R) == 0) S |= (1u << u); }
    uint32_t T = (D.cov1(S) & R) & ~S;
    uint32_t IS_hit = 0; t = I;
    while (t) { int x = __builtin_ctz(t); t &= t - 1; if (D.in[x] & S) IS_hit |= (1u << x); }
    return D.n + __builtin_popcount(I) - 2 * __builtin_popcount(IS_hit)
           - __builtin_popcount(D.cov1(I) & ~I) + __builtin_popcount(S) - __builtin_popcount(T);
}

// Smooth energy to MAXIMIZE: min_{w in {r} U N^-(r)} is_outexp_num(D, {w})
// (plus small tie-breaker: average over w in {r} U N^-(r))
pair<int, int> eval_single_in(const Digraph& D, int r) {
    int mn = is_outexp_num(D, 1u << r);
    int sum = mn, cnt = 1;
    uint32_t tin = D.in[r];
    while (tin) {
        int w = __builtin_ctz(tin); tin &= tin - 1;
        int v = is_outexp_num(D, 1u << w);
        if (v < mn) mn = v;
        sum += v; cnt++;
    }
    return {mn, sum * 100 / cnt};
}

int main() {
    mt19937_64 rng(202691ULL);
    cout << "=== Deep SA on best_single_in_num for 4-col+1v (mode 0) & 2-acyclic+1v (mode 1) ===" << endl;
    for (int mode = 0; mode < 2; mode++) {
        cout << (mode == 0 ? "\n--- Mode 0: 4-colorable + 1v ---" : "\n--- Mode 1: 2-acyclic + 1v ---") << endl;
        for (int n : {9, 10, 11, 12, 14, 16, 18, 20}) {
            int thresh = (n % 2 == 0) ? (n + 1) : (n - 1); // fail iff min_num > thresh
            int max_mn = -100;
            int fails = 0;
            bool printed = false;
            int restarts = 80;
            int steps = 2500;
            for (int tr = 0; tr < restarts; tr++) {
                bool ori = (tr % 2 == 0);
                // Partition 1..n-1
                vector<int> part(n, -1);
                if (mode == 0) {
                    // unbalanced or balanced 4-coloring
                    if (tr % 3 == 0) {
                        // unbalanced: 1, 1, 1, rest
                        for (int i = 1; i < n; i++) part[i] = min(i - 1, 3);
                    } else {
                        for (int i = 1; i < n; i++) part[i] = (i - 1) % 4;
                    }
                } else {
                    // 2 acyclic sets: 1..k and k+1..n-1 (arcs inside each set only go i < j)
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
                // Start sparse
                for (int i = 0; i < n; i++) {
                    vector<int> cs;
                    for (int u = 0; u < n; u++) if (allowed(u, i)) cs.push_back(u);
                    int u = cs[rng() % cs.size()];
                    D.add_arc(u, i);
                }
                // Add a few random arcs
                for (int e = 0; e < n; e++) {
                    int a = rng() % n, b = rng() % n;
                    if (allowed(a, b) && !(ori && D.has_arc(b, a))) D.add_arc(a, b);
                }
                auto cur = eval_single_in(D, 0);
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
                    auto nxt = eval_single_in(D, 0);
                    if (nxt >= cur || (rng() % 100 < 3)) {
                        cur = nxt;
                        if (cur.first > max_mn) max_mn = cur.first;
                        if (cur.first > thresh) {
                            fails++;
                            if (!printed) {
                                printed = true;
                                cout << "  !!! OBSTRUCTION at n=" << n << " (thresh=" << thresh
                                     << ", mn=" << cur.first << ", ori=" << ori << ") d^+(0)="
                                     << __builtin_popcount(D.out[0]) << " d^-(0)=" << __builtin_popcount(D.in[0]) << endl;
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
