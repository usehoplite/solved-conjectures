#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    uint32_t adj[16];
    uint32_t in_adj[16];
};
inline uint32_t n1_mask(const Digraph& D, uint32_t S) {
    uint32_t out = S, m = S;
    while (m) { int u = __builtin_ctz(m); out |= D.adj[u]; m &= m - 1; }
    return out;
}
inline uint32_t n2_mask(const Digraph& D, uint32_t S) { return n1_mask(D, n1_mask(D, S)); }
inline uint32_t n1_sub(const Digraph& D, uint32_t S, uint32_t sub) {
    uint32_t out = S, m = S;
    while (m) { int u = __builtin_ctz(m); out |= (D.adj[u] & sub); m &= m - 1; }
    return out;
}
inline uint32_t n2_sub(const Digraph& D, uint32_t S, uint32_t sub) { return n1_sub(D, n1_sub(D, S, sub), sub); }
inline bool is_indep(const Digraph& D, uint32_t S) {
    uint32_t m = S;
    while (m) { int u = __builtin_ctz(m); if (D.adj[u] & S) return false; m &= m - 1; }
    return true;
}
void enum_is(const Digraph& D, uint32_t sub, uint32_t avail, uint32_t cur, vector<uint32_t>& out) {
    if (avail == 0) { if (cur) out.push_back(cur); return; }
    int u = __builtin_ctz(avail); uint32_t bit = 1u << u;
    enum_is(D, sub, avail ^ bit, cur, out);
    enum_is(D, sub, avail & ~(D.adj[u] | D.in_adj[u] | bit), cur | bit, out);
}
void enum_qks_sub(const Digraph& D, uint32_t sub, uint32_t avail, uint32_t cur, vector<uint32_t>& out) {
    if (avail == 0) { if (n2_sub(D, cur, sub) == sub) out.push_back(cur); return; }
    int u = __builtin_ctz(avail); uint32_t bit = 1u << u;
    enum_qks_sub(D, sub, avail ^ bit, cur, out);
    enum_qks_sub(D, sub, avail & ~(D.adj[u] | D.in_adj[u] | bit), cur | bit, out);
}
bool alpha_le_2(const Digraph& D) {
    uint32_t sym[16];
    for (int u = 0; u < D.n; u++) sym[u] = D.adj[u] | D.in_adj[u] | (1u << u);
    for (int a = 0; a < D.n; a++)
        for (int b = a + 1; b < D.n; b++) {
            if ((sym[a] >> b) & 1) continue;
            for (int c = b + 1; c < D.n; c++)
                if (!((sym[a] >> c) & 1) && !((sym[b] >> c) & 1)) return false;
        }
    return true;
}
bool has_unblocked_2step(const Digraph& D, uint32_t S) {
    uint32_t full = (1u << D.n) - 1u;
    uint32_t rem = full & ~n2_mask(D, S);
    if (rem == 0) return true;
    vector<uint32_t> qks;
    enum_qks_sub(D, rem, rem, 0, qks);
    for (uint32_t qp : qks) if (is_indep(D, S | qp)) return true;
    return false;
}

int main() {
    mt19937 rng(20261204);
    int fails_all = 0, fails_a2 = 0, fails_strict = 0, total = 0;
    Digraph ce{}, ce_a2{};
    vector<int> ce_w, ce_a2_w;

    for (int n : {4, 5, 6, 7, 8, 9}) {
        int trials = (n <= 7) ? 8000 : 3000;
        for (int t = 0; t < trials; t++) {
            Digraph D{}; D.n = n;
            double p = (t % 3 == 0) ? 0.3 : ((t % 3 == 1) ? 0.5 : 0.75);
            bool ori = (t % 2 == 0);
            for (int u = 0; u < n; u++)
                for (int v = u + 1; v < n; v++) {
                    double r = (double)(rng() % 1000) / 1000.0;
                    if (ori) {
                        if (r < p * 0.5) { D.adj[u] |= (1u << v); D.in_adj[v] |= (1u << u); }
                        else if (r < p) { D.adj[v] |= (1u << u); D.in_adj[u] |= (1u << v); }
                    } else {
                        if ((double)(rng() % 1000) / 1000.0 < p) { D.adj[u] |= (1u << v); D.in_adj[v] |= (1u << u); }
                        if ((double)(rng() % 1000) / 1000.0 < p) { D.adj[v] |= (1u << u); D.in_adj[u] |= (1u << v); }
                    }
                }
            // Strictly positive weights (including skewed exponential weights!)
            vector<int> w(n);
            for (int u = 0; u < n; u++) {
                if (t % 4 == 0) w[u] = 1; // uniform
                else if (t % 4 == 1) w[u] = 1 + (rng() % 20);
                else if (t % 4 == 2) w[u] = 1 << (rng() % 10); // skewed positive!
                else w[u] = (rng() % 5 == 0) ? 1 : (100 + rng() % 100);
            }
            vector<uint32_t> iss;
            enum_is(D, (1u << n) - 1u, (1u << n) - 1u, 0, iss);
            int best_w = -1;
            for (uint32_t S : iss) {
                uint32_t n1 = n1_mask(D, S);
                int ws = 0;
                for (int u = 0; u < n; u++) if ((n1 >> u) & 1) ws += w[u];
                best_w = max(best_w, ws);
            }
            bool any_ok = false, all_ok = true;
            for (uint32_t S : iss) {
                uint32_t n1 = n1_mask(D, S);
                int ws = 0;
                for (int u = 0; u < n; u++) if ((n1 >> u) & 1) ws += w[u];
                if (ws == best_w) {
                    bool ok = has_unblocked_2step(D, S);
                    if (ok) any_ok = true;
                    else all_ok = false;
                }
            }
            total++;
            if (!all_ok) fails_strict++;
            if (!any_ok) {
                fails_all++;
                if (ce.n == 0) { ce = D; ce_w = w; }
                if (alpha_le_2(D)) {
                    fails_a2++;
                    if (ce_a2.n == 0) { ce_a2 = D; ce_a2_w = w; }
                }
            }
        }
    }
    cout << "Positive-weight MaxIS-2Step (" << total << " trials, n=4..9):\n";
    cout << "  fails_any_argmax = " << fails_all << ", fails_alpha<=2 = " << fails_a2
         << ", fails_all_argmax = " << fails_strict << "\n";
    if (ce.n > 0) {
        cout << "  CE (n=" << ce.n << ", alpha<=2=" << alpha_le_2(ce) << ") adj=[";
        for (int u = 0; u < ce.n; u++) cout << ce.adj[u] << (u + 1 < ce.n ? "," : "");
        cout << "] w=[";
        for (int u = 0; u < ce.n; u++) cout << ce_w[u] << (u + 1 < ce.n ? "," : "");
        cout << "]\n";
    }
    if (ce_a2.n > 0) {
        cout << "  CE alpha<=2 (n=" << ce_a2.n << ") adj=[";
        for (int u = 0; u < ce_a2.n; u++) cout << ce_a2.adj[u] << (u + 1 < ce_a2.n ? "," : "");
        cout << "] w=[";
        for (int u = 0; u < ce_a2.n; u++) cout << ce_a2_w[u] << (u + 1 < ce_a2.n ? "," : "");
        cout << "]\n";
    }
    return 0;
}
