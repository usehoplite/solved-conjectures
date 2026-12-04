#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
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

// Check if S has an unblocked 2-step QK completion: exists Q' in Q(D - N++[S]) with S U Q' indep.
bool has_unblocked_2step(const Digraph& D, uint32_t S) {
    uint32_t full = (1u << D.n) - 1u;
    uint32_t rem = full & ~n2_mask(D, S);
    if (rem == 0) return true;
    vector<uint32_t> qks;
    enum_qks_sub(D, rem, rem, 0, qks);
    for (uint32_t qp : qks) {
        if (is_indep(D, S | qp)) return true;
    }
    return false;
}

// Test: for uniform w (and random w), does the max-weight IS S* ALWAYS have an unblocked 2-step completion?
// Even stronger: check if EVERY inclusion-maximal N^+[S] independent set S has an unblocked 2-step completion,
// OR if there is a digraph + weight w where the UNIQUE max-weight IS S* is BLOCKED!
int main() {
    // 1. Check exhaustive n=4 (all 4096) under uniform w: does SOME argmax-IS S* have an unblocked 2-step completion?
    int fails_n4_any = 0, fails_n4_a2 = 0;
    Digraph ce4{};
    for (int mask = 0; mask < (1 << 12); mask++) {
        Digraph D{}; D.n = 4;
        int idx = 0;
        for (int u = 0; u < 4; u++)
            for (int v = 0; v < 4; v++) {
                if (u == v) continue;
                if ((mask >> idx) & 1) { D.adj[u] |= (1u << v); D.in_adj[v] |= (1u << u); }
                idx++;
            }
        vector<uint32_t> iss;
        enum_is(D, 15, 15, 0, iss);
        int best_sz = 0;
        for (uint32_t S : iss) best_sz = max(best_sz, __builtin_popcount(n1_mask(D, S)));
        bool ok = false;
        for (uint32_t S : iss) {
            if (__builtin_popcount(n1_mask(D, S)) == best_sz && has_unblocked_2step(D, S)) {
                ok = true; break;
            }
        }
        if (!ok) {
            fails_n4_any++;
            ce4 = D;
            if (alpha_le_2(D)) fails_n4_a2++;
        }
    }
    cout << "Exhaustive n=4 (uniform w) MaxIS-2Step: fails_all=" << fails_n4_any
         << ", fails_alpha<=2=" << fails_n4_a2 << "\n";

    // 2. Check exhaustive oriented n=5 (59049) under uniform w AND random weights!
    int fails_n5_unif = 0, fails_n5_a2 = 0;
    Digraph ce5{};
    for (int code = 0; code < 59049; code++) {
        Digraph D{}; D.n = 5;
        int tmp = code;
        for (int u = 0; u < 5; u++)
            for (int v = u + 1; v < 5; v++) {
                int st = tmp % 3; tmp /= 3;
                if (st == 1) { D.adj[u] |= (1u << v); D.in_adj[v] |= (1u << u); }
                else if (st == 2) { D.adj[v] |= (1u << u); D.in_adj[u] |= (1u << v); }
            }
        vector<uint32_t> iss;
        enum_is(D, 31, 31, 0, iss);
        int best_sz = 0;
        for (uint32_t S : iss) best_sz = max(best_sz, __builtin_popcount(n1_mask(D, S)));
        bool ok = false;
        for (uint32_t S : iss) {
            if (__builtin_popcount(n1_mask(D, S)) == best_sz && has_unblocked_2step(D, S)) {
                ok = true; break;
            }
        }
        if (!ok) {
            fails_n5_unif++;
            ce5 = D;
            if (alpha_le_2(D)) fails_n5_a2++;
        }
    }
    cout << "Exhaustive ori n=5 (uniform w) MaxIS-2Step: fails_all=" << fails_n5_unif
         << ", fails_alpha<=2=" << fails_n5_a2 << "\n";
    if (fails_n5_unif > 0) {
        cout << "  CE ori n=5 adj=[";
        for (int u = 0; u < 5; u++) cout << ce5.adj[u] << (u + 1 < 5 ? "," : "");
        cout << "]\n";
    }

    // 3. Test with RANDOM WEIGHTS w on n=4..8 (alpha<=2 and general)!
    mt19937 rng(2026);
    int rand_fails_all = 0, rand_fails_a2 = 0, total_trials = 0;
    Digraph rce{};
    vector<int> rce_w;
    for (int n : {4, 5, 6, 7, 8}) {
        for (int t = 0; t < 2000; t++) {
            Digraph D{}; D.n = n;
            for (int u = 0; u < n; u++)
                for (int v = u + 1; v < n; v++) {
                    int c = rng() % 10;
                    if (c < 4) { D.adj[u] |= (1u << v); D.in_adj[v] |= (1u << u); }
                    else if (c < 8) { D.adj[v] |= (1u << u); D.in_adj[u] |= (1u << v); }
                    else if (c == 9) {
                        D.adj[u] |= (1u << v); D.in_adj[v] |= (1u << u);
                        D.adj[v] |= (1u << u); D.in_adj[u] |= (1u << v);
                    }
                }
            vector<int> w(n);
            for (int u = 0; u < n; u++) w[u] = (rng() % 20);
            if (accumulate(w.begin(), w.end(), 0) == 0) w[0] = 1;
            vector<uint32_t> iss;
            enum_is(D, (1u << n) - 1u, (1u << n) - 1u, 0, iss);
            int best_w = -1;
            for (uint32_t S : iss) {
                uint32_t n1 = n1_mask(D, S);
                int ws = 0;
                for (int u = 0; u < n; u++) if ((n1 >> u) & 1) ws += w[u];
                best_w = max(best_w, ws);
            }
            bool ok = false;
            for (uint32_t S : iss) {
                uint32_t n1 = n1_mask(D, S);
                int ws = 0;
                for (int u = 0; u < n; u++) if ((n1 >> u) & 1) ws += w[u];
                if (ws == best_w && has_unblocked_2step(D, S)) { ok = true; break; }
            }
            total_trials++;
            if (!ok) {
                rand_fails_all++;
                if (alpha_le_2(D)) {
                    rand_fails_a2++;
                    if (rce.n == 0) { rce = D; rce_w = w; }
                }
            }
        }
    }
    cout << "Random weighted n=4..8 (" << total_trials << " trials) MaxIS-2Step: "
         << "fails_all=" << rand_fails_all << ", fails_alpha<=2=" << rand_fails_a2 << "\n";
    if (rce.n > 0) {
        cout << "  alpha<=2 weighted CE (n=" << rce.n << ") adj=[";
        for (int u = 0; u < rce.n; u++) cout << rce.adj[u] << (u + 1 < rce.n ? "," : "");
        cout << "] w=[";
        for (int u = 0; u < rce.n; u++) cout << rce_w[u] << (u + 1 < rce.n ? "," : "");
        cout << "]\n";
    }
    return 0;
}
