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
    uint32_t cov2(uint32_t Q) const {
        uint32_t c1 = cov1(Q), c2 = c1, t = c1 & ~Q;
        while (t) { int u = __builtin_ctz(t); t &= t - 1; c2 |= out[u]; }
        return c2;
    }
    bool is_indep(uint32_t S) const {
        uint32_t t = S;
        while (t) { int u = __builtin_ctz(t); t &= t - 1; if (out[u] & S) return false; }
        return true;
    }
    bool is_qk(uint32_t Q) const { return is_indep(Q) && cov2(Q) == all; }
};

int is_outexp_bound(const Digraph& D, uint32_t I) {
    uint32_t R = D.all & ~D.cov1(I);
    uint32_t S = 0, t = R;
    while (t) { int u = __builtin_ctz(t); t &= t - 1; if ((D.in[u] & R) == 0) S |= (1u << u); }
    uint32_t T = (D.cov1(S) & R) & ~S;
    uint32_t IS_hit = 0; t = I;
    while (t) { int x = __builtin_ctz(t); t &= t - 1; if (D.in[x] & S) IS_hit |= (1u << x); }
    int num = D.n + __builtin_popcount(I) - 2 * __builtin_popcount(IS_hit)
              - __builtin_popcount(D.cov1(I) & ~I) + __builtin_popcount(S) - __builtin_popcount(T);
    return num >= 0 ? num / 2 : -1;
}

// Check if ANY single vertex w in N^-[r] closes D via is_outexp_bound
int best_single_in_bound(const Digraph& D, int r) {
    int best = is_outexp_bound(D, 1u << r);
    uint32_t tin = D.in[r];
    while (tin) {
        int w = __builtin_ctz(tin); tin &= tin - 1;
        best = min(best, is_outexp_bound(D, 1u << w));
    }
    return best;
}

// Check if ANY IS I hitting N^-[r] (of size <= 3) closes D via is_outexp_bound
int best_is_in_bound(const Digraph& D, int r) {
    int best = best_single_in_bound(D, r);
    uint32_t starters = (1u << r) | D.in[r];
    // size 2 IS hitting starters
    uint32_t ts = starters;
    while (ts) {
        int w = __builtin_ctz(ts); ts &= ts - 1;
        uint32_t nonadj = D.all & ~((1u << w) | D.out[w] | D.in[w]);
        uint32_t t2 = nonadj;
        while (t2) {
            int u = __builtin_ctz(t2); t2 &= t2 - 1;
            best = min(best, is_outexp_bound(D, (1u << w) | (1u << u)));
        }
    }
    return best;
}

// Also check: for a given 2-KP+1v digraph D = A1 U A2 U {r}, check if D - {r} has a QK Q of size <= n/2
// that ALREADY 2-dominates r, OR Q U {r} is a QK of size <= n/2!
bool check_dmr_lift(const Digraph& D, int r) {
    // Only for n <= 16: enumerate QKs of D - {r} of size <= (n-1)/2
    int n = D.n, lim = n / 2;
    uint32_t sub = D.all & ~(1u << r);
    // Check if D - {r} is source-free first? Even if not, we check any QK of D - {r} of size <= (n-1)/2
    // Actually let's check ALL QKs of D - {r} of size <= lim!
    for (uint32_t mask = 1; mask < (1u << n); mask++) {
        if (mask & (1u << r)) continue;
        int sz = __builtin_popcount(mask);
        if (sz > lim) continue;
        if (!D.is_indep(mask)) continue;
        uint32_t c2 = D.cov2(mask);
        if ((c2 & sub) != sub) continue;
        // mask is a QK of D - {r} of size <= lim!
        if ((c2 >> r) & 1u) return true; // ALREADY 2-dominates r!
        if (sz + 1 <= lim && ((D.out[r] | D.in[r]) & mask) == 0) return true; // mask U {r} is QK!
    }
    return false;
}

Digraph gen_4col_plus_1v(int n, double p, bool oriented, mt19937_64& rng) {
    while (true) {
        Digraph D; D.init(n);
        vector<int> col(n, -1);
        for (int i = 1; i < n; i++) col[i] = (i - 1) % 4;
        for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
            if (i > 0 && j > 0 && col[i] == col[j]) continue;
            if (oriented) {
                double r = (rng() % 10000) / 10000.0;
                if (r < p) D.add_arc(i, j); else if (r < 2 * p) D.add_arc(j, i);
            } else {
                if ((rng() % 10000) / 10000.0 < p) D.add_arc(i, j);
                if ((rng() % 10000) / 10000.0 < p) D.add_arc(j, i);
            }
        }
        for (int i = 0; i < n; i++) if (D.in[i] == 0) {
            vector<int> cs;
            for (int u = 0; u < n; u++) if (u != i && !(i > 0 && u > 0 && col[i] == col[u])) cs.push_back(u);
            int u = cs[rng() % cs.size()];
            if (oriented && D.has_arc(i, u)) D.rem_arc(i, u);
            D.add_arc(u, i);
        }
        if (D.source_free()) return D;
    }
}

int main() {
    mt19937_64 rng(912026ULL);
    cout << "=== SA Attack on best_single_in_bound(D, r) > floor(n/2) for 4-col+1v ===" << endl;
    for (int n : {9, 10, 11, 12}) {
        int lim = n / 2;
        int found_single_fail = 0, found_is2_fail = 0, found_dmr_fail = 0;
        for (int tr = 0; tr < 200; tr++) {
            bool ori = (tr % 2 == 0);
            Digraph D = gen_4col_plus_1v(n, 0.15, ori, rng);
            vector<int> col(n, -1);
            for (int i = 1; i < n; i++) col[i] = (i - 1) % 4;
            int cur = best_single_in_bound(D, 0);
            for (int step = 0; step < 600; step++) {
                int a = rng() % n, b = rng() % n;
                if (a == b || (a > 0 && b > 0 && col[a] == col[b])) continue;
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
                int nb = best_single_in_bound(D, 0);
                if (nb >= cur || (rng() % 100 < 5)) {
                    cur = nb;
                    if (cur > lim) break;
                } else {
                    if (had_ab) D.add_arc(a, b);
                    else { D.rem_arc(a, b); if (ori && had_ba) D.add_arc(b, a); }
                }
            }
            if (cur > lim) {
                found_single_fail++;
                int b2 = best_is_in_bound(D, 0);
                if (b2 > lim) found_is2_fail++;
                if (n <= 10 && !check_dmr_lift(D, 0)) found_dmr_fail++;
                if (found_single_fail == 1) {
                    cout << "  Sample single-in fail at n=" << n << " (ori=" << ori << "): best_single=" << cur
                         << " best_is2=" << b2 << " d^+(r)=" << __builtin_popcount(D.out[0])
                         << " d^-(r)=" << __builtin_popcount(D.in[0]) << endl;
                    for (int i = 0; i < n; i++) {
                        cout << "    " << i << " ->";
                        for (int j = 0; j < n; j++) if (D.has_arc(i, j)) cout << " " << j;
                        cout << endl;
                    }
                }
            }
        }
        cout << "n=" << n << " (lim=" << lim << "): single_in_fails=" << found_single_fail
             << "/200 is2_in_fails=" << found_is2_fail << "/200 dmr_lift_fails=" << found_dmr_fail << endl;
    }
    return 0;
}
