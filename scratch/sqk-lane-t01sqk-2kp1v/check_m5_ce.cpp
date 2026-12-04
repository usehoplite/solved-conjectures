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

int main() {
    mt19937_64 rng(912026ULL);
    int m = 5, lim = 2;
    int found = 0;
    for (int tr = 0; tr < 20000 && found < 5; tr++) {
        double p = 0.1 + 0.35 * (rng() % 100) / 100.0;
        bool ori = (tr % 2 == 0);
        Digraph D; D.init(m);
        vector<int> col(m);
        for (int i = 0; i < m; i++) col[i] = i % 4;
        for (int i = 0; i < m; i++) for (int j = i + 1; j < m; j++) {
            if (col[i] == col[j]) continue;
            if (ori) {
                double r = (rng() % 10000) / 10000.0;
                if (r < p) D.add_arc(i, j); else if (r < 2 * p) D.add_arc(j, i);
            } else {
                if ((rng() % 10000) / 10000.0 < p) D.add_arc(i, j);
                if ((rng() % 10000) / 10000.0 < p) D.add_arc(j, i);
            }
        }
        for (int i = 0; i < m; i++) if (D.in[i] == 0) {
            vector<int> cs;
            for (int u = 0; u < m; u++) if (u != i && col[u] != col[i]) cs.push_back(u);
            int u = cs[rng() % cs.size()];
            if (ori && D.has_arc(i, u)) D.rem_arc(i, u);
            D.add_arc(u, i);
        }
        if (!D.source_free()) continue;
        // Brute force ALL subsets of {0..4}
        bool has_t01 = false;
        vector<uint32_t> all_qks;
        for (uint32_t mask = 1; mask < (1u << m); mask++) {
            if (D.is_qk(mask)) {
                all_qks.push_back(mask);
                if (__builtin_popcount(mask) <= lim && ((D.cov1(mask) >> 0) & 1u)) has_t01 = true;
            }
        }
        if (!has_t01) {
            found++;
            cout << "=== BRUTE-FORCE VERIFIED T01-SQK CE #" << found << " (m=5, ori=" << ori << ") ===" << endl;
            for (int i = 0; i < m; i++) {
                cout << "  " << i << " ->";
                for (int j = 0; j < m; j++) if (D.has_arc(i, j)) cout << " " << j;
                cout << endl;
            }
            cout << "  ALL QKs:" << endl;
            for (uint32_t q : all_qks) {
                int dist0 = (q & 1) ? 0 : ((D.cov1(q) & 1) ? 1 : 2);
                cout << "    {";
                for (int i = 0; i < m; i++) if ((q >> i) & 1) cout << i << ",";
                cout << "} size=" << __builtin_popcount(q) << " dist(Q,0)=" << dist0 << endl;
            }
        }
    }
    cout << "Total found in 20k: " << found << endl;
    return 0;
}
