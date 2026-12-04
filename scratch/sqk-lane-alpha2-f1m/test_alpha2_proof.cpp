#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    void rem(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    uint32_t nonadj(int v) const { return ((1u << n) - 1) & ~(out[v] | in[v] | (1u << v)); }
    bool is_alpha2() const {
        for (int v = 0; v < n; v++) {
            uint32_t m = nonadj(v);
            for (int u = 0; u < n; u++) if (m & (1u << u))
                if ((m & ~(1u << u)) & ~(out[u] | in[u])) return false;
        }
        return true;
    }
    int count_indom() const {
        int cnt = 0;
        for (int w = 0; w < n; w++) for (int v = 0; v < n; v++)
            if ((out[w] & (1u << v)) && (in[w] & ~in[v]) == 0) cnt++;
        return cnt;
    }
    bool is_qk(uint32_t m) const {
        for (int u = 0; u < n; u++) if ((m & (1u << u)) && (out[u] & m)) return false;
        uint32_t d1 = m; for (int u = 0; u < n; u++) if (m & (1u << u)) d1 |= out[u];
        uint32_t d2 = d1; for (int u = 0; u < n; u++) if (d1 & (1u << u)) d2 |= out[u];
        return d2 == ((1u << n) - 1);
    }
    int valid_lifts(int v) const {
        uint32_t mv = nonadj(v);
        if (mv == 0) return is_qk(1u << v) ? 1 : 0;
        int cnt = 0;
        for (int u = 0; u < n; u++) if (mv & (1u << u)) {
            uint32_t d1 = (1u << u) | (out[u] & mv);
            uint32_t d2 = d1;
            for (int x = 0; x < n; x++) if (d1 & (1u << x)) d2 |= (out[x] & mv);
            if (d2 == mv && is_qk((1u << v) | (1u << u))) cnt++;
        }
        return cnt;
    }
};

int main() {
    // Test: start from the 11-vertex alpha=2 graph with valid_lifts(0)=0, and SA to reach count_indom()==0!
    // Also test n = 11, 12, 13 with 0 as a sink (N^+(0)=empty) + W={1,2,3} + C={4,5,6} + extra tournament verts!
    mt19937 rng(31415);
    for (int n : {10, 11, 12, 13}) {
        bool found = false;
        for (int rep = 0; rep < 30 && !found; rep++) {
            Digraph D(n);
            // 0 is a sink: all of 1..n-4 beat 0; M(0) = {n-3, n-2, n-1} = C_3
            int c0 = n - 3, c1 = n - 2, c2 = n - 1;
            D.add(c0, c1); D.add(c1, c2); D.add(c2, c0);
            for (int i = 1; i < c0; i++) D.add(i, 0);
            // c0->1, c1->2, c2->3; 1->c1,c2; 2->c0,c2; 3->c0,c1; 1->2->3->1
            D.add(c0, 1); D.add(c1, 2); D.add(c2, 3);
            D.add(1, c1); D.add(1, c2); D.add(2, c0); D.add(2, c2); D.add(3, c0); D.add(3, c1);
            D.add(1, 2); D.add(2, 3); D.add(3, 1);
            // Random tournament on remaining pairs in 1..n-1
            for (int i = 1; i < n; i++) for (int j = i + 1; j < n; j++) {
                if ((D.out[i] & (1u << j)) || (D.out[j] & (1u << i))) continue;
                if (rng() % 2) D.add(i, j); else D.add(j, i);
            }
            int cur = D.count_indom() * 20 + D.valid_lifts(0) * 5;
            for (int step = 0; step < 3000; step++) {
                Digraph E = D;
                int u = 1 + rng() % (n - 1), v = 1 + rng() % (n - 1);
                if (u == v) continue;
                // Flip arc between u and v (keeps tournament on 1..n-1 => alpha(D)=2!)
                if (E.out[u] & (1u << v)) { E.rem(u, v); E.add(v, u); }
                else { E.rem(v, u); E.add(u, v); }
                int nv = E.count_indom() * 20 + E.valid_lifts(0) * 5;
                double T = 5.0 * (1.0 - (double)step / 3000.0) + 0.05;
                if (nv <= cur || uniform_real_distribution<double>(0, 1)(rng) < exp((cur - nv) / T)) {
                    D = E; cur = nv;
                }
                if (cur == 0) {
                    found = true;
                    cout << "FOUND in-domination-free alpha=2 with sink 0 having valid_lifts(0)=0 at n=" << n << "!\n";
                    // Check if 0 appears in ANY QK of D!
                    int qks_with_0 = 0, total_qks = 0;
                    for (int x = 0; x < n; x++) if (D.is_qk(1u << x)) total_qks++;
                    for (int x = 0; x < n; x++) {
                        uint32_t mx = D.nonadj(x);
                        for (int y = x + 1; y < n; y++) if ((mx & (1u << y)) && D.is_qk((1u<<x)|(1u<<y))) {
                            total_qks++;
                            if (x == 0) qks_with_0++;
                        }
                    }
                    cout << "  total_qks=" << total_qks << " qks_with_0=" << qks_with_0 << "\n";
                    break;
                }
            }
        }
        if (!found) cout << "n=" << n << ": NOT found.\n";
    }
    return 0;
}
