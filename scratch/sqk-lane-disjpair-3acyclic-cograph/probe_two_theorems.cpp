#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <random>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    uint32_t out[20];
    uint32_t in[20];
    Digraph(int n_ = 0) : n(n_) {
        for (int i = 0; i < 20; i++) out[i] = in[i] = 0;
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    bool is_sc() const {
        if (n <= 1) return true;
        uint32_t vis = 1u, q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = out[u] & ~vis; vis |= nxt; q |= nxt; }
        if (vis != ((1u << n) - 1u)) return false;
        vis = 1u; q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = in[u] & ~vis; vis |= nxt; q |= nxt; }
        return vis == ((1u << n) - 1u);
    }
    uint32_t closed_out(uint32_t S) const {
        uint32_t res = S, tmp = S;
        while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; res |= out[u]; }
        return res;
    }
    bool is_qk(uint32_t Q) const {
        uint32_t tmp = Q, n1 = Q;
        while (tmp) {
            int u = __builtin_ctz(tmp); tmp &= tmp - 1;
            if (out[u] & Q) return false;
            n1 |= out[u];
        }
        uint32_t n2 = n1, d1 = n1 & ~Q;
        while (d1) { int u = __builtin_ctz(d1); d1 &= d1 - 1; n2 |= out[u]; }
        return n2 == ((1u << n) - 1u);
    }
};

void enum_qks_rec(const Digraph& D, int idx, uint32_t Q, uint32_t forbidden, vector<uint32_t>& qks) {
    if (idx == D.n) {
        if (Q != 0 && D.is_qk(Q)) qks.push_back(Q);
        return;
    }
    enum_qks_rec(D, idx + 1, Q, forbidden, qks);
    if (!((forbidden >> idx) & 1u)) {
        uint32_t nf = forbidden | D.out[idx] | D.in[idx] | (1u << idx);
        enum_qks_rec(D, idx + 1, Q | (1u << idx), nf, qks);
    }
}

vector<uint32_t> get_qks(const Digraph& D) {
    vector<uint32_t> qks;
    enum_qks_rec(D, 0, 0, 0, qks);
    return qks;
}

// Test 1: Does D = H U A with H source-free 2-acyclic and A acyclic (D source-free) ALWAYS have Two Disjoint QKs?
// And does it ALWAYS have a 2-Disjoint-QK N+-Cover?
int main() {
    mt19937 rng(20261204);
    cout << "=== TEST 1: D = H U A (H sf 2-acyclic, A acyclic, D sf) — Two Disjoint QKs & 2-Cover ===\n";
    int tested = 0, has_2disj = 0, has_2cover = 0, fail_2disj = 0, fail_2cover = 0;
    for (int trial = 0; trial < 10000; trial++) {
        int n = 5 + (trial % 7); // 5..11
        int nH = 3 + (rng() % (n - 3)); // nH >= 3, nA >= 1
        int n1 = 1 + (rng() % (nH - 1)); // H = A1 U A2 (2-acyclic)
        Digraph D(n);
        bool digons = (trial % 3 == 0);
        // Inside A1=[0, n1), A2=[n1, nH), A3=[nH, n): acyclic (only u -> v for u < v)
        double p = 0.25 + 0.45 * (double)(rng() % 100) / 100.0;
        for (int u = 0; u < n; u++) {
            for (int v = u + 1; v < n; v++) {
                int cu = (u < n1 ? 0 : (u < nH ? 1 : 2));
                int cv = (v < n1 ? 0 : (v < nH ? 1 : 2));
                if ((double)(rng() % 1000) / 1000.0 >= p) continue;
                if (cu == cv) {
                    D.add_arc(u, v);
                } else {
                    int r = rng() % (digons ? 3 : 2);
                    if (r == 0) D.add_arc(u, v);
                    else if (r == 1) D.add_arc(v, u);
                    else { D.add_arc(u, v); D.add_arc(v, u); }
                }
            }
        }
        // Check H is source-free AND D is source-free
        uint32_t mH = (1u << nH) - 1u;
        bool h_sf = true;
        for (int i = 0; i < nH; i++) if ((D.in[i] & mH) == 0) { h_sf = false; break; }
        if (!h_sf || !D.is_source_free()) continue;

        tested++;
        auto qks = get_qks(D);
        int k = (int)qks.size();
        vector<uint32_t> cov(k);
        for (int i = 0; i < k; i++) cov[i] = D.closed_out(qks[i]);
        uint32_t all = (1u << n) - 1u;
        bool f2d = false, f2c = false;
        for (int i = 0; i < k; i++) {
            for (int j = i + 1; j < k; j++) {
                if ((qks[i] & qks[j]) == 0) {
                    f2d = true;
                    if ((cov[i] | cov[j]) == all) f2c = true;
                }
            }
        }
        if (f2d) has_2disj++; else {
            fail_2disj++;
            if (fail_2disj <= 3) {
                cout << "  NO 2-DISJ-QK! n=" << n << " nH=" << nH << " SC=" << D.is_sc() << " |QKs|=" << k << "\n";
                cout << "  arcs: ";
                for (int u = 0; u < n; u++) for (int v = 0; v < n; v++) if (D.has_arc(u, v)) cout << "(" << u << "," << v << ") ";
                cout << "\n";
            }
        }
        if (f2c) has_2cover++; else fail_2cover++;
    }
    cout << "Tested=" << tested << " has_2disj=" << has_2disj << " (fail=" << fail_2disj
         << ") has_2cover=" << has_2cover << " (fail=" << fail_2cover << ")\n";
    return 0;
}
