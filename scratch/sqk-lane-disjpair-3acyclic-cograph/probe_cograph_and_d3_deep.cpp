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

void gen_cograph_rec(int l, int r, bool want_join, vector<vector<int>>& adj, mt19937& rng) {
    int len = r - l;
    if (len <= 1) return;
    int mid = l + 1 + (rng() % (len - 1));
    if (want_join) {
        for (int u = l; u < mid; u++)
            for (int v = mid; v < r; v++)
                adj[u][v] = adj[v][u] = 1;
    }
    gen_cograph_rec(l, mid, !want_join, adj, rng);
    gen_cograph_rec(mid, r, !want_join, adj, rng);
}

int main() {
    mt19937 rng(1111);

    // 1. Check 2-Disjoint-QK N+-Cover on SC Delta^- <= 3 (n=4..12)
    cout << "=== TEST 1: Does 2-Disjoint-QK N+-Cover hold for SC Delta^- <= 3 (other than P_7)? ===\n";
    int d3_tested = 0, d3_has_2cover = 0, d3_no_2cover = 0;
    for (int trial = 0; trial < 10000; trial++) {
        int n = 4 + (trial % 9); // 4..12
        Digraph D(n);
        for (int i = 0; i < n; i++) D.add_arc(i, (i + 1) % n);
        bool digons = (trial % 2 == 0);
        for (int u = 0; u < n; u++) {
            for (int k = 0; k < 3; k++) {
                int v = rng() % n;
                if (v == u) continue;
                if (!digons && D.has_arc(v, u)) continue;
                if (__builtin_popcount(D.in[v]) < 3) D.add_arc(u, v);
            }
        }
        if (!D.is_sc()) continue;
        d3_tested++;
        auto qks = get_qks(D);
        int k = (int)qks.size();
        vector<uint32_t> cov(k);
        for (int i = 0; i < k; i++) cov[i] = D.closed_out(qks[i]);
        uint32_t all = (1u << n) - 1u;
        bool found = false;
        for (int i = 0; i < k && !found; i++)
            for (int j = i + 1; j < k; j++)
                if ((qks[i] & qks[j]) == 0 && (cov[i] | cov[j]) == all) { found = true; break; }
        if (found) d3_has_2cover++;
        else {
            d3_no_2cover++;
            if (d3_no_2cover <= 3) {
                cout << "  NO 2-Disj-QK N+-Cover in SC Delta^-<=3: n=" << n << " digons=" << digons << " |QKs|=" << k << "\n";
            }
        }
    }
    cout << "SC Delta^-<=3: tested=" << d3_tested << " has_2cover=" << d3_has_2cover << " no_2cover=" << d3_no_2cover << "\n";

    // 2. Check SC Cographs C = H_1 bowtie ... bowtie H_k:
    //    Inspect one_empty_nonindep cases!
    cout << "\n=== TEST 2: Inspect SC Cographs C = V1 bowtie V2 with Q2_C = empty and V1, V2 non-indep ===\n";
    int found_ex = 0;
    for (int trial = 0; trial < 5000 && found_ex < 3; trial++) {
        int n = 6 + (trial % 4); // 6..9
        int n1 = 3 + (rng() % (n - 5));
        vector<vector<int>> adj(n, vector<int>(n, 0));
        for (int u = 0; u < n1; u++)
            for (int v = n1; v < n; v++)
                adj[u][v] = adj[v][u] = 1;
        gen_cograph_rec(0, n1, false, adj, rng);
        gen_cograph_rec(n1, n, false, adj, rng);

        bool v1_ind = true, v2_ind = true;
        for (int u = 0; u < n1; u++) for (int v = u + 1; v < n1; v++) if (adj[u][v]) v1_ind = false;
        for (int u = n1; u < n; u++) for (int v = u + 1; v < n; v++) if (adj[u][v]) v2_ind = false;
        if (v1_ind || v2_ind) continue;

        Digraph D(n);
        for (int u = 0; u < n; u++)
            for (int v = u + 1; v < n; v++)
                if (adj[u][v]) {
                    if (rng() % 2) D.add_arc(u, v); else D.add_arc(v, u);
                }
        if (!D.is_sc()) continue;

        auto qks = get_qks(D);
        uint32_t m1 = (1u << n1) - 1u, m2 = ((1u << n) - 1u) ^ m1;
        int c1 = 0, c2 = 0;
        for (uint32_t Q : qks) {
            if ((Q & m2) == 0) c1++;
            else if ((Q & m1) == 0) c2++;
        }
        if (c1 == 0 || c2 == 0) {
            found_ex++;
            cout << "Example " << found_ex << ": n=" << n << " n1=" << n1 << " |Q1|=" << c1 << " |Q2|=" << c2 << "\n";
            cout << "  QKs: ";
            for (uint32_t Q : qks) {
                cout << "{";
                for (int i = 0; i < n; i++) if ((Q >> i) & 1u) cout << i << ",";
                cout << "} ";
            }
            cout << "\n";
            // Check if there is a QK covering all of V(C) (an out-kernel!)
            bool has_ok = false;
            for (uint32_t Q : qks) if (D.closed_out(Q) == ((1u << n) - 1u)) has_ok = true;
            cout << "  Has out-kernel in C: " << has_ok << "\n";
        }
    }
    return 0;
}
