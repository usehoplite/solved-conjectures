#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    uint32_t nonadj(int v) const { return ((1u << n) - 1) & ~(out[v] | in[v] | (1u << v)); }
    bool is_alpha2() const {
        for (int v = 0; v < n; v++) {
            uint32_t m = nonadj(v);
            for (int u = 0; u < n; u++) if (m & (1u << u))
                if ((m & ~(1u << u)) & ~(out[u] | in[u])) return false;
        }
        return true;
    }
    bool has_indom() const {
        for (int w = 0; w < n; w++) for (int v = 0; v < n; v++)
            if ((out[w] & (1u << v)) && (in[w] & ~in[v]) == 0) return true;
        return false;
    }
    bool is_qk(uint32_t m) const {
        for (int u = 0; u < n; u++) if ((m & (1u << u)) && (out[u] & m)) return false;
        uint32_t d1 = m; for (int u = 0; u < n; u++) if (m & (1u << u)) d1 |= out[u];
        uint32_t d2 = d1; for (int u = 0; u < n; u++) if (d1 & (1u << u)) d2 |= out[u];
        return d2 == ((1u << n) - 1);
    }
    uint32_t nplus_closed(uint32_t m) const {
        uint32_t r = m; for (int u = 0; u < n; u++) if (m & (1u << u)) r |= out[u]; return r;
    }
    vector<uint32_t> f1m_alpha2() const {
        set<uint32_t> res;
        for (int v = 0; v < n; v++) {
            uint32_t mv = nonadj(v);
            if (mv == 0) { if (is_qk(1u << v)) res.insert(1u << v); }
            else {
                for (int u = 0; u < n; u++) if (mv & (1u << u)) {
                    uint32_t d1 = (1u << u) | (out[u] & mv);
                    uint32_t d2 = d1;
                    for (int x = 0; x < n; x++) if (d1 & (1u << x)) d2 |= (out[x] & mv);
                    if (d2 == mv && is_qk((1u << v) | (1u << u))) res.insert((1u << v) | (1u << u));
                }
            }
        }
        return vector<uint32_t>(res.begin(), res.end());
    }
};

int main() {
    // Build alpha(D)=2 digraphs where vertex 0 has M(0) = C_3 = {7,8,9}, W = {4,5,6} -> 0,
    // c_i -> w_i, and 0 -> {1,2,3}, and check if 0 is blocked from F1M(D)!
    mt19937 rng(808);
    int found_blocked = 0, blocked_indom_free = 0;
    for (int trial = 0; trial < 20000; trial++) {
        int n = 10;
        Digraph D(n);
        // 0 -> 1,2,3; 4,5,6 -> 0; 7->8->9->7; 7->4, 8->5, 9->6
        D.add_arc(0, 1); D.add_arc(0, 2); D.add_arc(0, 3);
        D.add_arc(4, 0); D.add_arc(5, 0); D.add_arc(6, 0);
        D.add_arc(7, 8); D.add_arc(8, 9); D.add_arc(9, 7);
        D.add_arc(7, 4); D.add_arc(8, 5); D.add_arc(9, 6);
        // Make {1,2,3,4,5,6,7,8,9} a tournament (so ONLY non-edges are between 0 and {7,8,9}, hence alpha(D)=2!)
        // Wait: to keep 4,5,6 out of N^{++}[0], orient {4,5,6} -> {1,2,3}!
        // To keep 7,8,9 from hitting wrong w_i, orient w_i -> c_j for j != i!
        for (int w = 4; w <= 6; w++) {
            for (int x = 1; x <= 3; x++) D.add_arc(w, x);
            for (int c = 7; c <= 9; c++) if (c - w != 3) D.add_arc(w, c);
        }
        // Random tournament on {1,2,3}, on {4,5,6}, and between {1,2,3} and {7,8,9}
        for (int i = 1; i <= 3; i++) for (int j = i + 1; j <= 3; j++)
            if (rng() % 2) D.add_arc(i, j); else D.add_arc(j, i);
        for (int i = 4; i <= 6; i++) for (int j = i + 1; j <= 6; j++)
            if (rng() % 2) D.add_arc(i, j); else D.add_arc(j, i);
        for (int x = 1; x <= 3; x++) for (int c = 7; c <= 9; c++)
            if (rng() % 2) D.add_arc(x, c); else D.add_arc(c, x);
        assert(D.is_alpha2());
        auto f1m = D.f1m_alpha2();
        bool has0 = false;
        for (uint32_t q : f1m) if (q & 1u) has0 = true;
        if (!has0) {
            found_blocked++;
            if (!D.has_indom()) blocked_indom_free++;
        }
    }
    cout << "alpha=2 blocked vertex 0: found_blocked=" << found_blocked << " indom_free=" << blocked_indom_free << "\n";
    return 0;
}
