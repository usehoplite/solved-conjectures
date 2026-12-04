#include <algorithm>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    uint32_t out[16];
    uint32_t in[16];
    Digraph(int n_ = 0) : n(n_) {
        for (int i = 0; i < 16; i++) out[i] = in[i] = 0;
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
};

// Check if induced subdigraph on mask is acyclic
bool is_acyclic(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask;
    while (rem) {
        bool found = false;
        for (int v = 0; v < D.n; v++) {
            if (((rem >> v) & 1u) && (D.in[v] & rem) == 0) {
                rem &= ~(1u << v);
                found = true;
                break;
            }
        }
        if (!found) return false;
    }
    return true;
}

// Check if induced subdigraph on mask is 2-acyclic
bool is_2acyclic(const Digraph& D) {
    uint32_t all = (1u << D.n) - 1u;
    // Fix vertex 0 in A1
    for (uint32_t m = 1; m < (1u << (D.n - 1)); m++) {
        uint32_t A1 = (m << 1) | 1u; // wrong: bit 0 is 1
        A1 = 1u | (m << 1);
        if (A1 >= (1u << D.n)) continue;
        uint32_t A2 = all ^ A1;
        if (is_acyclic(D, A1) && is_acyclic(D, A2)) return true;
    }
    // Also check A1 = {0}
    if (is_acyclic(D, 1u) && is_acyclic(D, all ^ 1u)) return true;
    return false;
}

// Check if induced subdigraph on mask has an out-kernel
bool has_ok(const Digraph& D, uint32_t mask) {
    if (mask == 0) return true;
    // Enumerate independent sets inside mask
    int verts[16], k = 0;
    for (int i = 0; i < D.n; i++) if ((mask >> i) & 1u) verts[k++] = i;
    // Backtrack
    auto rec = [&](auto& self, int idx, uint32_t K, uint32_t cov, uint32_t forb) -> bool {
        if (cov == mask) return true;
        if (idx == k) return false;
        int v = verts[idx];
        if (!((forb >> v) & 1u)) {
            uint32_t nforb = forb | D.out[v] | D.in[v] | (1u << v);
            if (self(self, idx + 1, K | (1u << v), cov | (1u << v) | (D.out[v] & mask), nforb)) return true;
        }
        return self(self, idx + 1, K, cov, forb);
    };
    return rec(rec, 0, 0, 0, 0);
}

// Check if induced subdigraph on mask is OKP (every non-empty submask has an out-kernel)
bool is_okp(const Digraph& D, uint32_t mask) {
    for (uint32_t sub = mask; sub > 0; sub = (sub - 1) & mask) {
        if (!has_ok(D, sub)) return false;
    }
    return true;
}

bool is_2okp(const Digraph& D) {
    uint32_t all = (1u << D.n) - 1u;
    for (uint32_t m = 0; m < (1u << (D.n - 1)); m++) {
        uint32_t A1 = 1u | (m << 1);
        uint32_t A2 = all ^ A1;
        if (is_okp(D, A1) && is_okp(D, A2)) return true;
    }
    return false;
}

int main() {
    mt19937 rng(2026);
    cout << "=== Testing 2-acyclic and 2-OKP on dense SC Delta^- <= 3 (n=4..10) ===\n";
    for (int n = 4; n <= 10; n++) {
        int tested = 0, not_2acyc = 0, not_2okp = 0;
        for (int t = 0; t < (n <= 8 ? 1000 : 300); t++) {
            Digraph D(n);
            for (int i = 0; i < n; i++) D.add_arc(i, (i + 1) % n);
            bool digons = (t % 2 == 0);
            for (int v = 0; v < n; v++) {
                int tries = 0;
                while (__builtin_popcount(D.in[v]) < 3 && tries < 30) {
                    tries++;
                    int u = rng() % n;
                    if (u == v || D.has_arc(u, v)) continue;
                    if (!digons && D.has_arc(v, u)) continue;
                    D.add_arc(u, v);
                }
            }
            if (!D.is_sc()) continue;
            tested++;
            if (!is_2acyclic(D)) {
                not_2acyc++;
                if (!is_2okp(D)) {
                    not_2okp++;
                    if (not_2okp <= 2) {
                        cout << "  NOT 2-OKP SC Delta^-<=3: n=" << n << " digons=" << digons << " arcs: ";
                        for (int u = 0; u < n; u++)
                            for (int v = 0; v < n; v++)
                                if (D.has_arc(u, v)) cout << "(" << u << "," << v << ") ";
                        cout << "\n";
                    }
                }
            }
        }
        cout << "  n=" << n << " tested=" << tested << " not_2acyc=" << not_2acyc << " not_2okp=" << not_2okp << "\n";
    }
    return 0;
}
