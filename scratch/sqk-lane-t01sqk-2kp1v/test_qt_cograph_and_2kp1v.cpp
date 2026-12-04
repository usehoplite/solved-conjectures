#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[24], in[24], all;
    void init(int n_) { n = n_; all = (1u << n) - 1u; for (int i = 0; i < n; i++) out[i] = in[i] = 0; }
    void add_arc(int u, int v) { if (u == v) return; out[u] |= (1u << v); in[v] |= (1u << u); }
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
    bool is_strong() const {
        for (int s = 0; s < n; s++) {
            uint32_t vis = 1u << s, q = 1u << s;
            while (q) {
                int u = __builtin_ctz(q); q &= q - 1;
                uint32_t nxt = out[u] & ~vis;
                vis |= nxt; q |= nxt;
            }
            if (vis != all) return false;
        }
        return true;
    }
};

// Test 1: Strong Semicomplete Non-Heavy King Lemma:
// For every strong semicomplete Phi of order k >= 2, and every r != j in V(Phi),
// does N^-[r] \ {j} ALWAYS contain a king of Phi?
void test_nonheavy_king() {
    cout << "=== 1. Strong Semicomplete Non-Heavy King Lemma ===" << endl;
    mt19937_64 rng(123456ULL);
    for (int k = 3; k <= 8; k++) {
        int checked = 0, fails = 0;
        int trials = (k <= 5 ? 5000 : 10000);
        for (int tr = 0; tr < trials; tr++) {
            Digraph D; D.init(k);
            bool ori = (tr % 2 == 0);
            for (int i = 0; i < k; i++) for (int j = i + 1; j < k; j++) {
                if (ori) {
                    if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                } else {
                    int m = rng() % 3;
                    if (m == 0) D.add_arc(i, j);
                    else if (m == 1) D.add_arc(j, i);
                    else { D.add_arc(i, j); D.add_arc(j, i); }
                }
            }
            if (!D.is_strong()) continue;
            checked++;
            uint32_t kings = 0;
            for (int u = 0; u < k; u++) if (D.cov2(1u << u) == D.all) kings |= (1u << u);
            for (int r = 0; r < k; r++) {
                for (int j = 0; j < k; j++) {
                    if (r == j) continue;
                    uint32_t S = ((1u << r) | D.in[r]) & ~(1u << j);
                    if ((S & kings) == 0) {
                        fails++;
                        if (fails == 1) {
                            cout << "  FAIL at k=" << k << " r=" << r << " j=" << j << " kings=" << kings << " S=" << S << endl;
                            for (int a = 0; a < k; a++) {
                                cout << "    " << a << " ->";
                                for (int b = 0; b < k; b++) if (D.has_arc(a, b)) cout << " " << b;
                                cout << endl;
                            }
                        }
                    }
                }
            }
        }
        cout << "k=" << k << ": checked=" << checked << " fails=" << fails << endl;
    }
}

int main() {
    test_nonheavy_king();
    return 0;
}
