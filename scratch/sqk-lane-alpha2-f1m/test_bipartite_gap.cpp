#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool has_source() const {
        for (int v = 0; v < n; v++) if (in[v] == 0) return true;
        return false;
    }
    bool has_indom() const {
        for (int w = 0; w < n; w++) {
            for (int v = 0; v < n; v++) if (out[w] & (1u << v)) {
                if ((in[w] & ~in[v]) == 0) return true;
            }
        }
        return false;
    }
    uint32_t nplus_closed(uint32_t mask) const {
        uint32_t res = mask;
        for (int u = 0; u < n; u++) if (mask & (1u << u)) res |= out[u];
        return res;
    }
    uint32_t npp_closed(uint32_t mask) const {
        uint32_t d1 = nplus_closed(mask);
        return nplus_closed(d1);
    }
    bool is_qk(uint32_t mask) const {
        for (int u = 0; u < n; u++) if (mask & (1u << u)) if (out[u] & mask) return false;
        return npp_closed(mask) == ((1u << n) - 1);
    }
};

int main() {
    mt19937 rng(123);
    int case2_found = 0;
    int covered_by_some_qk = 0;
    int covered_by_spec_qk = 0;
    int covered_by_B_repair = 0;
    int not_covered_by_any_qk = 0;

    // Search for source-free, in-domination-free Bipartite KP-Break digraphs in Case 2:
    // S = A U B, D[T] semicomplete, A_src != empty, T <= N^{++}[B], B not a QK (so A_src \ N^{++}[B] != empty)
    for (int trial = 0; trial < 100000; trial++) {
        int nA = 2 + rng() % 3;
        int nB = 2 + rng() % 3;
        int nT = 2 + rng() % 3;
        int n = nA + nB + nT;
        Digraph D(n);
        uint32_t A = ((1u << nA) - 1);
        uint32_t B = ((1u << nB) - 1) << nA;
        uint32_t S = A | B;
        uint32_t T = ((1u << nT) - 1) << (nA + nB);

        // Make vertex 0 a source in D[S]: no arcs from B to 0
        for (int a = 0; a < nA; a++) {
            for (int b = nA; b < nA + nB; b++) {
                if (a == 0) {
                    if (rng() % 2) D.add_arc(a, b);
                } else {
                    int r = rng() % 3;
                    if (r == 0) D.add_arc(a, b);
                    else if (r == 1) D.add_arc(b, a);
                }
            }
        }
        // Semicomplete on T
        for (int i = nA + nB; i < n; i++)
            for (int j = i + 1; j < n; j++) {
                int r = rng() % 5;
                if (r < 2) D.add_arc(i, j);
                else if (r < 4) D.add_arc(j, i);
                else { D.add_arc(i, j); D.add_arc(j, i); }
            }
        // Cross arcs between S and T
        for (int s = 0; s < nA + nB; s++)
            for (int t = nA + nB; t < n; t++) {
                int r = rng() % 4;
                if (r == 0) D.add_arc(s, t);
                else if (r == 1) D.add_arc(t, s);
            }

        if (D.has_source() || D.has_indom()) continue;
        uint32_t nppB = D.npp_closed(B);
        if ((nppB & T) != T) continue; // Only Case 2: T <= N^{++}[B]
        if (nppB == ((1u << n) - 1)) continue; // B is already a QK

        case2_found++;
        uint32_t covB = D.nplus_closed(B);
        bool has_any_sup = false;
        bool has_B_repair_sup = false;

        // Enumerate all QKs of D
        for (uint32_t mask = 1; mask < (1u << n); mask++) {
            if (!D.is_qk(mask)) continue;
            uint32_t cov = D.nplus_closed(mask);
            if ((cov & covB) == covB) {
                has_any_sup = true;
                if ((mask & T) == 0) has_B_repair_sup = true;
            }
        }
        if (has_any_sup) covered_by_some_qk++;
        else {
            not_covered_by_any_qk++;
            if (not_covered_by_any_qk <= 3) {
                cout << "Case 2 instance where NO QK has N^+[Q] >= N^+[B] (nA=" << nA << ", nB=" << nB << ", nT=" << nT << "):\n";
                cout << "  covB=" << bitset<12>(covB) << " missed=" << bitset<12>(((1u<<n)-1) & ~nppB) << "\n";
                for (int i = 0; i < n; i++) {
                    cout << "  " << i << (i < nA ? "(A)" : (i < nA+nB ? "(B)" : "(T)")) << " ->";
                    for (int j = 0; j < n; j++) if (D.out[i] & (1u << j)) cout << " " << j;
                    cout << "\n";
                }
            }
        }
        if (has_B_repair_sup) covered_by_B_repair++;
    }
    cout << "Case 2 found: " << case2_found << "\n";
    cout << "  covered_by_some_qk (N^+[Q] >= N^+[B]): " << covered_by_some_qk << "\n";
    cout << "  covered_by_S_only_qk: " << covered_by_B_repair << "\n";
    cout << "  NOT covered by any QK: " << not_covered_by_any_qk << "\n";
    return 0;
}
