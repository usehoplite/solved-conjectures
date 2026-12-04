#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[32], in[32];
    Digraph(int n_ = 0) : n(n_) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
    }
    void add_arc(int u, int v) {
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    int d_out(int u) const { return __builtin_popcount(out[u]); }
    int d_in(int u) const { return __builtin_popcount(in[u]); }
};

uint32_t closed_out(const Digraph& D, uint32_t mask) {
    uint32_t res = mask, m = mask;
    while (m) { int u = __builtin_ctz(m); m &= m - 1; res |= D.out[u]; }
    return res;
}

// Check if every non-sink v has S_v != empty (where S_v = {s not in N^+[v] : N^-(s) <= N^+(v)})
bool all_nonsinks_have_Sv(const Digraph& D) {
    uint32_t full = (1u << D.n) - 1;
    for (int v = 0; v < D.n; ++v) {
        if (D.out[v] == 0) continue; // sink
        uint32_t Npv = D.out[v];
        uint32_t J = full & ~(Npv | (1u << v));
        bool has_s = false;
        uint32_t m = J;
        while (m) {
            int s = __builtin_ctz(m);
            m &= m - 1;
            if ((D.in[s] & ~Npv) == 0) { has_s = true; break; }
        }
        if (!has_s) return false;
    }
    return true;
}

// Test how often a random source-free digraph has all_nonsinks_have_Sv,
// and specifically inspect the structure of digraphs with all_nonsinks_have_Sv!
int main() {
    cout << "=== PROBE: Universal S_v != empty property for Full Integral SQK Min-CE ===" << endl;
    mt19937 rng(139002);
    for (int n : {6, 8, 10, 12}) {
        for (double p : {0.2, 0.35, 0.5}) {
            int sf = 0, has_all_Sv = 0;
            int has_all_Sv_oriented = 0;
            for (int it = 0; it < 20000; ++it) {
                Digraph D(n);
                for (int i = 0; i < n; ++i)
                    for (int j = 0; j < n; ++j)
                        if (i != j && (rng() % 10000) < (int)(p * 10000))
                            D.add_arc(i, j);
                bool is_sf = true;
                for (int i = 0; i < n; ++i) if (D.in[i] == 0) { is_sf = false; break; }
                if (!is_sf) continue;
                sf++;
                if (all_nonsinks_have_Sv(D)) {
                    has_all_Sv++;
                    bool ori = true;
                    for (int i = 0; i < n; ++i) if (D.out[i] & D.in[i]) { ori = false; break; }
                    if (ori) has_all_Sv_oriented++;
                }
            }
            cout << "n=" << n << " p=" << p << " sf=" << sf
                 << " all_Sv=" << has_all_Sv
                 << " (oriented=" << has_all_Sv_oriented << ")" << endl;
        }
    }
    // Also test tournaments!
    cout << "\n=== Tournaments with all_nonsinks_have_Sv ===" << endl;
    for (int n : {5, 6, 7, 8, 9, 10}) {
        int sf = 0, has_all_Sv = 0;
        for (int it = 0; it < 50000; ++it) {
            Digraph D(n);
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
            bool is_sf = true;
            for (int i = 0; i < n; ++i) if (D.in[i] == 0) { is_sf = false; break; }
            if (!is_sf) continue;
            sf++;
            if (all_nonsinks_have_Sv(D)) has_all_Sv++;
        }
        cout << "Tournament n=" << n << " sf=" << sf << " all_Sv=" << has_all_Sv << endl;
    }
    return 0;
}
