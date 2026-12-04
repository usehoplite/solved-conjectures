#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
    int d_out(int u) const { return __builtin_popcountll(out[u]); }
    int d_in(int u) const { return __builtin_popcountll(in[u]); }
};

// Test our 1-hop discharging rule on oriented sink-free Delta^-(D) <= 4 (and <= 5):
// Under Theorem U+ failure: |S(v)| >= d+(v) + |T(v)| + 2 for all v.
// Initial charge: Phi_0(v) = |A(v)| - d^-(v) - |T(v)| - 2.
//   sum_v Phi_0(v) >= 0.
// For Delta^- <= 4:
//   d^-(v) = 4 => Phi_0(v) <= -2 - |T(v)|
//   d^-(v) = 3 => Phi_0(v) <= -1 - |T(v)|
//   d^-(v) = 2 => Phi_0(v) <= -|T(v)| <= 0
//   d^-(v) = 1 => Phi_0(v) = d^-(u) - 3 - |T(v)| <= +1 - |T(v)|.
// Positive set P = {v in V_1 : d^-(u_v) = 4 and T(v) = empty}.
// Rule R: every x in V_3 U V_4 with p(x) = |N^-(x) cap P| >= 1 sends (d^-(x) - 2) / p(x) to each v in N^-(x) cap P.
// Check if EVERY v in P with Delta(v) >= 2 receives >= 1 (or > 1)!
int main() {
    mt19937_64 rng(12345);
    int found_pos_v = 0;
    double min_recv_pos_v = 1e9;
    int max_delta_v1 = -100;

    for (int trial = 0; trial < 300000; trial++) {
        int n = 10 + (trial % 15);
        Digraph D(n);
        for (int i = 0; i < n; i++) D.add_arc(i, (i + 1) % n);
        int extra = n + (rng() % (2 * n));
        for (int e = 0; e < extra; e++) {
            int u = rng() % n, v = rng() % n;
            if (u == v || D.has_arc(u, v) || D.has_arc(v, u) || D.d_in(v) >= 4) continue;
            D.add_arc(u, v);
        }
        vector<int> T_sz(n), S_sz(n);
        vector<bool> inP(n, false);
        for (int v = 0; v < n; v++) {
            uint64_t np = (1ULL << v) | D.out[v];
            uint64_t S = 0;
            for (int w = 0; w < n; w++) {
                if ((np >> w) & 1ULL) continue;
                if ((D.in[w] & ~np) == 0) S |= (1ULL << w);
            }
            uint64_t T = 0, tmp = S;
            while (tmp) {
                int s = __builtin_ctzll(tmp);
                tmp &= tmp - 1;
                T |= D.out[s];
            }
            T &= ~(np | S);
            S_sz[v] = __builtin_popcountll(S);
            T_sz[v] = __builtin_popcountll(T);
            if (D.d_in(v) == 1) {
                int u = __builtin_ctzll(D.in[v]);
                if (D.d_in(u) == 4 && T == 0) inP[v] = true;
            }
        }
        for (int v = 0; v < n; v++) {
            if (!inP[v]) continue;
            int gap = S_sz[v] - D.d_out(v) - T_sz[v];
            max_delta_v1 = max(max_delta_v1, gap);
            if (gap >= 2) {
                found_pos_v++;
                double recv = 0.0;
                uint64_t t = D.out[v];
                while (t) {
                    int x = __builtin_ctzll(t);
                    t &= t - 1;
                    int dinx = D.d_in(x);
                    if (dinx >= 3) {
                        int px = 0;
                        uint64_t tin = D.in[x];
                        while (tin) {
                            int w = __builtin_ctzll(tin);
                            tin &= tin - 1;
                            if (inP[w]) px++;
                        }
                        recv += (double)(dinx - 2) / (double)px;
                    }
                }
                min_recv_pos_v = min(min_recv_pos_v, recv);
            }
        }
    }
    cout << "Random 300k oriented sf Delta^-<=4: found_pos_v=" << found_pos_v
         << " max_gap_on_P=" << max_delta_v1
         << " min_recv_on_P(gap>=2)=" << min_recv_pos_v << "\n";
    return 0;
}
