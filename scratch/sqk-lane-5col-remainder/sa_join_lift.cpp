#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[20], in[20], adj[20], all;
    void init(int N) {
        n = N; all = (1u << n) - 1;
        for (int i = 0; i < n; ++i) out[i] = in[i] = adj[i] = 0;
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v); in[v] |= (1u << u);
        adj[u] |= (1u << v); adj[v] |= (1u << u);
    }
    void rem_arc(int u, int v) {
        out[u] &= ~(1u << v); in[v] &= ~(1u << u);
        if (!((out[u] >> v) & 1u) && !((out[v] >> u) & 1u)) {
            adj[u] &= ~(1u << v); adj[v] &= ~(1u << u);
        }
    }
    uint32_t N1(uint32_t S) const {
        uint32_t r = S, x = S;
        while (x) { int u = __builtin_ctz(x); r |= out[u]; x &= x - 1; }
        return r;
    }
    uint32_t N2(uint32_t S) const { return N1(N1(S)); }
    bool is_qk(uint32_t S) const { return N2(S) == all; }
    bool is_indep(uint32_t S) const {
        uint32_t x = S;
        while (x) { int u = __builtin_ctz(x); if (adj[u] & S) return false; x &= x - 1; }
        return true;
    }
    bool is_qk_in(uint32_t S, uint32_t M) const {
        if (!is_indep(S)) return false;
        uint32_t r1 = S, x = S;
        while (x) { int u = __builtin_ctz(x); r1 |= (out[u] & M); x &= x - 1; }
        uint32_t r2 = r1; x = r1;
        while (x) { int u = __builtin_ctz(x); r2 |= (out[u] & M); x &= x - 1; }
        return r2 == M;
    }
};

int main() {
    mt19937 rng(2026);
    for (int n1 : {4, 5, 6}) {
        for (int n2 : {4, 5, 6}) {
            int n = n1 + n2;
            uint32_t M1 = (1u << n1) - 1, M2 = ((1u << n) - 1) & ~M1;
            int found_p1 = 0, found_p2 = 0;
            for (int r = 0; r < 100 && (!found_p1 || !found_p2); ++r) {
                Digraph D; D.init(n);
                for (int i = 0; i < n1; ++i)
                    for (int j = i + 1; j < n1; ++j)
                        if (rng() % 2) { if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i); }
                for (int i = n1; i < n; ++i)
                    for (int j = i + 1; j < n; ++j)
                        if (rng() % 2) { if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i); }
                for (int i = 0; i < n1; ++i)
                    for (int j = n1; j < n; ++j)
                        if (rng() % 2) D.add_arc(i, j); else D.add_arc(j, i);

                auto eval = [&]() -> tuple<int, int, int> {
                    int q1 = 0, bad_p1 = 0, bad_p2 = 0;
                    for (uint32_t s = 1; s < (1u << n1); ++s)
                        if (D.is_indep(s) && D.is_qk(s)) q1++;
                    for (uint32_t s = 1; s < (1u << n2); ++s) {
                        uint32_t S = s << n1;
                        if (!D.is_indep(S)) continue;
                        if ((D.N2(S) & M2) == M2 && !D.is_qk(S)) {
                            bad_p2++;
                            if (D.is_qk_in(S, M2)) bad_p1++;
                        }
                    }
                    return {q1, bad_p1, bad_p2};
                };

                auto [q1, bp1, bp2] = eval();
                double curE = q1 * 10.0 - bp2 * 5.0 - bp1 * 15.0;
                uniform_real_distribution<double> U(0, 1);
                for (int step = 0; step < 600; ++step) {
                    if (q1 == 0 && bp2 > 0) {
                        found_p2++;
                        if (bp1 > 0) found_p1++;
                        if (found_p2 == 1) {
                            cout << "HIT n1=" << n1 << " n2=" << n2 << " bp1=" << bp1 << " bp2=" << bp2 << "\n";
                            for (int i = 0; i < n; ++i) {
                                cout << "  " << i << " -> ";
                                for (int j = 0; j < n; ++j) if ((D.out[i] >> j) & 1u) cout << j << " ";
                                cout << "\n";
                            }
                        }
                        break;
                    }
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    if (u > v) swap(u, v);
                    bool join_edge = (u < n1 && v >= n1);
                    bool uv = (D.out[u] >> v) & 1u, vu = (D.out[v] >> u) & 1u;
                    int old_st = (uv ? 1 : 0) | (vu ? 2 : 0);
                    int new_st;
                    if (join_edge) new_st = (old_st == 1) ? 2 : 1;
                    else new_st = (old_st + 1 + (rng() % 2)) % 3;
                    D.rem_arc(u, v); D.rem_arc(v, u);
                    if (new_st & 1) D.add_arc(u, v);
                    if (new_st & 2) D.add_arc(v, u);
                    auto [nq1, nbp1, nbp2] = eval();
                    double nxtE = nq1 * 10.0 - nbp2 * 5.0 - nbp1 * 15.0;
                    double T = 5.0 * pow(0.02, (double)step / 600.0);
                    if (nxtE <= curE || U(rng) < exp((curE - nxtE) / T)) {
                        q1 = nq1; bp1 = nbp1; bp2 = nbp2; curE = nxtE;
                    } else {
                        D.rem_arc(u, v); D.rem_arc(v, u);
                        if (old_st & 1) D.add_arc(u, v);
                        if (old_st & 2) D.add_arc(v, u);
                    }
                }
            }
            cout << "n1=" << n1 << " n2=" << n2 << " | found_P1_fail=" << found_p1 << " found_P2_fail=" << found_p2 << "\n" << flush;
        }
    }
    return 0;
}
