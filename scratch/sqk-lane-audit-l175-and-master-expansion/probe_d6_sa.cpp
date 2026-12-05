#include <bits/stdc++.h>
using namespace std;

// Oriented digraph of order n (even), Delta^+ <= 6, delta^- >= 1, delta^+ >= 2.
// Objective: minimize total deficit of Thm2-Sharp (or Theorem 3.B) across all vertices y.
// Thm2-Sharp at y: |S_init(y)| - sum_{u in U(y)} |N^-(u) cap S_init(y)| / d^-(u) >= d^+(y) + 3.
// Thm 3.B at y:    |S_init(y)| - |U(y)| >= d^+(y) + 3.

struct State {
    int n;
    vector<uint64_t> out_mask, in_mask;
    vector<int> dout, din;
};

pair<double, double> evaluate(const State& st) {
    int n = st.n;
    double def_thm2s = 0.0;
    double def_3b = 0.0;
    for (int y = 0; y < n; ++y) {
        if (st.din[y] == 0) {
            def_thm2s += 100.0;
            def_3b += 100.0;
        }
        uint64_t Np = st.out_mask[y] | (1ULL << y);
        uint64_t S = 0;
        int cntS = 0;
        for (int s = 0; s < n; ++s) {
            if ((Np >> s) & 1ULL) continue;
            if (st.in_mask[s] != 0 && (st.in_mask[s] & ~Np) == 0) {
                S |= (1ULL << s);
                cntS++;
            }
        }
        uint64_t outS = 0;
        uint64_t tmp = S;
        while (tmp) {
            int s = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            outS |= st.out_mask[s];
        }
        uint64_t U = outS & ~(Np | S);
        int cntU = __builtin_popcountll(U);
        double fracU = 0.0;
        uint64_t tmpU = U;
        while (tmpU) {
            int u = __builtin_ctzll(tmpU);
            tmpU &= tmpU - 1;
            int hits = __builtin_popcountll(st.in_mask[u] & S);
            if (st.din[u] > 0) fracU += (double)hits / (double)st.din[u];
        }
        double rhs = st.dout[y] + 3.0;
        double d2s = rhs - (cntS - fracU);
        double d3b = rhs - (cntS - cntU);
        if (d2s > 0) def_thm2s += d2s;
        if (d3b > 0) def_3b += d3b;
    }
    return {def_thm2s, def_3b};
}

int main() {
    mt19937_64 rng(42);
    for (int n : {20, 24, 28, 32, 36, 40, 48}) {
        double best2s = 1e9, best3b = 1e9;
        for (int trial = 0; trial < 3; ++trial) {
            State st;
            st.n = n;
            st.out_mask.assign(n, 0);
            st.in_mask.assign(n, 0);
            st.dout.assign(n, 0);
            st.din.assign(n, 0);
            // Initialize random oriented digraph with dout in [2, 6]
            for (int u = 0; u < n; ++u) {
                int target = 2 + (rng() % 5);
                for (int tries = 0; tries < 50 && st.dout[u] < target; ++tries) {
                    int v = rng() % n;
                    if (u == v) continue;
                    if (((st.out_mask[u] >> v) & 1ULL) || ((st.out_mask[v] >> u) & 1ULL)) continue;
                    st.out_mask[u] |= (1ULL << v);
                    st.in_mask[v] |= (1ULL << u);
                    st.dout[u]++;
                    st.din[v]++;
                }
            }
            auto [cur2s, cur3b] = evaluate(st);
            best2s = min(best2s, cur2s);
            best3b = min(best3b, cur3b);
            int steps = 15000;
            for (int step = 0; step < steps; ++step) {
                double temp = 1.5 * pow(0.02, (double)step / steps);
                int u = rng() % n;
                int v = rng() % n;
                if (u == v) continue;
                bool has_uv = (st.out_mask[u] >> v) & 1ULL;
                bool has_vu = (st.out_mask[v] >> u) & 1ULL;
                // Move: toggle u->v if valid (oriented, dout<=6, din>=1)
                if (has_uv) {
                    if (st.dout[u] <= 2 || st.din[v] <= 1) continue;
                    st.out_mask[u] ^= (1ULL << v);
                    st.in_mask[v] ^= (1ULL << u);
                    st.dout[u]--; st.din[v]--;
                    auto [n2s, n3b] = evaluate(st);
                    double diff = n2s - cur2s;
                    if (diff <= 0 || uniform_real_distribution<double>(0, 1)(rng) < exp(-diff / temp)) {
                        cur2s = n2s; cur3b = n3b;
                        best2s = min(best2s, cur2s);
                        best3b = min(best3b, cur3b);
                    } else {
                        st.out_mask[u] ^= (1ULL << v);
                        st.in_mask[v] ^= (1ULL << u);
                        st.dout[u]++; st.din[v]++;
                    }
                } else if (!has_vu) {
                    if (st.dout[u] >= 6) continue;
                    st.out_mask[u] |= (1ULL << v);
                    st.in_mask[v] |= (1ULL << u);
                    st.dout[u]++; st.din[v]++;
                    auto [n2s, n3b] = evaluate(st);
                    double diff = n2s - cur2s;
                    if (diff <= 0 || uniform_real_distribution<double>(0, 1)(rng) < exp(-diff / temp)) {
                        cur2s = n2s; cur3b = n3b;
                        best2s = min(best2s, cur2s);
                        best3b = min(best3b, cur3b);
                    } else {
                        st.out_mask[u] ^= (1ULL << v);
                        st.in_mask[v] ^= (1ULL << u);
                        st.dout[u]--; st.din[v]--;
                    }
                }
            }
        }
        cout << "n=" << n << ": best_Thm2Sharp_def=" << fixed << setprecision(3) << best2s
             << ", best_3B_def=" << best3b << "\n";
    }
    return 0;
}
