#include <bits/stdc++.h>
using namespace std;

// Fast bitset-based evaluation for n <= 32
struct Digraph {
    int n;
    uint32_t out[32], in[32];
    Digraph(int n=0) : n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_sf_sinkfree() const {
        for (int i = 0; i < n; i++) if (!in[i] || !out[i]) return false;
        return true;
    }
    bool is_oriented() const {
        for (int i = 0; i < n; i++) if (out[i] & in[i]) return false;
        return true;
    }
    // Check if there is a 1-vertex QK
    bool has_1vk() const {
        uint32_t all = (1u << n) - 1;
        for (int v = 0; v < n; v++) {
            uint32_t cov = (1u << v) | out[v];
            uint32_t m = out[v];
            while (m) {
                int u = __builtin_ctz(m);
                m &= m - 1;
                cov |= out[u];
            }
            if (cov == all) return true;
        }
        return false;
    }
    // Compute S(r) and T(r) = N^+_{R_r}(S(r))
    pair<uint32_t, uint32_t> get_ST(int r) const {
        uint32_t all = (1u << n) - 1;
        uint32_t nr = (1u << r) | out[r];
        uint32_t R = all & ~nr;
        uint32_t S = 0;
        uint32_t m = R;
        while (m) {
            int s = __builtin_ctz(m);
            m &= m - 1;
            if ((in[s] & R) == 0) S |= (1u << s);
        }
        uint32_t T = 0;
        m = S;
        while (m) {
            int s = __builtin_ctz(m);
            m &= m - 1;
            T |= (out[s] & R);
        }
        return {S, T};
    }
};

// Mode:
// 0: |S(r)| >= d^+(r) + 1 (oriented)
// 1: |S(r)| - |T(r)| >= d^+(r) (digons allowed)
// 2: |S(r)| - |T(r)| >= d^+(r) + 1 (digons allowed)
// 3: |S(r)| - |T(r)| >= d^+(r) (oriented)
// 4: |S(r)| >= d^+(r) + 1 (oriented, no 1-vertex QK)
int energy(const Digraph& D, int mode) {
    int E = 0;
    for (int i = 0; i < D.n; i++) {
        if (!D.in[i]) E += 100;
        if (!D.out[i]) E += 100;
    }
    for (int r = 0; r < D.n; r++) {
        auto [S, T] = D.get_ST(r);
        int s = __builtin_popcount(S);
        int t = __builtin_popcount(T);
        int dp = __builtin_popcount(D.out[r]);
        int need = 0;
        if (mode == 0 || mode == 4) {
            need = max(0, (dp + 1) - s);
        } else if (mode == 1 || mode == 3) {
            need = max(0, dp - (s - t));
        } else if (mode == 2) {
            need = max(0, (dp + 1) - (s - t));
        }
        E += need;
    }
    if (mode == 4 && D.has_1vk()) E += 5;
    return E;
}

bool run_sa(int n, int mode, int restarts, int steps, uint64_t seed, Digraph& bestD, int& bestE) {
    mt19937_64 rng(seed);
    bool ori = (mode == 0 || mode == 3 || mode == 4);
    bestE = 1e9;
    for (int rep = 0; rep < restarts; rep++) {
        Digraph D(n);
        double p = (rep % 3 == 0) ? 0.15 : ((rep % 3 == 1) ? 0.25 : 0.35);
        for (int i = 0; i < n; i++) {
            for (int j = i + 1; j < n; j++) {
                if (ori) {
                    double r = uniform_real_distribution<double>(0,1)(rng);
                    if (r < p/2) D.add_arc(i, j);
                    else if (r < p) D.add_arc(j, i);
                } else {
                    if (uniform_real_distribution<double>(0,1)(rng) < p) D.add_arc(i, j);
                    if (uniform_real_distribution<double>(0,1)(rng) < p) D.add_arc(j, i);
                }
            }
        }
        // ensure cycle for sf/sinkfree start
        for (int i = 0; i < n; i++) {
            int j = (i + 1) % n;
            if (!D.has_arc(i, j) && !(ori && D.has_arc(j, i))) D.add_arc(i, j);
        }
        int curE = energy(D, mode);
        if (curE < bestE) { bestE = curE; bestD = D; }
        if (bestE == 0) return true;

        for (int st = 0; st < steps; st++) {
            double Ttemp = 1.5 * pow(0.01 / 1.5, (double)st / steps);
            int u = rng() % n, v = rng() % (n - 1);
            if (v >= u) v++;
            bool had_uv = D.has_arc(u, v);
            bool had_vu = D.has_arc(v, u);
            if (ori) {
                int choice = rng() % 3; // 0: none, 1: u->v, 2: v->u
                D.del_arc(u, v); D.del_arc(v, u);
                if (choice == 1) D.add_arc(u, v);
                else if (choice == 2) D.add_arc(v, u);
            } else {
                if (had_uv) D.del_arc(u, v);
                else D.add_arc(u, v);
            }
            int nxtE = energy(D, mode);
            int dE = nxtE - curE;
            if (dE <= 0 || uniform_real_distribution<double>(0,1)(rng) < exp(-dE / Ttemp)) {
                curE = nxtE;
                if (curE < bestE) { bestE = curE; bestD = D; }
                if (bestE == 0) return true;
            } else {
                D.del_arc(u, v); D.del_arc(v, u);
                if (had_uv) D.add_arc(u, v);
                if (had_vu) D.add_arc(v, u);
            }
        }
    }
    return bestE == 0;
}

int main() {
    const char* names[] = {
        "Mode 0: Oriented, |S(r)| >= d^+(r)+1",
        "Mode 1: Digons, |S(r)|-|T(r)| >= d^+(r)",
        "Mode 2: Digons, |S(r)|-|T(r)| >= d^+(r)+1",
        "Mode 3: Oriented, |S(r)|-|T(r)| >= d^+(r)",
        "Mode 4: Oriented, |S(r)| >= d^+(r)+1 & no 1-v QK"
    };
    for (int mode = 0; mode < 5; mode++) {
        cout << "=== " << names[mode] << " ===\n";
        for (int n : {6, 8, 10, 12, 14, 16, 18, 20, 22}) {
            Digraph bestD; int bestE;
            bool ok = run_sa(n, mode, 40, 25000, 1000 + mode * 100 + n, bestD, bestE);
            cout << "  n=" << setw(2) << n << ": bestE=" << bestE;
            if (ok) {
                int m = 0;
                for (int i = 0; i < n; i++) m += __builtin_popcount(bestD.out[i]);
                cout << " [FOUND! arcs=" << m << ", has_1vk=" << bestD.has_1vk() << "]";
            }
            cout << "\n";
        }
        cout << flush;
    }
    return 0;
}
