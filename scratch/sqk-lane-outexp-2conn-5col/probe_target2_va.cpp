#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[20], in[20];
    Digraph(int n=0) : n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_sf() const {
        for (int i = 0; i < n; i++) if (!in[i]) return false;
        return true;
    }
};

bool has_good_qk(const Digraph& D, int v, int max_sz, int mode) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    uint32_t out2[20];
    for (int i = 0; i < n; i++) {
        uint32_t cov = (1u << i) | D.out[i];
        uint32_t m = D.out[i];
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            cov |= D.out[u];
        }
        out2[i] = cov;
    }
    function<bool(uint32_t, uint32_t, uint32_t, int)> dfs = [&](uint32_t Q, uint32_t forb, uint32_t cov, int sz) -> bool {
        if (cov == all) {
            if (mode == 0) return !((Q >> v) & 1u);
            if ((Q >> v) & 1u) return true;
            if (Q & D.in[v]) return true;
            return false;
        }
        if (sz == max_sz) return false;
        uint32_t uncov = all & ~cov;
        int best_u = -1, best_cnt = 1e9;
        uint32_t m = uncov;
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            int cnt = 0;
            for (int w = 0; w < n; w++) {
                if ((forb >> w) & 1u) continue;
                if (mode == 0 && w == v) continue;
                if ((out2[w] >> u) & 1u) cnt++;
            }
            if (cnt == 0) return false;
            if (cnt < best_cnt) { best_cnt = cnt; best_u = u; if (cnt == 1) break; }
        }
        for (int w = 0; w < n; w++) {
            if ((forb >> w) & 1u) continue;
            if (mode == 0 && w == v) continue;
            if ((out2[w] >> best_u) & 1u) {
                uint32_t nforb = forb | (1u << w) | D.out[w] | D.in[w];
                if (dfs(Q | (1u << w), nforb, cov | out2[w], sz + 1)) return true;
            }
        }
        return false;
    };
    return dfs(0, 0, 0, 0);
}

int min_avoid_qk(const Digraph& D, int v, int cap) {
    for (int sz = 1; sz <= cap; sz++) if (has_good_qk(D, v, sz, 0)) return sz;
    return cap + 1;
}
int min_t01_qk(const Digraph& D, int v, int cap) {
    for (int sz = 1; sz <= cap; sz++) if (has_good_qk(D, v, sz, 1)) return sz;
    return cap + 1;
}

int main() {
    cout << "=== Target 2 (FIXED sf check): Random + SA for Vertex-Avoidance SQK & Only-Type-2 ===\n";
    mt19937_64 rng(42);
    for (int n = 4; n <= 14; n++) {
        int lim = n / 2;
        int trials = (n <= 10) ? 5000 : 1500;
        int ce_avoid = 0, ce_t01 = 0;
        for (int t = 0; t < trials; t++) {
            Digraph D(n);
            double p = 0.15 + 0.55 * ((t % 5) / 4.0);
            bool ori = (t % 2 == 0);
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
            // Start with a Hamiltonian cycle if needed or repair until sf
            while (!D.is_sf()) {
                for (int i = 0; i < n; i++) {
                    if (!D.in[i]) {
                        int u = rng() % (n - 1);
                        if (u >= i) u++;
                        if (ori && D.has_arc(i, u)) D.del_arc(i, u);
                        D.add_arc(u, i);
                    }
                }
            }
            for (int v = 0; v < n; v++) {
                if (!has_good_qk(D, v, lim, 0)) {
                    ce_avoid++;
                    if (ce_avoid == 1) {
                        cout << "  [FOUND VA CE at n=" << n << ", v=" << v << "] Arcs: ";
                        for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (D.has_arc(i,j)) cout << i << "->" << j << " ";
                        cout << "\n";
                    }
                    break;
                }
            }
            for (int v = 0; v < n; v++) {
                if (!has_good_qk(D, v, lim, 1)) {
                    ce_t01++;
                    if (ce_t01 == 1) {
                        cout << "  [FOUND T2-ONLY CE at n=" << n << ", v=" << v << "] Arcs: ";
                        for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (D.has_arc(i,j)) cout << i << "->" << j << " ";
                        cout << "\n";
                    }
                    break;
                }
            }
        }
        cout << "  n=" << setw(2) << n << " (lim=" << lim << ", trials=" << trials
             << "): ce_avoid=" << ce_avoid << ", ce_t01=" << ce_t01 << "\n" << flush;
    }

    // Targeted SA for BOTH Vertex-Avoidance CE and T2-Only CE
    cout << "\n=== Targeted SA for T2-Only CE (min_t01 > floor(n/2)) ===\n";
    for (int n : {4, 5, 6, 7, 8, 9, 10, 11, 12}) {
        int lim = n / 2;
        bool found = false;
        Digraph witness;
        for (int rep = 0; rep < 30 && !found; rep++) {
            Digraph D(n);
            for (int i = 0; i < n; i++) D.add_arc(i, (i+1)%n);
            int cur = min_t01_qk(D, 0, lim + 1);
            for (int st = 0; st < 2000 && !found; st++) {
                if (cur > lim) { found = true; witness = D; break; }
                int u = rng() % n, v = rng() % (n - 1);
                if (v >= u) v++;
                bool had = D.has_arc(u, v);
                if (had) D.del_arc(u, v); else D.add_arc(u, v);
                if (!D.is_sf()) { if (had) D.add_arc(u, v); else D.del_arc(u, v); continue; }
                int nxt = min_t01_qk(D, 0, lim + 1);
                if (nxt >= cur || (rng() % 20 == 0)) cur = nxt;
                else { if (had) D.add_arc(u, v); else D.del_arc(u, v); }
            }
        }
        cout << "  n=" << setw(2) << n << " (lim=" << lim << "): " << (found ? "FOUND T2-ONLY CE!!" : "0 CEs") << "\n";
    }
    return 0;
}
