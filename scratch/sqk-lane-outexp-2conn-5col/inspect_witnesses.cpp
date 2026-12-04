#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[32], in[32];
    Digraph(int n=0) : n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_sf() const { for (int i = 0; i < n; i++) if (!in[i]) return false; return true; }
    bool has_1vk() const {
        uint32_t all = (1u << n) - 1;
        for (int v = 0; v < n; v++) {
            uint32_t cov = (1u << v) | out[v], m = out[v];
            while (m) { int u = __builtin_ctz(m); m &= m - 1; cov |= out[u]; }
            if (cov == all) return true;
        }
        return false;
    }
    pair<uint32_t, uint32_t> get_ST(int r) const {
        uint32_t all = (1u << n) - 1;
        uint32_t nr = (1u << r) | out[r];
        uint32_t R = all & ~nr;
        uint32_t S = 0, m = R;
        while (m) { int s = __builtin_ctz(m); m &= m - 1; if ((in[s] & R) == 0) S |= (1u << s); }
        uint32_t T = 0; m = S;
        while (m) { int s = __builtin_ctz(m); m &= m - 1; T |= (out[s] & R); }
        return {S, T};
    }
    void print_arcs() const {
        for (int i = 0; i < n; i++) {
            cout << "  " << i << " -> {";
            bool first = true;
            for (int j = 0; j < n; j++) if (has_arc(i, j)) { if (!first) cout << ","; cout << j; first = false; }
            cout << "}";
            auto [S, T] = get_ST(i);
            cout << "  (d-=" << __builtin_popcount(in[i]) << ", d+=" << __builtin_popcount(out[i])
                 << ", |S|=" << __builtin_popcount(S) << ", |T|=" << __builtin_popcount(T) << ")\n";
        }
    }
};

bool has_t01_qk_exact(const Digraph& D, int v, int max_sz) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    uint32_t out2[20];
    for (int i = 0; i < n; i++) {
        uint32_t cov = (1u << i) | D.out[i], m = D.out[i];
        while (m) { int u = __builtin_ctz(m); m &= m - 1; cov |= D.out[u]; }
        out2[i] = cov;
    }
    function<bool(uint32_t, uint32_t, int)> dfs = [&](uint32_t forb, uint32_t cov, int sz) -> bool {
        if (cov == all) return true;
        if (sz == max_sz) return false;
        uint32_t uncov = all & ~cov;
        int best_u = -1, best_cnt = 1e9;
        uint32_t m = uncov;
        while (m) {
            int u = __builtin_ctz(m); m &= m - 1;
            int cnt = 0;
            for (int w = 0; w < n; w++) if (!((forb >> w) & 1u) && ((out2[w] >> u) & 1u)) cnt++;
            if (cnt == 0) return false;
            if (cnt < best_cnt) { best_cnt = cnt; best_u = u; if (cnt == 1) break; }
        }
        for (int w = 0; w < n; w++) {
            if (!((forb >> w) & 1u) && ((out2[w] >> best_u) & 1u)) {
                uint32_t nforb = forb | (1u << w) | D.out[w] | D.in[w];
                if (dfs(nforb, cov | out2[w], sz + 1)) return true;
            }
        }
        return false;
    };
    uint32_t seeds = (1u << v) | D.in[v];
    while (seeds) {
        int w = __builtin_ctz(seeds); seeds &= seeds - 1;
        uint32_t forb = (1u << w) | D.out[w] | D.in[w];
        if (dfs(forb, out2[w], 1)) return true;
    }
    return false;
}

bool has_avoid_qk_exact(const Digraph& D, int v, int max_sz) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    uint32_t out2[20];
    for (int i = 0; i < n; i++) {
        uint32_t cov = (1u << i) | D.out[i], m = D.out[i];
        while (m) { int u = __builtin_ctz(m); m &= m - 1; cov |= D.out[u]; }
        out2[i] = cov;
    }
    function<bool(uint32_t, uint32_t, int)> dfs = [&](uint32_t forb, uint32_t cov, int sz) -> bool {
        if (cov == all) return true;
        if (sz == max_sz) return false;
        uint32_t uncov = all & ~cov;
        int best_u = -1, best_cnt = 1e9;
        uint32_t m = uncov;
        while (m) {
            int u = __builtin_ctz(m); m &= m - 1;
            int cnt = 0;
            for (int w = 0; w < n; w++) if (!((forb >> w) & 1u) && ((out2[w] >> u) & 1u)) cnt++;
            if (cnt == 0) return false;
            if (cnt < best_cnt) { best_cnt = cnt; best_u = u; if (cnt == 1) break; }
        }
        for (int w = 0; w < n; w++) {
            if (!((forb >> w) & 1u) && ((out2[w] >> best_u) & 1u)) {
                uint32_t nforb = forb | (1u << w) | D.out[w] | D.in[w];
                if (dfs(nforb, cov | out2[w], sz + 1)) return true;
            }
        }
        return false;
    };
    return dfs(1u << v, 0, 0);
}

int main() {
    // 1. Find the n=7 VA CE (and check n=5, 6, 8 too!)
    mt19937_64 rng(12345);
    cout << "=== Finding Vertex-Avoidance CE at n=7 (and n=5,6,8) ===\n";
    for (int n : {5, 6, 7, 8}) {
        int lim = n / 2;
        int found = 0;
        for (int t = 0; t < 20000 && !found; t++) {
            Digraph D(n);
            double p = 0.15 + 0.55 * ((t % 5) / 4.0);
            bool ori = (t % 2 == 0);
            for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
                if (ori) {
                    double r = uniform_real_distribution<double>(0,1)(rng);
                    if (r < p/2) D.add_arc(i, j); else if (r < p) D.add_arc(j, i);
                } else {
                    if (uniform_real_distribution<double>(0,1)(rng) < p) D.add_arc(i, j);
                    if (uniform_real_distribution<double>(0,1)(rng) < p) D.add_arc(j, i);
                }
            }
            while (!D.is_sf()) {
                for (int i = 0; i < n; i++) if (!D.in[i]) {
                    int u = rng() % (n - 1); if (u >= i) u++;
                    if (ori && D.has_arc(i, u)) D.del_arc(i, u);
                    D.add_arc(u, i);
                }
            }
            for (int v = 0; v < n; v++) {
                if (!has_avoid_qk_exact(D, v, lim)) {
                    cout << "FOUND VA CE at n=" << n << ", v=" << v << " (ori=" << ori << "):\n";
                    D.print_arcs();
                    found = 1;
                    break;
                }
            }
        }
        if (!found) cout << "  n=" << n << ": 0 VA CEs in 20k random\n";
    }

    // 2. Targeted SA for T01 CE (EXACT) on n=5..12
    cout << "\n=== Targeted SA for T01 CE (EXACT, only-Type-2) n=5..12 ===\n";
    for (int n : {5, 6, 7, 8, 9, 10, 11, 12}) {
        int lim = n / 2;
        bool found = false;
        Digraph witness;
        for (int rep = 0; rep < 40 && !found; rep++) {
            Digraph D(n);
            for (int i = 0; i < n; i++) D.add_arc(i, (i+1)%n);
            auto score = [&](const Digraph& G) {
                for (int sz = 1; sz <= lim + 1; sz++) if (has_t01_qk_exact(G, 0, sz)) return sz;
                return lim + 2;
            };
            int cur = score(D);
            for (int st = 0; st < 2500 && !found; st++) {
                if (cur > lim) { found = true; witness = D; break; }
                int u = rng() % n, v = rng() % (n - 1); if (v >= u) v++;
                bool had = D.has_arc(u, v);
                if (had) D.del_arc(u, v); else D.add_arc(u, v);
                if (!D.is_sf()) { if (had) D.add_arc(u, v); else D.del_arc(u, v); continue; }
                int nxt = score(D);
                if (nxt >= cur || (rng() % 20 == 0)) cur = nxt;
                else { if (had) D.add_arc(u, v); else D.del_arc(u, v); }
            }
        }
        cout << "  n=" << setw(2) << n << " (lim=" << lim << "): " << (found ? "FOUND T01 CE!!" : "0 CEs") << "\n";
        if (found) witness.print_arcs();
    }

    // 3. Reconstruct and print n=12 digon witness for |S|-|T| >= d^+ + 1 AND n=14 oriented witness for |S| >= d^+ + 1
    cout << "\n=== Witness A: n=12 digons, |S|-|T| >= d^+ + 1 ===\n";
    {
        int n = 12;
        auto eval = [&](const Digraph& D) {
            int E = 0;
            for (int i = 0; i < n; i++) { if (!D.in[i]) E += 100; if (!D.out[i]) E += 100; }
            for (int r = 0; r < n; r++) {
                auto [S, T] = D.get_ST(r);
                E += max(0, __builtin_popcount(D.out[r]) + 1 - (__builtin_popcount(S) - __builtin_popcount(T)));
            }
            return E;
        };
        for (int rep = 0; rep < 60; rep++) {
            Digraph D(n);
            for (int i = 0; i < n; i++) D.add_arc(i, (i+1)%n);
            for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (i != j && (rng()%4 == 0)) D.add_arc(i, j);
            int curE = eval(D);
            for (int st = 0; st < 25000 && curE > 0; st++) {
                double Ttemp = 1.5 * pow(0.01 / 1.5, (double)st / 25000.0);
                int u = rng() % n, v = rng() % (n - 1); if (v >= u) v++;
                bool had = D.has_arc(u, v);
                if (had) D.del_arc(u, v); else D.add_arc(u, v);
                int nxtE = eval(D);
                if (nxtE <= curE || uniform_real_distribution<double>(0,1)(rng) < exp((curE - nxtE)/Ttemp)) curE = nxtE;
                else { if (had) D.add_arc(u, v); else D.del_arc(u, v); }
            }
            if (curE == 0) {
                cout << "Found n=12 digon witness (has_1vk=" << D.has_1vk() << "):\n";
                D.print_arcs();
                break;
            }
        }
    }
    return 0;
}
