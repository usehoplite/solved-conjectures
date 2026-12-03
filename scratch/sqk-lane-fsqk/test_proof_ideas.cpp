#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    uint32_t out[24];
    uint32_t in[24];
    Digraph(int n_ = 0) : n(n_) {
        for (int i = 0; i < 24; ++i) out[i] = in[i] = 0;
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_source_free() const {
        for (int v = 0; v < n; ++v) if (in[v] == 0) return false;
        return true;
    }
};

// Standard Chvatal-Lovasz algorithm with vertex ordering perm:
// Pick first surviving vertex u in perm, delete N^+[u], recurse on remainder R to get Q',
// then if Q' cap N^-(u) == empty, return Q' U {u}, else return Q'.
uint32_t chvatal_lovasz(const Digraph& D, const vector<int>& perm, uint32_t alive) {
    if (alive == 0) return 0;
    int u = -1;
    for (int v : perm) {
        if ((alive >> v) & 1u) { u = v; break; }
    }
    uint32_t next_alive = alive & ~((1u << u) | D.out[u]);
    uint32_t q_sub = chvatal_lovasz(D, perm, next_alive);
    if ((q_sub & D.in[u]) == 0) {
        return q_sub | (1u << u);
    }
    return q_sub;
}

// Exact average over all n! permutations for n <= 8 (or Monte Carlo for larger n)
double max_marginal_rocl(const Digraph& D, int mc_samples = 0) {
    int n = D.n;
    uint32_t all = (1u << n) - 1u;
    vector<double> cnt(n, 0.0);
    double total = 0.0;
    if (mc_samples == 0 && n <= 8) {
        vector<int> perm(n);
        iota(perm.begin(), perm.end(), 0);
        do {
            uint32_t q = chvatal_lovasz(D, perm, all);
            for (int v = 0; v < n; ++v) if ((q >> v) & 1u) cnt[v] += 1.0;
            total += 1.0;
        } while (next_permutation(perm.begin(), perm.end()));
    } else {
        mt19937_64 rng(12345);
        vector<int> perm(n);
        iota(perm.begin(), perm.end(), 0);
        for (int s = 0; s < mc_samples; ++s) {
            shuffle(perm.begin(), perm.end(), rng);
            uint32_t q = chvatal_lovasz(D, perm, all);
            for (int v = 0; v < n; ++v) if ((q >> v) & 1u) cnt[v] += 1.0;
            total += 1.0;
        }
    }
    double mx = 0.0;
    for (int v = 0; v < n; ++v) mx = max(mx, cnt[v] / total);
    return mx;
}

// Enumerate all kernels of induced subdigraph D[mask]
vector<uint32_t> get_kernels(const Digraph& D, uint32_t mask) {
    int n = D.n;
    vector<uint32_t> res;
    uint32_t adj[24];
    for (int u = 0; u < n; ++u) adj[u] = (1u << u) | D.out[u] | D.in[u];
    auto dfs = [&](auto&& self, uint32_t cur, uint32_t cov, uint32_t avail) -> void {
        if ((cov & mask) == mask) {
            res.push_back(cur);
            return;
        }
        uint32_t uncov = mask & ~cov;
        int v = __builtin_ctz(uncov);
        uint32_t cands = avail & ((1u << v) | D.in[v]);
        uint32_t cur_avail = avail;
        while (cands) {
            int u = __builtin_ctz(cands);
            cands &= cands - 1;
            cur_avail &= ~(1u << u);
            self(self, cur | (1u << u), cov | (1u << u) | D.out[u], cur_avail & ~adj[u]);
        }
    };
    dfs(dfs, 0, 0, mask);
    return res;
}

double solve_lp_val(int n, const vector<uint32_t>& sets) {
    int m = (int)sets.size();
    if (m == 0) return 1.0;
    int cols = m + n + 1;
    vector<double> T((n + 1) * cols, 0.0);
    auto at = [&](int r, int c) -> double& { return T[r * cols + c]; };
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < m; ++j) if ((sets[j] >> i) & 1u) at(i, j) = 1.0;
        at(i, m + i) = 1.0;
        at(i, cols - 1) = 1.0;
    }
    for (int j = 0; j < m; ++j) at(n, j) = -1.0;
    vector<int> basis(n);
    for (int i = 0; i < n; ++i) basis[i] = m + i;
    const double EPS = 1e-11;
    for (int iter = 0; iter < 50000; ++iter) {
        int enter = -1;
        for (int c = 0; c < m + n; ++c) if (at(n, c) < -EPS) { enter = c; break; }
        if (enter == -1) break;
        int leave = -1; double min_ratio = 1e100;
        for (int r = 0; r < n; ++r) {
            double a = at(r, enter);
            if (a > EPS) {
                double ratio = at(r, cols - 1) / a;
                if (ratio < min_ratio - 1e-12 ||
                    (fabs(ratio - min_ratio) <= 1e-12 && (leave == -1 || basis[r] < basis[leave]))) {
                    min_ratio = ratio; leave = r;
                }
            }
        }
        if (leave == -1) break;
        double inv_piv = 1.0 / at(leave, enter);
        for (int c = 0; c < cols; ++c) at(leave, c) *= inv_piv;
        for (int r = 0; r <= n; ++r) {
            if (r == leave) continue;
            double factor = at(r, enter);
            if (fabs(factor) > 1e-15)
                for (int c = 0; c < cols; ++c) at(r, c) -= factor * at(leave, c);
        }
        basis[leave] = enter;
    }
    double nu = at(n, cols - 1);
    return (nu > 1e-12) ? (1.0 / nu) : 1.0;
}

int main() {
    // 1. Test Random-Order Chvatal-Lovasz (ROCL) on small source-free digraphs
    cout << "=== Test 1: Random-Order Chvatal-Lovasz (ROCL) ===\n";
    {
        // x <-> y -> a -> b (4 vertices)
        Digraph D(4);
        D.add_arc(0, 1); D.add_arc(1, 0);
        D.add_arc(1, 2); D.add_arc(2, 3);
        cout << "  x<->y->a->b: max_marginal(ROCL) = " << fixed << setprecision(6) << max_marginal_rocl(D) << "\n";
    }
    {
        // Exhaustive n=4 source-free digraphs for ROCL
        double worst = 0.0;
        Digraph worst_D(4);
        int lim = (1 << 3) - 1;
        vector<vector<uint32_t>> in_masks(4, vector<uint32_t>(lim + 1, 0));
        for (int v = 0; v < 4; ++v)
            for (int m = 1; m <= lim; ++m) {
                uint32_t rm = 0; int bit = 0;
                for (int u = 0; u < 4; ++u) if (u != v) { if ((m >> bit) & 1) rm |= (1u << u); bit++; }
                in_masks[v][m] = rm;
            }
        int viol = 0;
        for (int a = 1; a <= lim; ++a)
        for (int b = 1; b <= lim; ++b)
        for (int c = 1; c <= lim; ++c)
        for (int d = 1; d <= lim; ++d) {
            Digraph D(4);
            int arr[4] = {a, b, c, d};
            for (int v = 0; v < 4; ++v) {
                uint32_t im = in_masks[v][arr[v]];
                for (int u = 0; u < 4; ++u) if ((im >> u) & 1) D.add_arc(u, v);
            }
            double mx = max_marginal_rocl(D);
            if (mx > 0.5 + 1e-9) viol++;
            if (mx > worst + 1e-9) { worst = mx; worst_D = D; }
        }
        cout << "  Exhaustive n=4 ROCL: worst=" << worst << " viol(>0.5)=" << viol << "\n";
        if (worst > 0.5 + 1e-9) {
            cout << "    worst n=4 arcs: ";
            for (int u = 0; u < 4; ++u) for (int v = 0; v < 4; ++v) if (worst_D.has_arc(u, v)) cout << u << "->" << v << " ";
            cout << "\n";
        }
    }

    // 2. Test 3-colorable kernel-of-(D - C_i) family on 10000 random source-free 3-colorable digraphs (n=6..12)
    cout << "\n=== Test 2: 3-colorable K(D - C_i) family ===\n";
    mt19937_64 rng(777);
    for (int n = 6; n <= 12; n += 2) {
        double worst = 0.0;
        int viol = 0, tested = 0;
        Digraph worst_D(n);
        for (int t = 0; t < 2000; ++t) {
            vector<int> col(n);
            for (int i = 0; i < n; ++i) col[i] = i % 3;
            Digraph D(n);
            for (int u = 0; u < n; ++u)
                for (int v = 0; v < n; ++v)
                    if (col[u] != col[v] && (rng() % 3 == 0)) D.add_arc(u, v);
            if (!D.is_source_free()) continue;
            tested++;
            uint32_t cmask[3] = {0, 0, 0};
            for (int i = 0; i < n; ++i) cmask[col[i]] |= (1u << i);
            uint32_t all = (1u << n) - 1u;
            vector<uint32_t> fam;
            for (int c = 0; c < 3; ++c) {
                auto ks = get_kernels(D, all ^ cmask[c]);
                for (uint32_t k : ks) fam.push_back(k);
            }
            sort(fam.begin(), fam.end());
            fam.erase(unique(fam.begin(), fam.end()), fam.end());
            double val = solve_lp_val(n, fam);
            if (val > 0.5 + 1e-7) viol++;
            if (val > worst + 1e-9) { worst = val; worst_D = D; }
        }
        cout << "  3-col n=" << n << ": tested=" << tested << " worst_val=" << fixed << setprecision(6) << worst
             << " viol(>0.5)=" << viol << "\n";
        if (worst > 0.5 + 1e-7) {
            cout << "    violating 3-col arcs (col[i]=i%3): ";
            for (int u = 0; u < n; ++u) for (int v = 0; v < n; ++v) if (worst_D.has_arc(u, v)) cout << u << "->" << v << " ";
            cout << "\n";
        }
    }
    return 0;
}
