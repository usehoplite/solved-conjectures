#include <algorithm>
#include <cassert>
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
    vector<uint32_t> adj, radj;
    Digraph(int n_ = 0) : n(n_), adj(n_, 0), radj(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        adj[u] |= (1u << v);
        radj[v] |= (1u << u);
    }
    void rebuild_radj() {
        radj.assign(n, 0);
        for (int u = 0; u < n; ++u)
            for (uint32_t m = adj[u]; m; m &= m - 1)
                radj[__builtin_ctz(m)] |= (1u << u);
    }
    bool is_source_free() const {
        for (int v = 0; v < n; ++v) if (radj[v] == 0) return false;
        return true;
    }
    bool is_indom_free() const {
        for (int u = 0; u < n; ++u)
            for (int v = 0; v < n; ++v)
                if (u != v && (radj[u] & ~radj[v]) == 0) return false;
        return true;
    }
    bool is_k_colorable(int k) const {
        vector<uint32_t> undir(n, 0);
        for (int u = 0; u < n; ++u) undir[u] = adj[u] | radj[u];
        vector<int> col(n, -1);
        auto dfs = [&](auto&& self, int idx) -> bool {
            if (idx == n) return true;
            uint32_t used = 0;
            for (uint32_t m = undir[idx]; m; m &= m - 1) {
                int v = __builtin_ctz(m);
                if (col[v] >= 0) used |= (1u << col[v]);
            }
            for (int c = 0; c < k; ++c) {
                if (!((used >> c) & 1)) {
                    col[idx] = c;
                    if (self(self, idx + 1)) return true;
                }
            }
            col[idx] = -1;
            return false;
        };
        return dfs(dfs, 0);
    }
};

static void enum_qks(const Digraph& D, vector<uint32_t>& out, int cap = 40000) {
    out.clear();
    int n = D.n;
    uint32_t all = (1u << n) - 1u;
    vector<uint32_t> undir(n, 0), in2(n, 0);
    for (int v = 0; v < n; ++v) {
        undir[v] = D.adj[v] | D.radj[v];
        uint32_t s = D.radj[v] | (1u << v);
        for (uint32_t m = D.radj[v]; m; m &= m - 1) s |= D.radj[__builtin_ctz(m)];
        in2[v] = s;
    }
    auto dom2 = [&](uint32_t mask) {
        uint32_t d1 = mask;
        for (uint32_t m = mask; m; m &= m - 1) d1 |= D.adj[__builtin_ctz(m)];
        uint32_t d2 = d1;
        for (uint32_t m = d1 & ~mask; m; m &= m - 1) d2 |= D.adj[__builtin_ctz(m)];
        return d2;
    };
    auto bt = [&](auto&& self, uint32_t cur, uint32_t avail) -> void {
        if ((int)out.size() >= cap) return;
        uint32_t uncov = all & ~dom2(cur);
        if (uncov == 0) {
            out.push_back(cur);
            for (uint32_t m = avail; m; m &= m - 1) {
                int v = __builtin_ctz(m);
                uint32_t hi = avail & ~((1u << (v + 1)) - 1u);
                self(self, cur | (1u << v), hi & ~undir[v]);
            }
            return;
        }
        int bv = -1, bc = 1e9;
        for (uint32_t m = uncov; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            int c = __builtin_popcount(in2[v] & avail);
            if (c == 0) return;
            if (c < bc) { bc = c; bv = v; if (c == 1) break; }
        }
        uint32_t cand = in2[bv] & avail;
        uint32_t rem = avail;
        for (uint32_t m = cand; m; m &= m - 1) {
            int u = __builtin_ctz(m);
            rem &= ~(1u << u);
            self(self, cur | (1u << u), rem & ~undir[u]);
        }
    };
    bt(bt, 0, all);
    sort(out.begin(), out.end());
    out.erase(unique(out.begin(), out.end()), out.end());
}

static double approx_val_fsqk(int n, const vector<uint32_t>& qks, int iters = 220) {
    vector<double> w(n, 1.0 / n), hit(n, 0.0);
    double best_dual = 0.0, eta = 0.25;
    for (int it = 0; it < iters; ++it) {
        double min_w = 1e9;
        uint32_t best_F = qks[0];
        for (uint32_t F : qks) {
            double s = 0.0;
            for (uint32_t m = F; m; m &= m - 1) s += w[__builtin_ctz(m)];
            if (s < min_w) { min_w = s; best_F = F; }
        }
        if (min_w > best_dual) best_dual = min_w;
        double sum_w = 0.0;
        for (int i = 0; i < n; ++i) {
            if ((best_F >> i) & 1) { hit[i] += 1.0; w[i] *= exp(eta); }
            sum_w += w[i];
        }
        for (int i = 0; i < n; ++i) w[i] /= sum_w;
        if (it == 90) eta = 0.1;
        if (it == 160) eta = 0.04;
    }
    double primal = 0.0;
    for (int i = 0; i < n; ++i) primal = max(primal, hit[i] / iters);
    return 0.5 * (best_dual + primal);
}

int main() {
    mt19937 rng(555123);
    // Search sf + indom-free + chi>=5 on n=9,10,11,12 by seeding with K_5 + IS Q where each q has 2 in-neighbors
    for (int n : {9, 10, 11, 12}) {
        double best_v = 0.0;
        Digraph best_D;
        int trials = (n <= 10 ? 250 : 120);
        for (int t = 0; t < trials; ++t) {
            bool dig = (t % 2 == 1);
            int k = 5 + (rng() % min(3, n - 6)); // clique/core size >= 5
            int qsz = n - k;
            Digraph D(n);
            // Core 0..k-1: random tournament (so chi >= k >= 5)
            for (int u = 0; u < k; ++u)
                for (int v = u + 1; v < k; ++v) {
                    if (dig && uniform_real_distribution<double>(0, 1)(rng) < 0.15) { D.add_arc(u, v); D.add_arc(v, u); }
                    else if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                }
            // Each q in k..n-1 gets 2 random in-neighbors from 0..k-1 (so not in-dominating core easily)
            for (int q = k; q < n; ++q) {
                int a = rng() % k, b = (a + 1 + rng() % (k - 1)) % k;
                D.add_arc(a, q); D.add_arc(b, q);
                // Also 1-2 random back-arcs q -> core
                int c = rng() % k;
                if (c != a && c != b) D.add_arc(q, c);
            }
            D.rebuild_radj();
            if (!D.is_source_free() || D.is_k_colorable(4)) continue;

            auto eval_D = [&](const Digraph& g) {
                vector<uint32_t> qks;
                enum_qks(g, qks, 25000);
                if (qks.empty()) return 0.0;
                double v = approx_val_fsqk(n, qks, 150);
                // Penalize in-domination pairs gently so SA moves into indom-free region
                int indom_cnt = 0;
                for (int u = 0; u < n; ++u)
                    for (int v2 = 0; v2 < n; ++v2)
                        if (u != v2 && (g.radj[u] & ~g.radj[v2]) == 0) indom_cnt++;
                return v - 0.03 * indom_cnt;
            };
            double cur = eval_D(D);
            for (int s = 0; s < 100; ++s) {
                Digraph D2 = D;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if ((D2.adj[u] >> v) & 1) { D2.adj[u] &= ~(1u << v); D2.radj[v] &= ~(1u << u); }
                else {
                    if (!dig && ((D2.adj[v] >> u) & 1)) { D2.adj[v] &= ~(1u << u); D2.radj[u] &= ~(1u << v); }
                    D2.add_arc(u, v);
                }
                if (!D2.is_source_free() || D2.is_k_colorable(4)) continue;
                double nxt = eval_D(D2);
                if (nxt >= cur || uniform_real_distribution<double>(0, 1)(rng) < exp((nxt - cur) / 0.012)) {
                    D = move(D2); cur = nxt;
                    if (D.is_indom_free() && cur > best_v) { best_v = cur; best_D = D; }
                }
            }
            if (D.is_indom_free() && cur > best_v) { best_v = cur; best_D = D; }
        }
        if (best_D.n > 0) {
            cout << "BEST [indomF+chi>=5] n=" << n << " val~=" << fixed << setprecision(5) << best_v << "\n  arcs=[";
            bool f = true;
            for (int u = 0; u < n; ++u)
                for (int v = 0; v < n; ++v)
                    if ((best_D.adj[u] >> v) & 1) { if (!f) cout << ","; cout << "(" << u << "," << v << ")"; f = false; }
            cout << "]\n" << flush;
        }
    }
    return 0;
}
