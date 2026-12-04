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

static void enum_qks(const Digraph& D, vector<uint32_t>& out, int cap = 80000) {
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

static double approx_val_fsqk(int n, const vector<uint32_t>& qks, uint32_t submask, int iters = 300) {
    vector<int> verts;
    for (uint32_t m = submask; m; m &= m - 1) verts.push_back(__builtin_ctz(m));
    int k = verts.size();
    if (k == 0) return 0.0;
    for (uint32_t F : qks) if ((F & submask) == 0) return 0.0;

    vector<double> w(k, 1.0 / k);
    vector<double> hit(k, 0.0);
    double best_dual = 0.0;
    double eta = 0.25;
    for (int it = 0; it < iters; ++it) {
        double min_w = 1e9;
        uint32_t best_F = qks[0];
        for (uint32_t F : qks) {
            double s = 0.0;
            for (int i = 0; i < k; ++i) if ((F >> verts[i]) & 1) s += w[i];
            if (s < min_w) { min_w = s; best_F = F; }
        }
        if (min_w > best_dual) best_dual = min_w;
        double sum_w = 0.0;
        for (int i = 0; i < k; ++i) {
            if ((best_F >> verts[i]) & 1) {
                hit[i] += 1.0;
                w[i] *= exp(eta);
            }
            sum_w += w[i];
        }
        for (int i = 0; i < k; ++i) w[i] /= sum_w;
        if (it == 100) eta = 0.1;
        if (it == 200) eta = 0.04;
    }
    double primal = 0.0;
    for (int i = 0; i < k; ++i) primal = max(primal, hit[i] / iters);
    return 0.5 * (best_dual + primal);
}

static void print_graph(const string& tag, const Digraph& D, double val) {
    cout << "BEST [" << tag << "] n=" << D.n << " val~=" << fixed << setprecision(5) << val
         << " sf=" << D.is_source_free() << " indomF=" << D.is_indom_free()
         << " chi>=5=" << (!D.is_k_colorable(4)) << "\n  arcs=[";
    bool f = true;
    for (int u = 0; u < D.n; ++u)
        for (int v = 0; v < D.n; ++v)
            if ((D.adj[u] >> v) & 1) { if (!f) cout << ","; cout << "(" << u << "," << v << ")"; f = false; }
    cout << "]\n" << flush;
}

int main() {
    mt19937 rng(20261204);

    // Part A: Search 7,8,9-vertex tournaments T^+ maximizing val_FSQK(T^+)
    for (int m : {7, 8, 9}) {
        double best_v = 0.0;
        Digraph best_D;
        int trials = (m <= 8 ? 300 : 120);
        for (int t = 0; t < trials; ++t) {
            Digraph T(m);
            for (int u = 0; u < m; ++u)
                for (int v = u + 1; v < m; ++v)
                    if (rng() & 1) T.add_arc(u, v); else T.add_arc(v, u);
            auto eval_T = [&](const Digraph& tD) {
                Digraph D(2 * m);
                for (int u = 0; u < m; ++u) {
                    for (uint32_t mk = tD.adj[u]; mk; mk &= mk - 1) D.add_arc(u, __builtin_ctz(mk));
                    D.add_arc(u, m + u);
                }
                if (!D.is_source_free()) return 0.0;
                vector<uint32_t> qks;
                enum_qks(D, qks);
                uint32_t Qm = ((1u << m) - 1u) << m;
                return approx_val_fsqk(2 * m, qks, Qm, 200);
            };
            double cur = eval_T(T);
            for (int s = 0; s < 40; ++s) {
                int u = rng() % m, v = rng() % m;
                if (u == v) continue;
                Digraph T2 = T;
                if ((T2.adj[u] >> v) & 1) { T2.adj[u] &= ~(1u << v); T2.radj[v] &= ~(1u << u); T2.add_arc(v, u); }
                else { T2.adj[v] &= ~(1u << u); T2.radj[u] &= ~(1u << v); T2.add_arc(u, v); }
                double nxt = eval_T(T2);
                if (nxt >= cur || uniform_real_distribution<double>(0, 1)(rng) < exp((nxt - cur) / 0.01)) {
                    T = move(T2); cur = nxt;
                }
            }
            if (cur > best_v) {
                best_v = cur;
                best_D = T;
            }
        }
        cout << "BEST [T_" << m << "^+] val_Q~=" << fixed << setprecision(5) << best_v << "\n  T_arcs=[";
        bool f = true;
        for (int u = 0; u < m; ++u)
            for (int v = 0; v < m; ++v)
                if ((best_D.adj[u] >> v) & 1) { if (!f) cout << ","; cout << "(" << u << "," << v << ")"; f = false; }
        cout << "]\n" << flush;
    }

    // Part B: SA on general n=7..11 source-free, indom-free, chi>=5 digraphs maximizing val_FSQK(D)
    for (int n : {7, 8, 9, 10, 11}) {
        double best_v = 0.0;
        Digraph best_D;
        int trials = (n <= 9 ? 150 : 60);
        for (int t = 0; t < trials; ++t) {
            bool dig = (t % 2 == 1);
            Digraph D(n);
            for (int u = 0; u < 5; ++u)
                for (int v = u + 1; v < 5; ++v)
                    if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v) {
                    if (u < 5 && v < 5) continue;
                    double r = uniform_real_distribution<double>(0, 1)(rng);
                    if (dig) {
                        if (r < 0.25) D.add_arc(u, v);
                        if (uniform_real_distribution<double>(0, 1)(rng) < 0.25) D.add_arc(v, u);
                    } else {
                        if (r < 0.28) D.add_arc(u, v);
                        else if (r < 0.56) D.add_arc(v, u);
                    }
                }
            for (int v = 0; v < n; ++v)
                if (D.radj[v] == 0) { int u = (v + 1) % n; D.add_arc(u, v); }
            D.rebuild_radj();
            if (!D.is_source_free() || D.is_k_colorable(4)) continue;

            auto eval_D = [&](const Digraph& g) {
                vector<uint32_t> qks;
                enum_qks(g, qks, 25000);
                if (qks.empty()) return 0.0;
                return approx_val_fsqk(n, qks, (1u << n) - 1u, 150);
            };
            double cur = eval_D(D);
            for (int s = 0; s < 80; ++s) {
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
        if (best_D.n > 0) print_graph("sf+indomF+chi>=5", best_D, best_v);
    }

    return 0;
}
