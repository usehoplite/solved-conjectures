#include <bits/stdc++.h>
using namespace std;

// Oriented digraph on n <= 20 vertices represented by out-bitmasks adj[u].
// alpha(D) <= 2 iff non-adjacency graph Gbar is triangle-free.

struct Digraph {
    int n;
    vector<uint32_t> adj;
};

static bool is_sc(const Digraph &D) {
    int n = D.n;
    uint32_t full = (1u << n) - 1;
    for (int s = 0; s < n; s++) {
        uint32_t vis = 1u << s;
        uint32_t frontier = vis;
        while (frontier) {
            uint32_t nxt = 0;
            uint32_t f = frontier;
            while (f) {
                int u = __builtin_ctz(f);
                f &= f - 1;
                nxt |= D.adj[u];
            }
            nxt &= ~vis;
            vis |= nxt;
            frontier = nxt;
        }
        if (vis != full) return false;
    }
    return true;
}

static bool is_alpha2(const Digraph &D) {
    int n = D.n;
    uint32_t full = (1u << n) - 1;
    vector<uint32_t> nonadj(n);
    for (int u = 0; u < n; u++) {
        uint32_t ad = D.adj[u];
        for (int v = 0; v < n; v++)
            if ((D.adj[v] >> u) & 1) ad |= (1u << v);
        nonadj[u] = full & ~(ad | (1u << u));
    }
    for (int u = 0; u < n; u++) {
        uint32_t nu = nonadj[u];
        uint32_t m = nu >> (u + 1);
        int base = u + 1;
        while (m) {
            int off = __builtin_ctz(m);
            m &= m - 1;
            int v = base + off;
            if (nu & nonadj[v]) return false;
        }
    }
    return true;
}

static vector<uint32_t> get_qk_cov_masks(const Digraph &D) {
    int n = D.n;
    uint32_t full = (1u << n) - 1;
    vector<uint32_t> c1(n), c2(n), nonadj(n);
    for (int u = 0; u < n; u++) {
        c1[u] = D.adj[u] | (1u << u);
        uint32_t ad = D.adj[u];
        for (int v = 0; v < n; v++)
            if ((D.adj[v] >> u) & 1) ad |= (1u << v);
        nonadj[u] = full & ~(ad | (1u << u));
    }
    for (int u = 0; u < n; u++) {
        uint32_t r = c1[u];
        uint32_t m = D.adj[u];
        while (m) {
            int v = __builtin_ctz(m);
            m &= m - 1;
            r |= D.adj[v];
        }
        c2[u] = r;
    }
    vector<uint32_t> masks;
    for (int u = 0; u < n; u++) {
        if (c2[u] == full) masks.push_back(c1[u]);
    }
    for (int u = 0; u < n; u++) {
        uint32_t m = nonadj[u] >> (u + 1);
        int base = u + 1;
        while (m) {
            int off = __builtin_ctz(m);
            m &= m - 1;
            int v = base + off;
            if ((c2[u] | c2[v]) == full) {
                masks.push_back(c1[u] | c1[v]);
            }
        }
    }
    // Deduplicate dominated masks? Keep unique masks
    sort(masks.begin(), masks.end());
    masks.erase(unique(masks.begin(), masks.end()), masks.end());
    return masks;
}

// Fast double-precision simplex for min_w max_Q w(N^+[Q])
// Solves: max sum_v z_v s.t. A z <= 1, z >= 0, returns 1 / opt.
static double solve_qk_cov_lp(int n, const vector<uint32_t> &masks, vector<double> *out_w = nullptr) {
    int m = (int)masks.size();
    if (m == 0) return 0.0;
    // Filter out masks strictly dominated by another mask (Wait: for max_Q w(N^+[Q]),
    // a mask M1 subset M2 is strictly dominated and can be removed!)
    vector<uint32_t> nd;
    nd.reserve(m);
    for (int i = 0; i < m; i++) {
        bool dom = false;
        for (int j = 0; j < m; j++) {
            if (i != j && (masks[i] & masks[j]) == masks[i]) {
                dom = true;
                break;
            }
        }
        if (!dom) nd.push_back(masks[i]);
    }
    m = (int)nd.size();
    int cols = n + m;
    vector<vector<double>> tab(m + 1, vector<double>(cols + 1, 0.0));
    for (int i = 0; i < m; i++) {
        for (int j = 0; j < n; j++)
            tab[i][j] = ((nd[i] >> j) & 1) ? 1.0 : 0.0;
        tab[i][n + i] = 1.0;
        tab[i][cols] = 1.0;
    }
    for (int j = 0; j < n; j++) tab[m][j] = -1.0;
    vector<int> basis(m);
    for (int i = 0; i < m; i++) basis[i] = n + i;

    const double EPS = 1e-11;
    for (int iter = 0; iter < 5000; iter++) {
        int pcol = -1;
        double bestc = -EPS;
        for (int j = 0; j < cols; j++) {
            if (tab[m][j] < bestc) {
                bestc = tab[m][j];
                pcol = j;
            }
        }
        if (pcol == -1) break;
        int prow = -1;
        double bestr = 1e100;
        for (int i = 0; i < m; i++) {
            if (tab[i][pcol] > EPS) {
                double r = tab[i][cols] / tab[i][pcol];
                if (r < bestr - 1e-12 || (fabs(r - bestr) <= 1e-12 && basis[i] < basis[prow])) {
                    bestr = r;
                    prow = i;
                }
            }
        }
        if (prow == -1) return 0.0;
        double pv = tab[prow][pcol];
        for (int j = 0; j <= cols; j++) tab[prow][j] /= pv;
        for (int i = 0; i <= m; i++) {
            if (i != prow && fabs(tab[i][pcol]) > EPS) {
                double f = tab[i][pcol];
                for (int j = 0; j <= cols; j++) tab[i][j] -= f * tab[prow][j];
            }
        }
        basis[prow] = pcol;
    }
    double opt = tab[m][cols];
    if (out_w) {
        out_w->assign(n, 0.0);
        for (int i = 0; i < m; i++)
            if (basis[i] < n) (*out_w)[basis[i]] = tab[i][cols] / opt;
    }
    return 1.0 / opt;
}

// Build a random maximal triangle-free graph Gbar on n vertices
static vector<uint32_t> random_tf_graph(int n, mt19937_64 &rng, double density_keep = 1.0) {
    vector<uint32_t> g(n, 0);
    vector<pair<int,int>> edges;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            edges.push_back({i, j});
    shuffle(edges.begin(), edges.end(), rng);
    uniform_real_distribution<double> uni(0.0, 1.0);
    for (auto [u, v] : edges) {
        if ((g[u] & g[v]) == 0 && uni(rng) <= density_keep) {
            g[u] |= (1u << v);
            g[v] |= (1u << u);
        }
    }
    return g;
}

// Standard named triangle-free graphs
static vector<uint32_t> petersen_graph() {
    vector<uint32_t> g(10, 0);
    auto add = [&](int u, int v) { g[u] |= (1u << v); g[v] |= (1u << u); };
    for (int i = 0; i < 5; i++) {
        add(i, (i + 1) % 5);
        add(i, 5 + i);
        add(5 + i, 5 + (i + 2) % 5);
    }
    return g;
}

static vector<uint32_t> grotzsch_graph() {
    vector<uint32_t> g(11, 0);
    auto add = [&](int u, int v) { g[u] |= (1u << v); g[v] |= (1u << u); };
    for (int i = 0; i < 5; i++) {
        add(i, (i + 1) % 5);
        add(5 + i, (i + 1) % 5);
        add(5 + i, (i + 4) % 5);
        add(10, 5 + i);
    }
    return g;
}

static vector<uint32_t> andrasfai_graph(int k) {
    // And(k) has 3k-1 vertices; u~v iff (u-v) mod (3k-1) in {k, k+1, ..., 2k-1}
    int n = 3 * k - 1;
    vector<uint32_t> g(n, 0);
    for (int u = 0; u < n; u++) {
        for (int d = k; d <= 2 * k - 1; d++) {
            int v = (u + d) % n;
            g[u] |= (1u << v);
        }
    }
    return g;
}

static vector<uint32_t> clebsch_graph() {
    // 16 vertices: Z_2^4, adjacent if Hamming weight in {1, 4} (Wait: folded 5-cube = Clebsch, 5-regular, triangle-free!)
    // Wait: Z_2^4 with weight 1 (4 edges) + weight 4 (complement, 1 edge) -> 5-regular, triangle-free!
    vector<uint32_t> g(16, 0);
    for (int u = 0; u < 16; u++) {
        for (int v = u + 1; v < 16; v++) {
            int w = __builtin_popcount(u ^ v);
            if (w == 1 || w == 4) {
                g[u] |= (1u << v);
                g[v] |= (1u << u);
            }
        }
    }
    return g;
}

static Digraph random_orientation(const vector<uint32_t> &gbar, mt19937_64 &rng) {
    int n = (int)gbar.size();
    Digraph D{n, vector<uint32_t>(n, 0)};
    for (int u = 0; u < n; u++) {
        for (int v = u + 1; v < n; v++) {
            if ((gbar[u] >> v) & 1) continue;
            if (rng() & 1) D.adj[u] |= (1u << v);
            else D.adj[v] |= (1u << u);
        }
    }
    return D;
}

// Simulated annealing minimizing QK half-coverage over orientations of fixed Gbar
static pair<double, Digraph> sa_minimize_gbar(const vector<uint32_t> &gbar, int steps, mt19937_64 &rng) {
    int n = (int)gbar.size();
    vector<pair<int,int>> arcs;
    for (int u = 0; u < n; u++)
        for (int v = u + 1; v < n; v++)
            if (!((gbar[u] >> v) & 1)) arcs.push_back({u, v});

    Digraph cur = random_orientation(gbar, rng);
    double cur_val = solve_qk_cov_lp(n, get_qk_cov_masks(cur));
    double best_val = 2.0;
    Digraph best_D = cur;
    if (is_sc(cur)) { best_val = cur_val; best_D = cur; }

    uniform_real_distribution<double> uni(0.0, 1.0);
    for (int step = 0; step < steps; step++) {
        auto [u, v] = arcs[rng() % arcs.size()];
        // flip arc u<->v
        bool uv = (cur.adj[u] >> v) & 1;
        if (uv) { cur.adj[u] &= ~(1u << v); cur.adj[v] |= (1u << u); }
        else    { cur.adj[v] &= ~(1u << u); cur.adj[u] |= (1u << v); }

        double nxt_val = solve_qk_cov_lp(n, get_qk_cov_masks(cur));
        bool sc = is_sc(cur);
        double temp = 0.05 * (1.0 - (double)step / steps) + 1e-4;
        double eff_cur = cur_val;
        double eff_nxt = nxt_val + (sc ? 0.0 : 0.05);
        if (eff_nxt <= eff_cur || uni(rng) < exp((eff_cur - eff_nxt) / temp)) {
            cur_val = nxt_val;
            if (sc && nxt_val < best_val) {
                best_val = nxt_val;
                best_D = cur;
            }
        } else {
            // revert
            if (uv) { cur.adj[v] &= ~(1u << u); cur.adj[u] |= (1u << v); }
            else    { cur.adj[u] &= ~(1u << v); cur.adj[v] |= (1u << u); }
        }
    }
    return {best_val, best_D};
}

int main() {
    mt19937_64 rng(20261205ULL);
    cout << fixed << setprecision(6);

    // 1. Named triangle-free Gbar families
    vector<pair<string, vector<uint32_t>>> named = {
        {"And(3)=MobiusLadder(8)", andrasfai_graph(3)},
        {"Petersen(10)", petersen_graph()},
        {"Grotzsch(11)", grotzsch_graph()},
        {"And(4)(11)", andrasfai_graph(4)},
        {"And(5)(14)", andrasfai_graph(5)},
        {"Clebsch(16)", clebsch_graph()},
    };
    for (auto &[name, gbar] : named) {
        int n = (int)gbar.size();
        double best = 2.0;
        Digraph bestD;
        int trials = (n <= 11) ? 12 : 6;
        int steps = (n <= 11) ? 800 : 400;
        for (int t = 0; t < trials; t++) {
            auto [v, D] = sa_minimize_gbar(gbar, steps, rng);
            if (v < best) { best = v; bestD = D; }
        }
        double target = (double)(n + 1) / (2 * n);
        cout << "[Named] " << name << " (n=" << n << "): min_cov=" << best
             << " vs (n+1)/(2n)=" << target << " (margin=" << (best - 0.5) << ")";
        if (best < target + 1e-6) {
            cout << " adj=[";
            for (int i = 0; i < n; i++) cout << bestD.adj[i] << (i + 1 < n ? "," : "");
            cout << "]";
        }
        cout << "\n";
    }

    // 2. Random triangle-free Gbar + SA for n = 6..13
    for (int n = 6; n <= 13; n++) {
        double best = 2.0;
        Digraph bestD;
        int restarts = (n <= 10) ? 25 : 12;
        int steps = (n <= 10) ? 600 : 350;
        for (int r = 0; r < restarts; r++) {
            double dens = (r % 3 == 0) ? 1.0 : ((r % 3 == 1) ? 0.7 : 0.4);
            auto gbar = random_tf_graph(n, rng, dens);
            auto [v, D] = sa_minimize_gbar(gbar, steps, rng);
            if (v < best) { best = v; bestD = D; }
        }
        double target = (double)(n + 1) / (2 * n);
        cout << "[RandTF] n=" << n << ": min_cov=" << best
             << " vs (n+1)/(2n)=" << target << " adj=[";
        for (int i = 0; i < n; i++) cout << bestD.adj[i] << (i + 1 < n ? "," : "");
        cout << "]\n";
    }
    return 0;
}
