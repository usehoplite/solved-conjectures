#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> adj;
};

static bool is_sc(const Digraph &D) {
    int n = D.n;
    uint32_t full = (1u << n) - 1;
    for (int s = 0; s < n; s++) {
        uint32_t vis = 1u << s, fr = vis;
        while (fr) {
            uint32_t nxt = 0, f = fr;
            while (f) { int u = __builtin_ctz(f); f &= f - 1; nxt |= D.adj[u]; }
            nxt &= ~vis; vis |= nxt; fr = nxt;
        }
        if (vis != full) return false;
    }
    return true;
}

// Get masks of ALL QKs of the form:
//   (a) {v} if v is a king of D
//   (b) {v, k} where k in N_Gbar(v) is a king of D[N_Gbar(v)] AND {v, k} is a QK of D
static vector<uint32_t> get_kp_qk_masks(const Digraph &D) {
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
        uint32_t r = c1[u], m = D.adj[u];
        while (m) { int v = __builtin_ctz(m); m &= m - 1; r |= D.adj[v]; }
        c2[u] = r;
    }
    vector<uint32_t> masks;
    for (int v = 0; v < n; v++) {
        uint32_t nb = nonadj[v];
        if (nb == 0) {
            if (c2[v] == full) masks.push_back(c1[v]);
        } else {
            uint32_t m = nb;
            while (m) {
                int k = __builtin_ctz(m); m &= m - 1;
                uint32_t k1 = (D.adj[k] & nb) | (1u << k);
                uint32_t k2 = k1, t = D.adj[k] & nb;
                while (t) { int x = __builtin_ctz(t); t &= t - 1; k2 |= (D.adj[x] & nb); }
                if (k2 == nb && (c2[v] | c2[k]) == full) {
                    masks.push_back(c1[v] | c1[k]);
                }
            }
        }
    }
    sort(masks.begin(), masks.end());
    masks.erase(unique(masks.begin(), masks.end()), masks.end());
    return masks;
}

static double solve_lp(int n, const vector<uint32_t> &masks) {
    int m = (int)masks.size();
    if (m == 0) return 0.0;
    vector<uint32_t> nd;
    for (int i = 0; i < m; i++) {
        bool dom = false;
        for (int j = 0; j < m; j++)
            if (i != j && (masks[i] & masks[j]) == masks[i]) { dom = true; break; }
        if (!dom) nd.push_back(masks[i]);
    }
    m = (int)nd.size();
    int cols = n + m;
    vector<vector<double>> tab(m + 1, vector<double>(cols + 1, 0.0));
    for (int i = 0; i < m; i++) {
        for (int j = 0; j < n; j++) tab[i][j] = ((nd[i] >> j) & 1) ? 1.0 : 0.0;
        tab[i][n + i] = 1.0; tab[i][cols] = 1.0;
    }
    for (int j = 0; j < n; j++) tab[m][j] = -1.0;
    vector<int> basis(m);
    for (int i = 0; i < m; i++) basis[i] = n + i;
    const double EPS = 1e-11;
    for (int iter = 0; iter < 5000; iter++) {
        int pcol = -1; double bestc = -EPS;
        for (int j = 0; j < cols; j++) if (tab[m][j] < bestc) { bestc = tab[m][j]; pcol = j; }
        if (pcol == -1) break;
        int prow = -1; double bestr = 1e100;
        for (int i = 0; i < m; i++) if (tab[i][pcol] > EPS) {
            double r = tab[i][cols] / tab[i][pcol];
            if (r < bestr - 1e-12 || (fabs(r - bestr) <= 1e-12 && basis[i] < basis[prow])) {
                bestr = r; prow = i;
            }
        }
        if (prow == -1) return 0.0;
        double pv = tab[prow][pcol];
        for (int j = 0; j <= cols; j++) tab[prow][j] /= pv;
        for (int i = 0; i <= m; i++) if (i != prow && fabs(tab[i][pcol]) > EPS) {
            double f = tab[i][pcol];
            for (int j = 0; j <= cols; j++) tab[i][j] -= f * tab[prow][j];
        }
        basis[prow] = pcol;
    }
    return 1.0 / tab[m][cols];
}

static vector<uint32_t> random_tf_graph(int n, mt19937_64 &rng, double dens) {
    vector<uint32_t> g(n, 0);
    vector<pair<int,int>> edges;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++) edges.push_back({i, j});
    shuffle(edges.begin(), edges.end(), rng);
    uniform_real_distribution<double> uni(0.0, 1.0);
    for (auto [u, v] : edges)
        if ((g[u] & g[v]) == 0 && uni(rng) <= dens) { g[u] |= (1u << v); g[v] |= (1u << u); }
    return g;
}

int main() {
    mt19937_64 rng(31415926ULL);
    cout << fixed << setprecision(6);
    for (int n = 6; n <= 12; n++) {
        double best = 2.0;
        Digraph bestD;
        for (int r = 0; r < 20; r++) {
            auto gbar = random_tf_graph(n, rng, (r % 2 == 0) ? 1.0 : 0.7);
            vector<pair<int,int>> arcs;
            Digraph cur{n, vector<uint32_t>(n, 0)};
            for (int u = 0; u < n; u++)
                for (int v = u + 1; v < n; v++) {
                    if ((gbar[u] >> v) & 1) continue;
                    arcs.push_back({u, v});
                    if (rng() & 1) cur.adj[u] |= (1u << v);
                    else cur.adj[v] |= (1u << u);
                }
            double cur_v = solve_lp(n, get_kp_qk_masks(cur));
            if (is_sc(cur) && cur_v < best) { best = cur_v; bestD = cur; }
            uniform_real_distribution<double> uni(0.0, 1.0);
            for (int s = 0; s < 500; s++) {
                auto [u, v] = arcs[rng() % arcs.size()];
                bool uv = (cur.adj[u] >> v) & 1;
                if (uv) { cur.adj[u] &= ~(1u << v); cur.adj[v] |= (1u << u); }
                else    { cur.adj[v] &= ~(1u << u); cur.adj[u] |= (1u << v); }
                double nv = solve_lp(n, get_kp_qk_masks(cur));
                bool sc = is_sc(cur);
                double temp = 0.05 * (1.0 - (double)s / 500) + 1e-4;
                double eff_n = nv + (sc ? 0.0 : 0.08);
                if (eff_n <= cur_v || uni(rng) < exp((cur_v - eff_n) / temp)) {
                    cur_v = nv;
                    if (sc && nv < best) { best = nv; bestD = cur; }
                } else {
                    if (uv) { cur.adj[v] &= ~(1u << u); cur.adj[u] |= (1u << v); }
                    else    { cur.adj[u] &= ~(1u << v); cur.adj[v] |= (1u << u); }
                }
            }
        }
        cout << "n=" << n << ": min_kp_qk_LP=" << best << " (target (n+1)/(2n)=" << (double)(n+1)/(2*n) << ") adj=[";
        for (int i = 0; i < n; i++) cout << bestD.adj[i] << (i+1<n?",":"");
        cout << "]\n";
    }
    return 0;
}
