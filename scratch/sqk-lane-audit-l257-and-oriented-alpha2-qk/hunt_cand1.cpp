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

// For a given D and weight vector w (sum=1), compute max_{v: kp(v,w) is QK} w(N^+[kp(v,w)])
// Also compute whether ANY kp(v,w) is a QK!
static double eval_cand1(const Digraph &D, const vector<double> &w, int *num_qk_kp = nullptr) {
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
    double best = 0.0;
    int cnt = 0;
    for (int v = 0; v < n; v++) {
        uint32_t nb = nonadj[v];
        uint32_t cov1, cov2;
        if (nb == 0) {
            cov1 = c1[v]; cov2 = c2[v];
        } else {
            // weighted king k of D[nb]
            int best_k = -1;
            double best_w = -1.0;
            int best_deg = -1;
            uint32_t m = nb;
            while (m) {
                int u = __builtin_ctz(m); m &= m - 1;
                uint32_t ucov = (D.adj[u] & nb) | (1u << u);
                double uw = 0.0;
                uint32_t t = ucov;
                while (t) { int x = __builtin_ctz(t); t &= t - 1; uw += w[x]; }
                int udeg = __builtin_popcount(ucov);
                if (uw > best_w + 1e-12 || (fabs(uw - best_w) <= 1e-12 && udeg > best_deg)) {
                    best_w = uw; best_deg = udeg; best_k = u;
                }
            }
            cov1 = c1[v] | c1[best_k];
            cov2 = c2[v] | c2[best_k];
        }
        if (cov2 == full) {
            cnt++;
            double cw = 0.0;
            uint32_t t = cov1;
            while (t) { int x = __builtin_ctz(t); t &= t - 1; cw += w[x]; }
            if (cw > best) best = cw;
        }
    }
    if (num_qk_kp) *num_qk_kp = cnt;
    return best;
}

// Also check: ALL pairs {v, k} where k is ANY king of N_Gbar(v) (unweighted LP!)
// If min_w max_{v, k king of nb(v), {v,k} QK} w(N^+[v,k]) >= 1/2, then we can check exact LP!
static vector<uint32_t> get_all_kp_qk_masks(const Digraph &D) {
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

static vector<uint32_t> random_tf_graph(int n, mt19937_64 &rng, double dens) {
    vector<uint32_t> g(n, 0);
    vector<pair<int,int>> edges;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++) edges.push_back({i, j});
    shuffle(edges.begin(), edges.end(), rng);
    uniform_real_distribution<double> uni(0.0, 1.0);
    for (auto [u, v] : edges) {
        if ((g[u] & g[v]) == 0 && uni(rng) <= dens) {
            g[u] |= (1u << v); g[v] |= (1u << u);
        }
    }
    return g;
}

int main() {
    mt19937_64 rng(777777ULL);
    double global_min = 1.0;
    int zero_kp_qks = 0;
    int total_sc = 0;
    Digraph worstD;
    vector<double> worstW;

    // Test 20,000 random oriented SC alpha<=2 digraphs on n=6..14 with 5 adversarial weights each
    for (int iter = 0; iter < 20000; iter++) {
        int n = 6 + (iter % 9); // 6..14
        double dens = (iter % 3 == 0) ? 1.0 : ((iter % 3 == 1) ? 0.8 : 0.5);
        auto gbar = random_tf_graph(n, rng, dens);
        Digraph D{n, vector<uint32_t>(n, 0)};
        for (int u = 0; u < n; u++)
            for (int v = u + 1; v < n; v++) {
                if ((gbar[u] >> v) & 1) continue;
                if (rng() & 1) D.adj[u] |= (1u << v);
                else D.adj[v] |= (1u << u);
            }
        if (!is_sc(D)) continue;
        total_sc++;

        auto all_kp = get_all_kp_qk_masks(D);
        if (all_kp.empty()) {
            zero_kp_qks++;
            cout << "ZERO KP QKS! n=" << n << " adj=[";
            for (int i = 0; i < n; i++) cout << D.adj[i] << (i+1<n?",":"");
            cout << "]\n";
            continue;
        }

        // Test 5 weights: uniform, 3 sparse, 1 exponential
        for (int wt = 0; wt < 5; wt++) {
            vector<double> w(n, 0.0);
            if (wt == 0) {
                fill(w.begin(), w.end(), 1.0 / n);
            } else if (wt <= 3) {
                int k = 2 + (rng() % min(5, n - 1));
                double s = 0.0;
                for (int j = 0; j < k; j++) {
                    int v = rng() % n;
                    double val = 1.0 + (rng() % 100);
                    w[v] += val; s += val;
                }
                for (double &x : w) x /= s;
            } else {
                double s = 0.0;
                for (int i = 0; i < n; i++) {
                    w[i] = pow(2.0, (int)(rng() % 8));
                    s += w[i];
                }
                for (double &x : w) x /= s;
            }
            int cnt = 0;
            double val = eval_cand1(D, w, &cnt);
            if (val < global_min) {
                global_min = val;
                worstD = D;
                worstW = w;
            }
        }
    }
    cout << fixed << setprecision(6);
    cout << "Tested " << total_sc << " oriented SC alpha<=2 digraphs (x5 weights = " << total_sc * 5 << " instances)\n";
    cout << "zero_kp_qks = " << zero_kp_qks << "\n";
    cout << "global_min cand1 = " << global_min << " (n=" << worstD.n << ")\n";
    cout << "worstD adj=[";
    for (int i = 0; i < worstD.n; i++) cout << worstD.adj[i] << (i+1<worstD.n?",":"");
    cout << "]\nworstW=[";
    for (int i = 0; i < worstD.n; i++) cout << worstW[i] << (i+1<worstD.n?",":"");
    cout << "]\n";
    return 0;
}
