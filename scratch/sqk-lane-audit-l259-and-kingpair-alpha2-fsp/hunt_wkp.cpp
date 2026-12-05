#include <bits/stdc++.h>
using namespace std;

static bool is_sc(const vector<uint32_t>& adj, int n) {
    uint32_t full = (1u << n) - 1u;
    for (int s = 0; s < n; ++s) {
        uint32_t seen = 1u << s, frontier = 1u << s;
        while (frontier) {
            uint32_t next = 0;
            while (frontier) {
                int u = __builtin_ctz(frontier);
                frontier &= frontier - 1;
                next |= adj[u];
            }
            frontier = next & ~seen;
            seen |= frontier;
        }
        if (seen != full) return false;
    }
    return true;
}

static bool is_alpha_le_2(const vector<uint32_t>& adj, int n) {
    uint32_t full = (1u << n) - 1u;
    vector<uint32_t> gbar(n, 0);
    for (int i = 0; i < n; ++i) {
        uint32_t sym = adj[i];
        for (int j = 0; j < n; ++j) if ((adj[j] >> i) & 1u) sym |= (1u << j);
        gbar[i] = (full ^ sym) & ~(1u << i);
    }
    for (int i = 0; i < n; ++i) {
        uint32_t m = gbar[i];
        while (m) {
            int j = __builtin_ctz(m);
            m &= m - 1;
            if (j > i && (gbar[i] & gbar[j])) return false;
        }
    }
    return true;
}

static double eval_wkp(const vector<uint32_t>& adj, const vector<double>& w, int n, bool only_supp = false) {
    uint32_t full = (1u << n) - 1u;
    vector<uint32_t> gbar(n, 0), n1(n, 0), n2(n, 0);
    for (int i = 0; i < n; ++i) {
        n1[i] = (1u << i) | adj[i];
        uint32_t m2 = n1[i], t = adj[i];
        while (t) { int u = __builtin_ctz(t); t &= t - 1; m2 |= adj[u]; }
        n2[i] = m2;
        uint32_t sym = adj[i];
        for (int j = 0; j < n; ++j) if ((adj[j] >> i) & 1u) sym |= (1u << j);
        gbar[i] = (full ^ sym) & ~(1u << i);
    }
    auto cov = [&](uint32_t mask) {
        double s = 0.0;
        while (mask) { int u = __builtin_ctz(mask); mask &= mask - 1; s += w[u]; }
        return s;
    };
    double best = -1.0;
    for (int x = 0; x < n; ++x) {
        if (only_supp && w[x] <= 1e-12) continue;
        if (n2[x] == full) best = max(best, cov(n1[x]));
        uint32_t gb = gbar[x];
        if (gb) {
            int kx = -1;
            double best_k = -1.0;
            int best_deg = -1;
            uint32_t t = gb;
            while (t) {
                int k = __builtin_ctz(t);
                t &= t - 1;
                uint32_t m1 = (1u << k) | (adj[k] & gb);
                double c = cov(m1);
                int deg = __builtin_popcount(m1);
                if (c > best_k + 1e-12 || (fabs(c - best_k) <= 1e-12 && deg > best_deg)) {
                    best_k = c; best_deg = deg; kx = k;
                }
            }
            if (kx != -1 && (n2[x] | n2[kx]) == full) {
                best = max(best, cov(n1[x] | n1[kx]));
            }
        }
    }
    return best;
}

int main() {
    mt19937_64 rng(987654321ULL);
    double gmin = 1.0, gmin_supp = 1.0;
    vector<uint32_t> bad_adj;
    vector<double> bad_w;
    int bad_n = 0;

    for (int n : {7, 8, 9, 10, 11, 12}) {
        double min_n = 1.0, min_supp_n = 1.0;
        for (int r = 0; r < 60; ++r) {
            vector<uint32_t> adj(n, 0);
            if (r % 2 == 0) {
                int n1 = 2 + (rng() % (n - 3));
                double pmiss = (r % 4 == 0) ? 1.0 : 0.7;
                for (int i = 0; i < n; ++i) for (int j = i + 1; j < n; ++j) {
                    bool same = (i < n1 && j < n1) || (i >= n1 && j >= n1);
                    if (same || (double)(rng() % 1000) / 1000.0 >= pmiss) {
                        if (rng() & 1) adj[i] |= (1u << j); else adj[j] |= (1u << i);
                    }
                }
            } else {
                vector<uint32_t> gbar(n, 0);
                vector<pair<int,int>> edges;
                for (int i = 0; i < n; ++i) for (int j = i + 1; j < n; ++j) edges.push_back({i, j});
                shuffle(edges.begin(), edges.end(), rng);
                for (auto [u, v] : edges) {
                    if ((rng() % 100) < 70 && (gbar[u] & gbar[v]) == 0) {
                        gbar[u] |= (1u << v); gbar[v] |= (1u << u);
                    }
                }
                for (int i = 0; i < n; ++i) for (int j = i + 1; j < n; ++j) {
                    if (!((gbar[i] >> j) & 1u)) {
                        if (rng() & 1) adj[i] |= (1u << j); else adj[j] |= (1u << i);
                    }
                }
            }
            if (!is_sc(adj, n)) continue;
            vector<double> w(n, 0.0);
            double s = 0;
            for (int i = 0; i < n; ++i) { w[i] = (rng() % 3 == 0) ? 0.0 : (double)(1 + rng() % 10); s += w[i]; }
            if (s == 0) { w[0] = 1.0; s = 1.0; }
            for (int i = 0; i < n; ++i) w[i] /= s;

            double cur = eval_wkp(adj, w, n, false);
            double cur_s = eval_wkp(adj, w, n, true);
            min_n = min(min_n, cur);
            min_supp_n = min(min_supp_n, cur_s);
            if (cur < gmin) { gmin = cur; bad_adj = adj; bad_w = w; bad_n = n; }

            for (int st = 0; st < 1500; ++st) {
                if (rng() % 2 == 0) {
                    // Mutate graph
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    int state = (((adj[u] >> v) & 1u) ? 1 : (((adj[v] >> u) & 1u) ? 2 : 0));
                    int nstate = (state + 1 + (rng() & 1)) % 3;
                    uint32_t old_u = adj[u], old_v = adj[v];
                    adj[u] &= ~(1u << v); adj[v] &= ~(1u << u);
                    if (nstate == 1) adj[u] |= (1u << v);
                    else if (nstate == 2) adj[v] |= (1u << u);
                    if ((nstate == 0 && !is_alpha_le_2(adj, n)) || !is_sc(adj, n)) {
                        adj[u] = old_u; adj[v] = old_v; continue;
                    }
                    double nxt = eval_wkp(adj, w, n, false);
                    double nxt_s = eval_wkp(adj, w, n, true);
                    min_n = min(min_n, nxt);
                    min_supp_n = min(min_supp_n, nxt_s);
                    if (nxt < gmin) { gmin = nxt; bad_adj = adj; bad_w = w; bad_n = n; }
                    double temp = 0.03 * (1.0 - (double)st / 1500.0) + 0.001;
                    if (nxt <= cur || exp((cur - nxt) / temp) > (double)(rng() % 10000) / 10000.0) {
                        cur = nxt;
                    } else {
                        adj[u] = old_u; adj[v] = old_v;
                    }
                } else {
                    // Mutate weights
                    vector<double> nw = w;
                    int i = rng() % n;
                    if (rng() % 4 == 0) nw[i] = 0.0;
                    else nw[i] = max(0.0, nw[i] + ((double)(rng() % 2001) / 1000.0 - 1.0) * 0.2);
                    double ns = 0; for (double x : nw) ns += x;
                    if (ns <= 1e-9) continue;
                    for (double& x : nw) x /= ns;
                    double nxt = eval_wkp(adj, nw, n, false);
                    double nxt_s = eval_wkp(adj, nw, n, true);
                    min_n = min(min_n, nxt);
                    min_supp_n = min(min_supp_n, nxt_s);
                    if (nxt < gmin) { gmin = nxt; bad_adj = adj; bad_w = nw; bad_n = n; }
                    double temp = 0.03 * (1.0 - (double)st / 1500.0) + 0.001;
                    if (nxt <= cur || exp((cur - nxt) / temp) > (double)(rng() % 10000) / 10000.0) {
                        cur = nxt; w = nw;
                    }
                }
            }
        }
        cout << "n=" << n << ": min_WKP=" << fixed << setprecision(6) << min_n
             << "  min_WKP_supp=" << min_supp_n << "\n" << flush;
    }
    cout << "Global min WKP = " << gmin << " at n=" << bad_n << " adj=[";
    for (int i = 0; i < bad_n; ++i) cout << bad_adj[i] << (i + 1 < bad_n ? "," : "");
    cout << "] w=[";
    for (int i = 0; i < bad_n; ++i) cout << setprecision(4) << bad_w[i] << (i + 1 < bad_n ? "," : "");
    cout << "]\n";
    return 0;
}
