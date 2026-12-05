#include <iostream>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <random>

using namespace std;

struct QK { int mask, cov, sz; };

vector<QK> get_qks(const vector<int>& adj) {
    int n = (int)adj.size();
    int full = (1 << n) - 1;
    vector<QK> res;
    for (int m = 1; m <= full; ++m) {
        bool indep = true;
        int n1 = m;
        for (int t = m; t; t &= t - 1) {
            int u = __builtin_ctz(t);
            if (adj[u] & m) { indep = false; break; }
            n1 |= adj[u];
        }
        if (!indep) continue;
        int n2 = n1;
        for (int t = n1; t; t &= t - 1) {
            int u = __builtin_ctz(t);
            n2 |= adj[u];
        }
        if (n2 == full) res.push_back({m, n1, __builtin_popcount(m)});
    }
    return res;
}

bool has_strong_p(const vector<int>& adj, const vector<QK>& qks) {
    int n = (int)adj.size(), full = (1 << n) - 1, k = (int)qks.size();
    for (int i = 0; i < k; ++i)
        for (int j = i; j < k; ++j)
            if (qks[i].sz + qks[j].sz <= n && (qks[i].cov | qks[j].cov) == full)
                return true;
    return false;
}

bool has_out_kernel(const vector<int>& adj, int mask) {
    for (int sub = mask; sub > 0; sub = (sub - 1) & mask) {
        bool indep = true;
        int cov = sub;
        for (int m = sub; m; m &= m - 1) {
            int u = __builtin_ctz(m);
            if (adj[u] & sub) { indep = false; break; }
            cov |= (adj[u] & mask);
        }
        if (indep && cov == mask) return true;
    }
    return mask == 0;
}

bool is_two_okp(const vector<int>& adj) {
    int n = (int)adj.size(), full = (1 << n) - 1;
    vector<uint8_t> ok(1 << n, 0);
    ok[0] = 1;
    for (int m = 1; m <= full; ++m) {
        bool all_sub = true;
        for (int t = m; t; t &= t - 1) {
            int u = __builtin_ctz(t);
            if (!ok[m ^ (1 << u)]) { all_sub = false; break; }
        }
        if (all_sub && has_out_kernel(adj, m)) ok[m] = 1;
    }
    for (int m = 0; m <= full; ++m)
        if (ok[m] && ok[full ^ m]) return true;
    return false;
}

bool is_sf(const vector<int>& adj) {
    int n = (int)adj.size();
    int in_mask = 0;
    for (int u = 0; u < n; ++u) in_mask |= adj[u];
    return in_mask == (1 << n) - 1;
}

// Fast greedy/multiplicative-weights FSP lower bound for alpha<=2 (every QK has sz<=2 <= n/2)
double approx_min_cov(int n, const vector<QK>& qks) {
    vector<double> w(n, 1.0 / n);
    vector<double> cov_sum(n, 0.0);
    int T = 400;
    double eta = 0.25;
    for (int t = 1; t <= T; ++t) {
        int best = 0;
        double best_v = -1.0;
        for (int i = 0; i < (int)qks.size(); ++i) {
            double v = 0.0;
            for (int u = 0; u < n; ++u) if ((qks[i].cov >> u) & 1) v += w[u];
            if (v > best_v) { best_v = v; best = i; }
        }
        double sumw = 0.0;
        for (int u = 0; u < n; ++u) {
            if ((qks[best].cov >> u) & 1) cov_sum[u] += 1.0;
            else w[u] *= (1.0 + eta);
            sumw += w[u];
        }
        for (int u = 0; u < n; ++u) w[u] /= sumw;
    }
    double mn = 1.0;
    for (int u = 0; u < n; ++u) mn = min(mn, cov_sum[u] / T);
    return mn;
}

int main() {
    // Part 1: Probe random alpha=2, Delta(D_bar)>=3, SF, non-Two-OKP 8-vertex digraphs
    mt19937 rng(26101);
    int n = 8;
    int total_a2_sf = 0, non_twokp = 0, non_sp = 0, low_cov = 0;
    int vc_non_twokp = 0, vc_non_sp = 0;
    double min_cov_seen = 1.0;
    vector<int> worst_adj;

    for (int trial = 0; trial < 200000; ++trial) {
        // Generate a triangle-free complement graph G with Delta(G) >= 3
        // Pick v=0 with degree d in {3, 4, 5}, A = {1..d}, B = {d+1..7}
        int d = 3 + (rng() % 3); // 3, 4, 5
        vector<int> non_edge(n, 0);
        for (int a = 1; a <= d; ++a) {
            non_edge[0] |= (1 << a);
            non_edge[a] |= (1 << 0);
        }
        // Add random non-edges among B and between A and B keeping triangle-free
        int extra = rng() % 8;
        for (int e = 0; e < extra; ++e) {
            int u = 1 + (rng() % (n - 1));
            int v = 1 + (rng() % (n - 1));
            if (u == v || ((non_edge[u] >> v) & 1)) continue;
            // check if u and v have common non-edge neighbor (would form triangle in G)
            if (non_edge[u] & non_edge[v]) continue;
            non_edge[u] |= (1 << v);
            non_edge[v] |= (1 << u);
        }
        // Check not a star (i.e. some non-edge not incident to 0)
        bool has_other = false;
        for (int u = 1; u < n; ++u) if (non_edge[u] & ~1) has_other = true;
        if (!has_other) continue;

        // Orient all edges of D = complement(G) (mostly oriented, some digons)
        vector<int> adj(n, 0);
        int digon_p = (trial % 4 == 0) ? 15 : 0; // 75% pure oriented, 25% with digons
        for (int u = 0; u < n; ++u) {
            for (int v = u + 1; v < n; ++v) {
                if ((non_edge[u] >> v) & 1) continue;
                int r = rng() % 100;
                if (r < digon_p) {
                    adj[u] |= (1 << v); adj[v] |= (1 << u);
                } else if (rng() & 1) {
                    adj[u] |= (1 << v);
                } else {
                    adj[v] |= (1 << u);
                }
            }
        }
        if (!is_sf(adj)) continue;
        total_a2_sf++;
        if (is_two_okp(adj)) continue;
        non_twokp++;

        // Check vertex-criticality
        bool vc = true;
        for (int skip = 0; skip < n; ++skip) {
            vector<int> sub(n - 1, 0);
            for (int u = 0; u < n; ++u) {
                if (u == skip) continue;
                int nu = u < skip ? u : u - 1;
                for (int v = 0; v < n; ++v) {
                    if (v == skip) continue;
                    int nv = v < skip ? v : v - 1;
                    if ((adj[u] >> v) & 1) sub[nu] |= (1 << nv);
                }
            }
            if (!is_two_okp(sub)) { vc = false; break; }
        }
        if (vc) vc_non_twokp++;

        auto qks = get_qks(adj);
        bool sp = has_strong_p(adj, qks);
        if (!sp) {
            non_sp++;
            if (vc) vc_non_sp++;
            double mc = approx_min_cov(n, qks);
            if (mc < min_cov_seen) {
                min_cov_seen = mc;
                worst_adj = adj;
            }
            if (mc < 0.52) low_cov++;
        }
    }
    cout << "Random alpha=2 Delta(D_bar)>=3 SF n=8:\n";
    cout << "  total_a2_sf=" << total_a2_sf << ", non_twokp=" << non_twokp
         << " (vc=" << vc_non_twokp << "), non_sp=" << non_sp
         << " (vc_non_sp=" << vc_non_sp << "), low_cov(<0.52)=" << low_cov << "\n";
    cout << "  min_cov_seen among non-SP: " << min_cov_seen << "\n";
    if (!worst_adj.empty()) {
        cout << "  worst_adj = [";
        for (int i = 0; i < n; ++i) cout << worst_adj[i] << (i + 1 < n ? ", " : "]\n");
    }
    return 0;
}
