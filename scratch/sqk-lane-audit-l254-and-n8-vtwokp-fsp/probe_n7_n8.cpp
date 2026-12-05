#include <iostream>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <chrono>

using namespace std;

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
    int n = (int)adj.size();
    int full = (1 << n) - 1;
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
    for (int m = 0; m <= full; ++m) {
        if (ok[m] && ok[full ^ m]) return true;
    }
    return false;
}

struct QK {
    int mask;
    int cov;
    int sz;
};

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
        if (n2 == full) {
            res.push_back({m, n1, __builtin_popcount(m)});
        }
    }
    return res;
}

bool has_strong_p(const vector<int>& adj) {
    int n = (int)adj.size();
    int full = (1 << n) - 1;
    auto qks = get_qks(adj);
    int k = (int)qks.size();
    for (int i = 0; i < k; ++i) {
        for (int j = i; j < k; ++j) {
            if (qks[i].sz + qks[j].sz <= n && (qks[i].cov | qks[j].cov) == full) {
                return true;
            }
        }
    }
    return false;
}

int main() {
    vector<int> n7 = {14, 52, 88, 82, 97, 13, 3};
    int n = 7;
    vector<int> rn7(n, 0);
    for (int u = 0; u < n; ++u)
        for (int v = 0; v < n; ++v)
            if ((n7[u] >> v) & 1) rn7[v] |= (1 << u);

    cout << "N7* Two-OKP: " << is_two_okp(n7) << "\n";
    cout << "N7* Two-IKP: " << is_two_okp(rn7) << "\n";
    cout << "N7* Strong-P: " << has_strong_p(n7) << "\n";

    int non_edges = 0;
    for (int u = 0; u < n; ++u)
        for (int v = u + 1; v < n; ++v)
            if (!((n7[u] >> v) & 1) && !((n7[v] >> u) & 1)) {
                cout << "N7* non-edge: (" << u << "," << v << ")\n";
                non_edges++;
            }
    cout << "N7* total non-edges: " << non_edges << "\n";

    auto t0 = chrono::steady_clock::now();
    int total_sf = 0, sf_sp = 0, sf_non_sp = 0;
    int total_nonsf = 0, nonsf_sp = 0;
    for (int out_m = 0; out_m < (1 << 7); ++out_m) {
        for (int in_m = 0; in_m < (1 << 7); ++in_m) {
            vector<int> g(8, 0);
            for (int u = 0; u < 7; ++u) {
                g[u] = n7[u];
                if ((in_m >> u) & 1) g[u] |= (1 << 7);
            }
            g[7] = out_m;
            bool sf = (in_m != 0);
            bool sp = has_strong_p(g);
            if (sf) {
                total_sf++;
                if (sp) sf_sp++;
                else sf_non_sp++;
            } else {
                total_nonsf++;
                if (sp) nonsf_sp++;
            }
        }
    }
    auto t1 = chrono::steady_clock::now();
    double ms = chrono::duration<double, milli>(t1 - t0).count();
    cout << "N7* + v SF: " << sf_sp << " / " << total_sf << " Strong-P (non-SP: " << sf_non_sp << ") in " << ms << " ms\n";
    cout << "N7* + v non-SF: " << nonsf_sp << " / " << total_nonsf << " Strong-P\n";
    return 0;
}
