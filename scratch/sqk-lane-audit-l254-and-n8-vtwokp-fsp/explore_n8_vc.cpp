#include <iostream>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <random>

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

bool is_okp_all(const vector<int>& adj) {
    int n = (int)adj.size();
    int full = (1 << n) - 1;
    for (int m = 1; m <= full; ++m) {
        if (!has_out_kernel(adj, m)) return false;
    }
    return true;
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

bool has_c3(const vector<int>& adj) {
    int n = (int)adj.size();
    for (int a = 0; a < n; ++a)
        for (int b = a + 1; b < n; ++b)
            for (int c = b + 1; c < n; ++c) {
                // induced oriented 3-cycle: no digons among a,b,c and cyclic
                int ab = (adj[a] >> b) & 1, ba = (adj[b] >> a) & 1;
                int bc = (adj[b] >> c) & 1, cb = (adj[c] >> b) & 1;
                int ca = (adj[c] >> a) & 1, ac = (adj[a] >> c) & 1;
                if (ab + ba == 1 && bc + cb == 1 && ca + ac == 1) {
                    if ((ab && bc && ca) || (ba && ac && cb)) return true;
                }
            }
    return false;
}

int main() {
    // 1. Enumerate all 4^6 = 4096 4-vertex digraphs: find minimal non-OKP (no induced C3, no out-kernel)
    int n4_non_okp = 0, n4_min_non_okp = 0;
    int pairs4[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    for (int code = 0; code < 4096; ++code) {
        vector<int> adj(4, 0);
        int tmp = code;
        for (int i = 0; i < 6; ++i) {
            int s = tmp & 3; tmp >>= 2;
            int u = pairs4[i][0], v = pairs4[i][1];
            if (s & 1) adj[u] |= (1 << v);
            if (s & 2) adj[v] |= (1 << u);
        }
        if (!is_okp_all(adj)) {
            n4_non_okp++;
            if (!has_c3(adj)) {
                n4_min_non_okp++;
            }
        }
    }
    cout << "4v non-OKP: " << n4_non_okp << ", minimal (C3-free) non-OKP: " << n4_min_non_okp << "\n";

    // 2. Enumerate all 4^10 = 1,048,576 5-vertex digraphs:
    // How many have EVERY 4-vertex induced subgraph non-OKP?
    int pairs5[10][2] = {{0,1},{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4}};
    // First precompute 4v OKP lookup table!
    vector<uint8_t> okp4(4096, 0);
    for (int code = 0; code < 4096; ++code) {
        vector<int> adj(4, 0);
        int tmp = code;
        for (int i = 0; i < 6; ++i) {
            int s = tmp & 3; tmp >>= 2;
            int u = pairs4[i][0], v = pairs4[i][1];
            if (s & 1) adj[u] |= (1 << v);
            if (s & 2) adj[v] |= (1 << u);
        }
        okp4[code] = is_okp_all(adj) ? 1 : 0;
    }

    auto get_sub4_code = [&](const vector<int>& adj, int skip) {
        int vs[4], idx = 0;
        for (int i = 0; i < 5; ++i) if (i != skip) vs[idx++] = i;
        int code = 0;
        for (int i = 5; i >= 0; --i) {
            int u = vs[pairs4[i][0]], v = vs[pairs4[i][1]];
            int s = (((adj[u] >> v) & 1) ? 1 : 0) | (((adj[v] >> u) & 1) ? 2 : 0);
            code = (code << 2) | s;
        }
        return code;
    };

    int all4_non_okp = 0;
    int all4_non_okp_nonsemi = 0;
    for (int code = 0; code < (1 << 20); ++code) {
        vector<int> adj(5, 0);
        int tmp = code;
        bool semi = true;
        for (int i = 0; i < 10; ++i) {
            int s = tmp & 3; tmp >>= 2;
            if (s == 0) semi = false;
            int u = pairs5[i][0], v = pairs5[i][1];
            if (s & 1) adj[u] |= (1 << v);
            if (s & 2) adj[v] |= (1 << u);
        }
        bool bad = true;
        for (int skip = 0; skip < 5; ++skip) {
            if (okp4[get_sub4_code(adj, skip)]) { bad = false; break; }
        }
        if (bad) {
            all4_non_okp++;
            if (!semi) all4_non_okp_nonsemi++;
        }
    }
    cout << "5v with ALL 5 4v-subgraphs non-OKP: " << all4_non_okp << " (non-semicomplete: " << all4_non_okp_nonsemi << ")\n";
    return 0;
}
