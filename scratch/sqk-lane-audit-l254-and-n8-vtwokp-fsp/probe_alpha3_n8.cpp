#include <iostream>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <set>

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
    for (int m = 1; m <= full; ++m)
        if (!has_out_kernel(adj, m)) return false;
    return true;
}

bool is_c3(const vector<int>& adj, int a, int b, int c) {
    int ab = (adj[a] >> b) & 1, ba = (adj[b] >> a) & 1;
    int bc = (adj[b] >> c) & 1, cb = (adj[c] >> b) & 1;
    int ca = (adj[c] >> a) & 1, ac = (adj[a] >> c) & 1;
    if (ab + ba == 1 && bc + cb == 1 && ca + ac == 1) {
        return (ab && bc && ca) || (ba && ac && cb);
    }
    return false;
}

int canon5(const vector<int>& adj) {
    int perm[5] = {0, 1, 2, 3, 4};
    int best = -1;
    int pairs5[10][2] = {{0,1},{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4}};
    do {
        int code = 0;
        for (int i = 9; i >= 0; --i) {
            int u = perm[pairs5[i][0]], v = perm[pairs5[i][1]];
            int s = (((adj[u] >> v) & 1) ? 1 : 0) | (((adj[v] >> u) & 1) ? 2 : 0);
            code = (code << 2) | s;
        }
        if (best == -1 || code < best) best = code;
    } while (next_permutation(perm, perm + 5));
    return best;
}

int main() {
    int pairs4[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    int pairs5[10][2] = {{0,1},{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4}};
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

    set<int> iso_all4, iso_survive_pair;
    for (int code = 0; code < (1 << 20); ++code) {
        vector<int> adj(5, 0);
        int tmp = code;
        for (int i = 0; i < 10; ++i) {
            int s = tmp & 3; tmp >>= 2;
            int u = pairs5[i][0], v = pairs5[i][1];
            if (s & 1) adj[u] |= (1 << v);
            if (s & 2) adj[v] |= (1 << u);
        }
        bool bad = true;
        for (int skip = 0; skip < 5; ++skip) {
            if (okp4[get_sub4_code(adj, skip)]) { bad = false; break; }
        }
        if (!bad) continue;
        int c = canon5(adj);
        if (iso_all4.insert(c).second) {
            // Check pair condition: for every pair (x,y) in S whose complement S\{x,y} is NOT a C3,
            // (x,y) MUST be a single arc (otherwise I u {x,y} is OKP! Let's verify!).
            bool pair_ok = true;
            int non_c3_pairs = 0;
            for (int x = 0; x < 5; ++x) {
                for (int y = x + 1; y < 5; ++y) {
                    int rem[3], idx = 0;
                    for (int z = 0; z < 5; ++z) if (z != x && z != y) rem[idx++] = z;
                    if (!is_c3(adj, rem[0], rem[1], rem[2])) {
                        non_c3_pairs++;
                        int xy = (adj[x] >> y) & 1, yx = (adj[y] >> x) & 1;
                        if (xy + yx != 1) pair_ok = false;
                    }
                }
            }
            int edges = 0, digons = 0, nonedges = 0;
            for (int x = 0; x < 5; ++x)
                for (int y = x + 1; y < 5; ++y) {
                    int s = ((adj[x] >> y) & 1) + ((adj[y] >> x) & 1);
                    if (s == 0) nonedges++;
                    else if (s == 1) edges++;
                    else digons++;
                }
            cout << "Iso " << iso_all4.size() << ": code=" << c
                 << " single=" << edges << " digon=" << digons << " nonedge=" << nonedges
                 << " nonC3_pairs=" << non_c3_pairs << " pair_ok=" << pair_ok << "\n";
            if (pair_ok) iso_survive_pair.insert(c);
        }
    }
    cout << "Total 5v iso classes with all 4v-subs non-OKP: " << iso_all4.size()
         << ", surviving pair condition: " << iso_survive_pair.size() << "\n";
    return 0;
}
