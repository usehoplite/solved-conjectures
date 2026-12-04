#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n = 7;
    uint32_t out[7] = {0}, in[7] = {0};
    inline void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    inline void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    inline bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_acyclic(uint32_t mask) const {
        uint32_t rem = mask;
        while (rem) {
            uint32_t src = 0, m = rem;
            while (m) { int u = __builtin_ctz(m); m &= m - 1; if ((in[u] & rem) == 0) src |= (1u << u); }
            if (!src) return false;
            rem &= ~src;
        }
        return true;
    }
    bool is_2acyclic() const {
        uint32_t all = (1u << 7) - 1u;
        for (int s = 0; s < 64; s++) {
            uint32_t a1 = (s << 1) | 1u, a2 = all ^ a1;
            if (is_acyclic(a1) && is_acyclic(a2)) return true;
        }
        return false;
    }
    uint64_t canonical7() const {
        int p[7] = {0,1,2,3,4,5,6};
        uint64_t best = ~0ULL;
        do {
            uint64_t code = 0;
            for (int i = 0; i < 7; i++) {
                uint64_t row = 0;
                for (int j = 0; j < 7; j++) if (has_arc(p[i], p[j])) row |= (1ULL << j);
                code = (code << 7) | row;
            }
            if (code < best) best = code;
        } while (next_permutation(p, p + 7));
        return best;
    }
};

int main() {
    set<uint64_t> seen;
    vector<Digraph> classes;
    for (int d_in0 = 2; d_in0 <= 3; d_in0++) {
        for (int d_out0 = 2; d_out0 <= 6 - d_in0; d_out0++) {
            Digraph D;
            int indeg[7] = {0}, outdeg[7] = {0};
            for (int j = 1; j <= d_out0; j++) { D.add_arc(0, j); outdeg[0]++; indeg[j]++; }
            for (int j = d_out0 + 1; j <= d_out0 + d_in0; j++) { D.add_arc(j, 0); outdeg[j]++; indeg[0]++; }
            vector<pair<int,int>> rp;
            for (int i = 1; i < 7; i++) for (int j = i + 1; j < 7; j++) rp.push_back({i, j});
            int rem_after[16][7] = {{0}};
            for (int idx = 14; idx >= 0; idx--) {
                for (int v = 0; v < 7; v++) rem_after[idx][v] = rem_after[idx + 1][v];
                rem_after[idx][rp[idx].first]++; rem_after[idx][rp[idx].second]++;
            }
            function<void(int)> dfs = [&](int idx) {
                if (idx == 15) {
                    if (!D.is_2acyclic()) {
                        uint64_t c = D.canonical7();
                        if (seen.insert(c).second) classes.push_back(D);
                    }
                    return;
                }
                int u = rp[idx].first, v = rp[idx].second;
                int ru = rem_after[idx + 1][u], rv = rem_after[idx + 1][v];
                if (indeg[v] + 1 <= 3 && indeg[u] + ru >= 2 && outdeg[v] + rv >= 2) {
                    D.add_arc(u, v); outdeg[u]++; indeg[v]++; dfs(idx + 1); D.del_arc(u, v); outdeg[u]--; indeg[v]--;
                }
                if (indeg[u] + 1 <= 3 && indeg[v] + rv >= 2 && outdeg[u] + ru >= 2) {
                    D.add_arc(v, u); outdeg[v]++; indeg[u]++; dfs(idx + 1); D.del_arc(v, u); outdeg[v]--; indeg[u]--;
                }
                if (indeg[u] + ru >= 2 && outdeg[u] + ru >= 2 && indeg[v] + rv >= 2 && outdeg[v] + rv >= 2) {
                    dfs(idx + 1);
                }
            };
            dfs(0);
        }
    }
    for (size_t i = 0; i < classes.size(); i++) {
        cout << "Class #" << (i+1) << ": [";
        bool first = true;
        for (int u = 0; u < 7; u++)
            for (int v = 0; v < 7; v++)
                if (classes[i].has_arc(u, v)) {
                    if (!first) cout << ",";
                    cout << "(" << u << "," << v << ")";
                    first = false;
                }
        cout << "]" << endl;
    }
    return 0;
}
