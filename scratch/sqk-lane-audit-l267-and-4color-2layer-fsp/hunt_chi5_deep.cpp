#include <iostream>
#include <vector>
#include <random>
#include <algorithm>
#include <cstdint>

using namespace std;

struct QK {
    uint32_t mask;
    uint32_t c1;
};

void find_qks(int n, const vector<uint32_t>& adj, const vector<uint32_t>& in_adj,
              int idx, uint32_t mask, uint32_t forb, vector<QK>& out) {
    if (idx == n) {
        if (mask == 0) return;
        uint32_t c1 = mask;
        uint32_t m = mask;
        while (m) {
            int u = __builtin_ctz(m);
            c1 |= adj[u];
            m &= m - 1;
        }
        uint32_t c2 = c1;
        m = c1;
        while (m) {
            int u = __builtin_ctz(m);
            c2 |= adj[u];
            m &= m - 1;
        }
        if (c2 == ((1u << n) - 1u)) {
            out.push_back({mask, c1});
        }
        return;
    }
    find_qks(n, adj, in_adj, idx + 1, mask, forb, out);
    if (!((forb >> idx) & 1u)) {
        find_qks(n, adj, in_adj, idx + 1, mask | (1u << idx), forb | adj[idx] | in_adj[idx], out);
    }
}

// Energy: (max_pair_cov * 10000 + count_strong_p_pairs). Minimize to find max_pair_cov < n!
long long energy_strong_p(int n, const vector<uint32_t>& adj, int& best_cov, int& num_qks) {
    vector<uint32_t> in_adj(n, 0);
    for (int u = 0; u < n; ++u)
        for (int v = 0; v < n; ++v)
            if ((adj[u] >> v) & 1u) in_adj[v] |= (1u << u);
    for (int v = 0; v < n; ++v)
        if (in_adj[v] == 0) { best_cov = n + 1; num_qks = 0; return 1000000000LL; }
    vector<QK> qks;
    find_qks(n, adj, in_adj, 0, 0, 0, qks);
    num_qks = (int)qks.size();
    uint32_t full = (1u << n) - 1u;
    best_cov = 0;
    int cnt = 0;
    int sz = (int)qks.size();
    for (int i = 0; i < sz; ++i) {
        int s1 = __builtin_popcount(qks[i].mask);
        for (int j = i; j < sz; ++j) {
            if (s1 + __builtin_popcount(qks[j].mask) <= n) {
                int cov = __builtin_popcount(qks[i].c1 | qks[j].c1);
                if (cov > best_cov) best_cov = cov;
                if ((qks[i].c1 | qks[j].c1) == full) cnt++;
            }
        }
    }
    return (long long)best_cov * 100000LL + cnt;
}

int main() {
    mt19937 rng(999270);
    // Targeted hunt for chi <= 5 Strong-P CE on n = 9, 10, 11, 12 (oriented complete 5-partite and sparse)
    vector<vector<int>> configs = {
        {0,0,1,1,2,2,3,3,4},             // n=9
        {0,0,1,1,2,2,3,3,4,4},           // n=10
        {0,0,1,1,2,2,3,3,4,4,4},         // n=11
        {0,0,0,1,1,1,2,2,3,3,4,4},       // n=12
    };
    bool found = false;
    for (auto& col : configs) {
        int n = (int)col.size();
        vector<pair<int,int>> pairs;
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if (col[u] != col[v]) pairs.push_back({u, v});
        long long global_best = 1e18;
        for (int restart = 0; restart < 120 && !found; ++restart) {
            vector<uint32_t> adj(n, 0);
            // oriented complete 5-partite (keeps #QKs small!)
            for (auto [u, v] : pairs) {
                if (rng() % 2) adj[u] |= (1u << v);
                else adj[v] |= (1u << u);
            }
            int bc = 0, nq = 0;
            long long cur = energy_strong_p(n, adj, bc, nq);
            for (int step = 0; step < 1500; ++step) {
                if (bc < n) {
                    cout << "FOUND chi<=5 Strong-P CE! n=" << n << " best_cov=" << bc << "/" << n << " #QKs=" << nq << " col=[";
                    for (int i = 0; i < n; ++i) cout << col[i] << (i+1<n?",":"");
                    cout << "] adj=[";
                    for (int i = 0; i < n; ++i) cout << adj[i] << (i+1<n?",":"");
                    cout << "]" << endl;
                    found = true;
                    break;
                }
                auto [u, v] = pairs[rng() % pairs.size()];
                uint32_t old_u = adj[u], old_v = adj[v];
                // flip orientation (keep complete 5-partite 80% of time, allow missing arc 20%)
                int r = rng() % 10;
                if (r < 4) { adj[u] |= (1u<<v); adj[v] &= ~(1u<<u); }
                else if (r < 8) { adj[v] |= (1u<<u); adj[u] &= ~(1u<<v); }
                else { adj[u] &= ~(1u<<v); adj[v] &= ~(1u<<u); }
                int bc2 = 0, nq2 = 0;
                long long nxt = energy_strong_p(n, adj, bc2, nq2);
                if (nxt <= cur || (nxt < 1000000000LL && (rng() % 100) < 4)) {
                    cur = nxt; bc = bc2; nq = nq2;
                    if (cur < global_best) global_best = cur;
                } else {
                    adj[u] = old_u; adj[v] = old_v;
                }
            }
        }
        cout << "n=" << n << " min energy=" << global_best << " (min strong_p_pairs=" << (global_best % 100000LL) << ")" << endl;
        if (found) break;
    }
    return 0;
}
