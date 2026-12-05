#include <iostream>
#include <vector>
#include <random>
#include <algorithm>
#include <cstdint>
#include <cmath>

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

// Score: max coverage of any pair (Q1, Q2) with |Q1|+|Q2| <= n. Strong-P fails iff score < n.
int max_pair_cov(int n, const vector<uint32_t>& adj) {
    vector<uint32_t> in_adj(n, 0);
    for (int u = 0; u < n; ++u)
        for (int v = 0; v < n; ++v)
            if ((adj[u] >> v) & 1u) in_adj[v] |= (1u << u);
    for (int v = 0; v < n; ++v)
        if (in_adj[v] == 0) return n + 1; // not SF
    vector<QK> qks;
    find_qks(n, adj, in_adj, 0, 0, 0, qks);
    int best = 0;
    int sz = (int)qks.size();
    for (int i = 0; i < sz; ++i) {
        int s1 = __builtin_popcount(qks[i].mask);
        for (int j = i; j < sz; ++j) {
            if (s1 + __builtin_popcount(qks[j].mask) <= n) {
                int cov = __builtin_popcount(qks[i].c1 | qks[j].c1);
                if (cov > best) {
                    best = cov;
                    if (best == n) return n;
                }
            }
        }
    }
    return best;
}

// Count how many pairs achieve full coverage (for smoother hill-climbing / SA)
int count_strong_p_pairs(int n, const vector<uint32_t>& adj, int& num_qks) {
    vector<uint32_t> in_adj(n, 0);
    for (int u = 0; u < n; ++u)
        for (int v = 0; v < n; ++v)
            if ((adj[u] >> v) & 1u) in_adj[v] |= (1u << u);
    for (int v = 0; v < n; ++v)
        if (in_adj[v] == 0) return 1000000;
    vector<QK> qks;
    find_qks(n, adj, in_adj, 0, 0, 0, qks);
    num_qks = (int)qks.size();
    uint32_t full = (1u << n) - 1u;
    int cnt = 0;
    int sz = (int)qks.size();
    for (int i = 0; i < sz; ++i) {
        int s1 = __builtin_popcount(qks[i].mask);
        for (int j = i; j < sz; ++j) {
            if (s1 + __builtin_popcount(qks[j].mask) <= n && (qks[i].c1 | qks[j].c1) == full) {
                cnt++;
            }
        }
    }
    return cnt;
}

int main() {
    mt19937 rng(270270);
    // Part 1: SA hunt for chi=5 Strong-P counterexample on n = 8, 9, 10, 11
    cout << "=== Hunting chi=5 Strong-P counterexamples ===" << endl;
    vector<vector<int>> configs = {
        {0,0,1,1,2,2,3,4},           // n=8
        {0,0,1,1,2,2,3,3,4},         // n=9 (alpha>=2)
        {0,0,0,1,1,2,2,3,4},         // n=9 (alpha>=3)
        {0,0,1,1,2,2,3,3,4,4},       // n=10
        {0,0,0,1,1,2,2,3,3,4},       // n=10
        {0,0,1,1,2,2,3,3,4,4,4},     // n=11
    };
    bool found_chi5 = false;
    for (auto& col : configs) {
        int n = (int)col.size();
        vector<pair<int,int>> pairs;
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if (col[u] != col[v]) pairs.push_back({u, v});
        for (int restart = 0; restart < 40 && !found_chi5; ++restart) {
            vector<uint32_t> adj(n, 0);
            for (auto [u, v] : pairs) {
                if (rng() % 2) adj[u] |= (1u << v);
                else adj[v] |= (1u << u);
            }
            int nq = 0;
            int cur = count_strong_p_pairs(n, adj, nq);
            for (int step = 0; step < 1200; ++step) {
                if (cur == 0) {
                    cout << "FOUND chi<=5 Strong-P CE! n=" << n << " #QKs=" << nq << " col=[";
                    for (int i = 0; i < n; ++i) cout << col[i] << (i+1<n?",":"");
                    cout << "] adj=[";
                    for (int i = 0; i < n; ++i) cout << adj[i] << (i+1<n?",":"");
                    cout << "]" << endl;
                    found_chi5 = true;
                    break;
                }
                auto [u, v] = pairs[rng() % pairs.size()];
                uint32_t old_u = adj[u], old_v = adj[v];
                // flip arc direction (or toggle arc)
                int r = rng() % 3;
                if (r == 0) { // orient u->v
                    adj[u] |= (1u << v); adj[v] &= ~(1u << u);
                } else if (r == 1) { // orient v->u
                    adj[v] |= (1u << u); adj[u] &= ~(1u << v);
                } else { // remove arc
                    adj[u] &= ~(1u << v); adj[v] &= ~(1u << u);
                }
                int nq2 = 0;
                int nxt = count_strong_p_pairs(n, adj, nq2);
                if (nxt <= cur || (nxt < 1000000 && (rng() % 100) < 3)) {
                    cur = nxt;
                    nq = nq2;
                } else {
                    adj[u] = old_u;
                    adj[v] = old_v;
                }
            }
        }
    }
    if (!found_chi5) cout << "No chi<=5 Strong-P CE found in initial SA." << endl;

    // Part 2: SA hunt for n=9, alpha=5 (I of size 5, H=K_4 OK-free) Strong-P counterexample
    cout << "=== Hunting n=9, alpha=5 (|I|=5, H=OK-free K_4) Strong-P CE ===" << endl;
    // H = {0,1,2,3} with unique OK-free tournament: 0->1, 1->2, 2->0, 3->0, 1->3, 2->3
    // I = {4,5,6,7,8} independent
    bool found_a5 = false;
    for (int restart = 0; restart < 50 && !found_a5; ++restart) {
        vector<uint32_t> adj(9, 0);
        adj[0] |= (1u<<1); adj[1] |= (1u<<2)|(1u<<3); adj[2] |= (1u<<0)|(1u<<3); adj[3] |= (1u<<0);
        // random arcs between H and I (allow digons or oriented)
        for (int h = 0; h < 4; ++h)
            for (int i = 4; i < 9; ++i) {
                int r = rng() % 4;
                if (r == 0) adj[h] |= (1u << i);
                else if (r == 1) adj[i] |= (1u << h);
                else if (r == 2) { adj[h] |= (1u << i); adj[i] |= (1u << h); }
            }
        // ensure I is SF
        for (int i = 4; i < 9; ++i) {
            bool has = false;
            for (int h = 0; h < 4; ++h) if ((adj[h] >> i) & 1u) has = true;
            if (!has) adj[rng() % 4] |= (1u << i);
        }
        int nq = 0;
        int cur = count_strong_p_pairs(9, adj, nq);
        for (int step = 0; step < 1000; ++step) {
            if (cur == 0) {
                cout << "FOUND n=9 alpha=5 Strong-P CE! #QKs=" << nq << " adj=[";
                for (int i = 0; i < 9; ++i) cout << adj[i] << (i+1<9?",":"");
                cout << "]" << endl;
                found_a5 = true;
                break;
            }
            int h = rng() % 4;
            int i = 4 + (rng() % 5);
            uint32_t old_h = adj[h], old_i = adj[i];
            if (rng() % 2) adj[h] ^= (1u << i);
            else adj[i] ^= (1u << h);
            int nq2 = 0;
            int nxt = count_strong_p_pairs(9, adj, nq2);
            if (nxt <= cur || (nxt < 1000000 && (rng() % 100) < 3)) {
                cur = nxt; nq = nq2;
            } else {
                adj[h] = old_h; adj[i] = old_i;
            }
        }
    }
    if (!found_a5) cout << "0 Strong-P failures found for n=9, alpha=5 (50 restarts x 1000 steps)!" << endl;
    return 0;
}
