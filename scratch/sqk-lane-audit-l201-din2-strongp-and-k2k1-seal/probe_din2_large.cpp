#include <bits/stdc++.h>
using namespace std;

// Fast Strong P checker for n <= 20 using bitmasks
struct Digraph {
    int n;
    uint32_t out[20];
    uint32_t in_adj[20];
    uint32_t adj[20]; // undirected adjacency
};

bool is_sc(const Digraph &D) {
    uint32_t all = (1u << D.n) - 1;
    // BFS from 0 in out
    uint32_t vis = 1, q = 1;
    while (q) {
        int u = __builtin_ctz(q);
        q &= q - 1;
        uint32_t nxt = D.out[u] & ~vis;
        vis |= nxt;
        q |= nxt;
    }
    if (vis != all) return false;
    // BFS from 0 in in_adj
    vis = 1; q = 1;
    while (q) {
        int u = __builtin_ctz(q);
        q &= q - 1;
        uint32_t nxt = D.in_adj[u] & ~vis;
        vis |= nxt;
        q |= nxt;
    }
    return vis == all;
}

// Compute N^+[S] and N^2_+[S]
inline uint32_t closed_out(const Digraph &D, uint32_t S) {
    uint32_t res = S;
    uint32_t x = S;
    while (x) {
        int u = __builtin_ctz(x);
        x &= x - 1;
        res |= D.out[u];
    }
    return res;
}

inline uint32_t reach2(const Digraph &D, uint32_t S) {
    uint32_t n1 = closed_out(D, S);
    return closed_out(D, n1);
}

// Find all QKs (up to cap) and check if any Strong P pair exists
// Also returns min uncovered count over all disjoint QK pairs (0 means Strong P holds!)
int check_strong_p(const Digraph &D, int &num_qks, uint32_t &best_q1, uint32_t &best_q2, int qk_cap = 20000) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    vector<pair<uint32_t, uint32_t>> qks; // (Q, N^+[Q])
    qks.reserve(512);

    // Precompute reach2 of singletons
    uint32_t r2[20];
    for (int i = 0; i < n; i++) r2[i] = reach2(D, 1u << i);

    // Backtrack over independent sets, pruning if remaining candidates can't cover uncovered vertices
    function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t Q, uint32_t banned, uint32_t cov2) {
        if ((int)qks.size() >= qk_cap) return;
        if (cov2 == all) {
            qks.push_back({Q, closed_out(D, Q)});
            return;
        }
        // Check if remaining vertices can cover all\cov2
        uint32_t rem_cov = cov2;
        for (int i = idx; i < n; i++) {
            if (!(banned & (1u << i))) rem_cov |= r2[i];
        }
        if (rem_cov != all) return;

        // Pick an uncovered vertex u with fewest available 2-in-neighbors >= idx
        uint32_t uncov = all & ~cov2;
        int best_u = -1, best_cnt = 100;
        uint32_t x = uncov;
        while (x) {
            int u = __builtin_ctz(x);
            x &= x - 1;
            int cnt = 0;
            for (int i = idx; i < n; i++) {
                if (!(banned & (1u << i)) && (r2[i] & (1u << u))) cnt++;
            }
            if (cnt < best_cnt) {
                best_cnt = cnt;
                best_u = u;
                if (cnt <= 1) break;
            }
        }
        if (best_cnt == 0) return;

        // Branch on vertices v >= idx not banned that 2-reach best_u
        // To avoid duplicates, we must ban previously skipped branches!
        uint32_t local_ban = banned;
        for (int i = idx; i < n; i++) {
            if (!(local_ban & (1u << i)) && (r2[i] & (1u << best_u))) {
                dfs(idx, Q | (1u << i), local_ban | (1u << i) | D.adj[i], cov2 | r2[i]);
                local_ban |= (1u << i);
                if ((int)qks.size() >= qk_cap) return;
            }
        }
    };

    // Actually, for branching on uncovered vertex without idx restriction:
    dfs(0, 0, 0, 0);
    num_qks = (int)qks.size();
    int min_uncov = n;
    best_q1 = best_q2 = 0;
    for (int i = 0; i < num_qks; i++) {
        uint32_t q1 = qks[i].first, c1 = qks[i].second;
        for (int j = i + 1; j < num_qks; j++) {
            if (q1 & qks[j].first) continue;
            uint32_t cov = c1 | qks[j].second;
            int unc = __builtin_popcount(all & ~cov);
            if (unc < min_uncov) {
                min_uncov = unc;
                best_q1 = q1;
                best_q2 = qks[j].first;
                if (min_uncov == 0) return 0;
            }
        }
    }
    return min_uncov;
}

Digraph build_from_in(int n, const vector<pair<int,int>> &ins) {
    Digraph D;
    D.n = n;
    memset(D.out, 0, sizeof(D.out));
    memset(D.in_adj, 0, sizeof(D.in_adj));
    memset(D.adj, 0, sizeof(D.adj));
    for (int v = 0; v < n; v++) {
        int u1 = ins[v].first, u2 = ins[v].second;
        if (u1 >= 0 && u1 != v) {
            D.in_adj[v] |= (1u << u1);
            D.out[u1] |= (1u << v);
            D.adj[u1] |= (1u << v);
            D.adj[v] |= (1u << u1);
        }
        if (u2 >= 0 && u2 != v) {
            D.in_adj[v] |= (1u << u2);
            D.out[u2] |= (1u << v);
            D.adj[u2] |= (1u << v);
            D.adj[v] |= (1u << u2);
        }
    }
    return D;
}

int main() {
    mt19937 rng(20261205);
    int total_checked = 0;
    int total_ce = 0;

    // 1. Test structured families: 2-in-regular circulants, generalized Petersen-like, C3-dense blowups
    for (int n = 7; n <= 16; n++) {
        int found_ce = 0;
        int checked = 0;
        int min_qks_seen = 1e9;
        // Random + SA trials
        int trials = (n <= 12) ? 300 : (n <= 14 ? 120 : 50);
        for (int t = 0; t < trials; t++) {
            vector<pair<int,int>> ins(n);
            if (t < 20) {
                // C3-dense / cycle + shift initialization
                for (int v = 0; v < n; v++) {
                    int u1 = (v + n - 1) % n;
                    int u2 = (v + n - 2 - (rng() % (n - 2))) % n;
                    if (u2 == v) u2 = (v + 1) % n;
                    if (u2 == u1) u2 = (v + 1) % n;
                    ins[v] = {u1, u2};
                }
            } else if (t < 40) {
                // Disjoint C3s + bridges
                for (int v = 0; v < n; v++) {
                    int b = (v / 3) * 3;
                    int u1 = (b + 2 < n) ? (b + (v - b + 2) % 3) : (v + n - 1) % n;
                    int u2 = rng() % n;
                    while (u2 == v || u2 == u1) u2 = rng() % n;
                    ins[v] = {u1, u2};
                }
            } else {
                // Random 2-in-regular (or mixed d^- in {1,2})
                bool allow_d1 = (t % 3 == 0);
                for (int v = 0; v < n; v++) {
                    int u1 = rng() % n;
                    while (u1 == v) u1 = rng() % n;
                    int u2 = -1;
                    if (!allow_d1 || (rng() % 4 != 0)) {
                        u2 = rng() % n;
                        while (u2 == v || u2 == u1) u2 = rng() % n;
                    }
                    ins[v] = {u1, u2};
                }
            }

            // Short SA trying to MINIMIZE num_qks or MAXIMIZE min_uncov
            Digraph D = build_from_in(n, ins);
            int nq = 0; uint32_t q1, q2;
            int unc = check_strong_p(D, nq, q1, q2, 3000);
            checked++;
            if (nq < min_qks_seen) min_qks_seen = nq;
            if (unc > 0) {
                found_ce++;
                total_ce++;
                cout << "FOUND STRONG P COUNTEREXAMPLE at n=" << n << " unc=" << unc << " nq=" << nq << " sc=" << is_sc(D) << "\n";
                for (int v = 0; v < n; v++) {
                    cout << "  in[" << v << "]: " << ins[v].first << ", " << ins[v].second << "\n";
                }
                return 0;
            }

            // SA steps: perturb one in-neighbor to reduce num_qks
            int cur_nq = nq;
            int sa_steps = (n <= 12) ? 40 : 20;
            for (int s = 0; s < sa_steps; s++) {
                int v = rng() % n;
                auto old = ins[v];
                int slot = rng() % 2;
                int nu = rng() % n;
                while (nu == v || nu == (slot == 0 ? old.second : old.first)) nu = rng() % n;
                if (slot == 0) ins[v].first = nu;
                else ins[v].second = nu;

                Digraph D2 = build_from_in(n, ins);
                int nq2 = 0;
                int unc2 = check_strong_p(D2, nq2, q1, q2, 3000);
                checked++;
                if (nq2 < min_qks_seen) min_qks_seen = nq2;
                if (unc2 > 0) {
                    found_ce++;
                    total_ce++;
                    cout << "FOUND STRONG P COUNTEREXAMPLE (SA) at n=" << n << " unc=" << unc2 << " nq=" << nq2 << " sc=" << is_sc(D2) << "\n";
                    for (int u = 0; u < n; u++) {
                        cout << "  in[" << u << "]: " << ins[u].first << ", " << ins[u].second << "\n";
                    }
                    return 0;
                }
                if (nq2 <= cur_nq || (rng() % 10 == 0)) {
                    cur_nq = nq2;
                } else {
                    ins[v] = old;
                }
            }
        }
        total_checked += checked;
        cout << "n=" << n << ": checked=" << checked << " min_qks=" << min_qks_seen << " CEs=" << found_ce << endl;
    }
    cout << "TOTAL checked=" << total_checked << " CEs=" << total_ce << endl;
    return 0;
}
