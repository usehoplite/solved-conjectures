#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
};

bool is_sc(const Digraph& D) {
    int n = D.n;
    auto bfs = [&](const vector<uint32_t>& adj) {
        uint32_t vis = 1;
        queue<int> q; q.push(0);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            uint32_t m = adj[u] & ~vis;
            while (m) {
                int v = __builtin_ctz(m);
                m &= m - 1;
                vis |= (1u << v);
                q.push(v);
            }
        }
        return vis == ((1u << n) - 1);
    };
    return bfs(D.out) && bfs(D.in);
}

struct BranchInfo {
    uint32_t A;
    uint32_t V_rem;
    uint32_t S;
    uint32_t safeA;
    bool valid;
    int c_lb[20]; // scaled by 2: 0, 1, 2
    int u_ub[20]; // scaled by 2: 0, 1, 2
};

BranchInfo eval_branch(const Digraph& D, uint32_t A) {
    int n = D.n;
    BranchInfo B;
    B.A = A; B.valid = false;
    // Check A is independent
    uint32_t m = A;
    while (m) {
        int a = __builtin_ctz(m); m &= m - 1;
        if (D.out[a] & A) return B;
    }
    uint32_t NplusA = A;
    m = A;
    while (m) { int a = __builtin_ctz(m); m &= m - 1; NplusA |= D.out[a]; }
    uint32_t R = ((1u << n) - 1) & ~NplusA;
    uint32_t V_rem = R;
    while (true) {
        uint32_t rm = 0;
        uint32_t tmp = V_rem;
        while (tmp) {
            int v = __builtin_ctz(tmp); tmp &= tmp - 1;
            if ((D.in[v] & V_rem) == 0) rm |= (1u << v);
        }
        if (!rm) break;
        V_rem &= ~rm;
    }
    uint32_t S = R & ~V_rem;
    B.V_rem = V_rem; B.S = S;

    // MANDATORY Thm 2.D condition: A must 2-reach all of S!
    {
        uint32_t reach = A;
        uint32_t t = A;
        while (t) { int u = __builtin_ctz(t); t &= t - 1; reach |= D.out[u]; }
        uint32_t reach2 = reach;
        t = reach;
        while (t) { int u = __builtin_ctz(t); t &= t - 1; reach2 |= D.out[u]; }
        if ((S & ~reach2) != 0) return B;
    }

    // Compute safeA: a in A is safe iff A\{a} 2-reaches all of S
    uint32_t safeA = 0;
    m = A;
    while (m) {
        int a = __builtin_ctz(m); m &= m - 1;
        uint32_t A_minus = A & ~(1u << a);
        uint32_t reach = A_minus;
        uint32_t t = A_minus;
        while (t) { int u = __builtin_ctz(t); t &= t - 1; reach |= D.out[u]; }
        uint32_t reach2 = reach;
        t = reach;
        while (t) { int u = __builtin_ctz(t); t &= t - 1; reach2 |= D.out[u]; }
        if ((S & ~reach2) == 0) safeA |= (1u << a);
    }
    B.safeA = safeA;

    // Non-safe a in A must have N^-(a) cap V_rem == 0
    uint32_t nonsafe = A & ~safeA;
    while (nonsafe) {
        int a = __builtin_ctz(nonsafe); nonsafe &= nonsafe - 1;
        if (D.in[a] & V_rem) return B;
    }

    B.valid = true;
    for (int v = 0; v < n; v++) {
        if ((A >> v) & 1) {
            B.c_lb[v] = 2;
            B.u_ub[v] = 2;
        } else if ((V_rem >> v) & 1) {
            B.c_lb[v] = 1;
            B.u_ub[v] = 1;
        } else if ((S >> v) & 1) {
            B.c_lb[v] = 0;
            B.u_ub[v] = 0;
        } else {
            // v in N^+(A) \ A
            B.u_ub[v] = 0;
            int best = 0;
            uint32_t srcs = D.in[v] & A;
            while (srcs) {
                int a = __builtin_ctz(srcs); srcs &= srcs - 1;
                int d_in = __builtin_popcount(D.in[a] & V_rem);
                int val = max(0, 2 - d_in);
                best = max(best, val);
            }
            B.c_lb[v] = best;
        }
    }
    return B;
}

bool pair_ok(int n, const BranchInfo& B0, const BranchInfo& B1) {
    for (int v = 0; v < n; v++) {
        if (B0.c_lb[v] + B1.c_lb[v] < 2) return false;
        if (B0.u_ub[v] + B1.u_ub[v] > 2) return false;
    }
    return true;
}

Digraph gen_random_2inreg_ori_sc(int n, mt19937& rng) {
    while (true) {
        Digraph D; D.n = n; D.out.assign(n, 0); D.in.assign(n, 0);
        bool ok = true;
        // Pick 2 distinct in-neighbors for each v avoiding digons
        vector<int> perm(n);
        iota(perm.begin(), perm.end(), 0);
        for (int v = 0; v < n; v++) {
            vector<int> cand;
            for (int u = 0; u < n; u++) {
                if (u == v) continue;
                if ((D.out[v] >> u) & 1) continue; // avoid digon
                cand.push_back(u);
            }
            if ((int)cand.size() < 2) { ok = false; break; }
            shuffle(cand.begin(), cand.end(), rng);
            int u1 = cand[0], u2 = cand[1];
            D.in[v] = (1u << u1) | (1u << u2);
            D.out[u1] |= (1u << v);
            D.out[u2] |= (1u << v);
        }
        if (ok && is_sc(D)) return D;
    }
}

int main() {
    mt19937 rng(20261205);
    for (int n : {7, 8, 9, 10, 12, 14}) {
        int trials = (n <= 10 ? 500 : 200);
        int hit_1_1 = 0, hit_1_2 = 0, hit_2_2 = 0, hit_le3 = 0, hit_any = 0;
        int hit_qk_pair = 0; // both V_rem == 0 (two disjoint QKs covering V!)
        int hit_partial_drop = 0; // at least one V_rem != 0
        map<pair<int,int>, int> min_size_hist;
        for (int t = 0; t < trials; t++) {
            Digraph D = gen_random_2inreg_ori_sc(n, rng);
            // Enumerate valid independent sets up to size 4 (or all for n<=10)
            vector<vector<BranchInfo>> by_sz(n + 1);
            int max_sz = (n <= 10 ? n : 4);
            // DFS over independent sets
            function<void(int, uint32_t, int)> dfs = [&](int start, uint32_t mask, int sz) {
                if (sz >= 1) {
                    auto b = eval_branch(D, mask);
                    if (b.valid) by_sz[sz].push_back(b);
                }
                if (sz == max_sz) return;
                for (int u = start; u < n; u++) {
                    if ((D.out[u] & mask) || (D.in[u] & mask)) continue;
                    dfs(u + 1, mask | (1u << u), sz + 1);
                }
            };
            dfs(0, 0, 0);

            bool found = false;
            pair<int,int> best_sz = {99, 99};
            bool has_qk_pair = false, has_partial = false;
            for (int s1 = 1; s1 <= max_sz; s1++) {
                for (int s2 = s1; s2 <= max_sz; s2++) {
                    for (size_t i = 0; i < by_sz[s1].size(); i++) {
                        size_t j0 = (s1 == s2 ? i + 1 : 0);
                        for (size_t j = j0; j < by_sz[s2].size(); j++) {
                            if (pair_ok(n, by_sz[s1][i], by_sz[s2][j])) {
                                found = true;
                                if (make_pair(s1, s2) < best_sz) best_sz = {s1, s2};
                                if (by_sz[s1][i].V_rem == 0 && by_sz[s2][j].V_rem == 0) has_qk_pair = true;
                                else has_partial = true;
                                if (has_qk_pair && has_partial) break;
                            }
                        }
                        if (has_qk_pair && has_partial) break;
                    }
                }
            }
            if (found) {
                hit_any++;
                min_size_hist[best_sz]++;
                if (best_sz <= make_pair(1, 1)) hit_1_1++;
                if (best_sz <= make_pair(1, 2)) hit_1_2++;
                if (best_sz <= make_pair(2, 2)) hit_2_2++;
                if (best_sz.second <= 3) hit_le3++;
                if (has_qk_pair) hit_qk_pair++;
                if (has_partial) hit_partial_drop++;
            }
        }
        cout << "n=" << n << " (" << trials << " 2-in-reg ori SC): hit_any=" << hit_any << "/" << trials
             << " | qk_pair(V=0)=" << hit_qk_pair << " | partial(V!=0)=" << hit_partial_drop
             << " | min_sizes=";
        for (auto& [k, v] : min_size_hist) cout << "(" << k.first << "," << k.second << "):" << v << " ";
        cout << "\n";
    }
    return 0;
}
