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
        int trials = (n <= 10 ? 500 : 300);
        int hit_1_1 = 0, hit_1_1_adj = 0, hit_1_1_nonadj = 0;
        int hit_1_2 = 0, hit_2_2 = 0, hit_any_le2 = 0;
        int hit_1_1_S0 = 0;
        int miss_le2 = 0;
        int hit_1_3 = 0;
        for (int t = 0; t < trials; t++) {
            Digraph D = gen_random_2inreg_ori_sc(n, rng);
            vector<BranchInfo> B1, B2;
            for (int u = 0; u < n; u++) {
                auto b = eval_branch(D, 1u << u);
                if (b.valid) B1.push_back(b);
            }
            for (int u = 0; u < n; u++) {
                for (int v = u + 1; v < n; v++) {
                    if (((D.out[u] >> v) & 1) || ((D.out[v] >> u) & 1)) continue;
                    auto b = eval_branch(D, (1u << u) | (1u << v));
                    if (b.valid) B2.push_back(b);
                }
            }
            bool ok11 = false, ok11_adj = false, ok11_nonadj = false, ok11_S0 = false;
            for (size_t i = 0; i < B1.size(); i++) {
                for (size_t j = i + 1; j < B1.size(); j++) {
                    if (pair_ok(n, B1[i], B1[j])) {
                        ok11 = true;
                        int u = __builtin_ctz(B1[i].A), v = __builtin_ctz(B1[j].A);
                        if (((D.out[u] >> v) & 1) || ((D.out[v] >> u) & 1)) ok11_adj = true;
                        else ok11_nonadj = true;
                        if (B1[i].S == 0 && B1[j].S == 0) ok11_S0 = true;
                    }
                }
            }
            bool ok12 = false;
            if (!ok11) {
                for (auto& a : B1) {
                    for (auto& b : B2) {
                        if (pair_ok(n, a, b)) { ok12 = true; break; }
                    }
                    if (ok12) break;
                }
            }
            bool ok22 = false;
            if (!ok11 && !ok12) {
                for (size_t i = 0; i < B2.size() && !ok22; i++) {
                    for (size_t j = i + 1; j < B2.size(); j++) {
                        if (pair_ok(n, B2[i], B2[j])) { ok22 = true; break; }
                    }
                }
            }
            if (ok11) hit_1_1++;
            if (ok11_adj) hit_1_1_adj++;
            if (ok11_nonadj) hit_1_1_nonadj++;
            if (ok11_S0) hit_1_1_S0++;
            if (ok11 || ok12) hit_1_2++;
            if (ok11 || ok12 || ok22) hit_any_le2++;
            else {
                miss_le2++;
                // Check if (1,3) works
                bool ok13 = false;
                for (int u = 0; u < n && !ok13; u++)
                    for (int v = u+1; v < n && !ok13; v++) {
                        if (((D.out[u]>>v)&1)||((D.out[v]>>u)&1)) continue;
                        for (int w = v+1; w < n && !ok13; w++) {
                            if (((D.out[u]>>w)&1)||((D.out[w]>>u)&1)||((D.out[v]>>w)&1)||((D.out[w]>>v)&1)) continue;
                            auto b3 = eval_branch(D, (1u<<u)|(1u<<v)|(1u<<w));
                            if (!b3.valid) continue;
                            for (auto& a : B1) if (pair_ok(n, a, b3)) { ok13 = true; break; }
                        }
                    }
                if (ok13) hit_1_3++;
            }
        }
        cout << "n=" << n << " (" << trials << " 2-in-reg ori SC): "
             << "(1,1)=" << hit_1_1 << " [adj=" << hit_1_1_adj << ", nonadj=" << hit_1_1_nonadj << ", S=0=" << hit_1_1_S0 << "]"
             << " | <= (1,2)=" << hit_1_2
             << " | <= (2,2)=" << hit_any_le2
             << " | miss_le2=" << miss_le2 << " (hit 1,3=" << hit_1_3 << ")\n";
    }
    return 0;
}
