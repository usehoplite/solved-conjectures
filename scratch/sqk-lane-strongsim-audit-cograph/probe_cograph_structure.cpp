#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    uint32_t closed_out(uint32_t mask) const {
        uint32_t s = mask, tmp = mask;
        while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; s |= out[u]; }
        return s;
    }
    bool is_sc() const {
        if (n <= 1) return true;
        auto reach = [&](const vector<uint32_t>& adj) {
            uint32_t vis = 1u;
            queue<int> q; q.push(0);
            while (!q.empty()) {
                int u = q.front(); q.pop();
                uint32_t nb = adj[u] & ~vis;
                while (nb) {
                    int v = __builtin_ctz(nb); nb &= nb - 1;
                    vis |= (1u << v); q.push(v);
                }
            }
            return vis == ((1u << n) - 1);
        };
        return reach(out) && reach(in);
    }
};

static vector<uint32_t> enumerate_qks(const Digraph& D) {
    int n = D.n;
    if (n == 0) return {0};
    uint32_t full = (1u << n) - 1;
    vector<uint32_t> qks;
    vector<uint32_t> sym(n, 0);
    for (int i = 0; i < n; ++i) sym[i] = D.out[i] | D.in[i] | (1u << i);
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t avail) {
        uint32_t n1 = D.closed_out(cur);
        uint32_t n2 = D.closed_out(n1);
        if (n2 == full) qks.push_back(cur);
        uint32_t rem = avail;
        while (rem) {
            int u = __builtin_ctz(rem); rem &= rem - 1;
            if (u < idx) continue;
            dfs(u + 1, cur | (1u << u), rem & ~sym[u]);
        }
    };
    dfs(0, 0, full);
    return qks;
}

mt19937 rng(12345);

Digraph gen_cograph(int n, bool allow_dig) {
    Digraph D(n);
    function<void(vector<int>, int)> build = [&](vector<int> vs, int type) {
        int m = vs.size();
        if (m <= 1) return;
        int parts = 2;
        if (m >= 4 && (rng() % 3 == 0)) parts = 3;
        vector<vector<int>> groups(parts);
        for (int i = 0; i < parts; ++i) groups[i].push_back(vs[i]);
        for (int i = parts; i < m; ++i) groups[rng() % parts].push_back(vs[i]);
        for (auto& g : groups) build(g, 1 - type);
        if (type == 1) {
            for (int a = 0; a < parts; ++a)
                for (int b = a + 1; b < parts; ++b)
                    for (int u : groups[a])
                        for (int v : groups[b]) {
                            int r = rng() % (allow_dig ? 3 : 2);
                            if (r == 0) D.add_arc(u, v);
                            else if (r == 1) D.add_arc(v, u);
                            else { D.add_arc(u, v); D.add_arc(v, u); }
                        }
        }
    };
    vector<int> vs(n); iota(vs.begin(), vs.end(), 0);
    build(vs, 1);
    return D;
}

vector<vector<int>> get_cocomps(const Digraph& D) {
    int n = D.n;
    vector<int> vis(n, 0);
    vector<vector<int>> comps;
    for (int i = 0; i < n; ++i) {
        if (vis[i]) continue;
        vector<int> comp;
        queue<int> q; q.push(i); vis[i] = 1;
        while (!q.empty()) {
            int u = q.front(); q.pop(); comp.push_back(u);
            for (int v = 0; v < n; ++v)
                if (!vis[v] && v != u && !D.has_arc(u, v) && !D.has_arc(v, u)) { vis[v] = 1; q.push(v); }
        }
        comps.push_back(comp);
    }
    return comps;
}

int main() {
    // TEST 1: On 10,000 depth>=3 SC cographs (n=5..10), check:
    // (a) Does an out-kernel K with NO disjoint QK EVER exist when K is strictly inside a non-indep H_i?
    // (b) What about ANY QK Q of C that has NO disjoint QK?
    // (c) Check the "King-Component" property:
    //     Define a "Weak Quotient" on ALL VERTICES? No, define a quotient on co-components H_1..H_k:
    //     Wait: what if for EVERY depth>=3 SC cograph C = H_1 bowtie ... bowtie H_k:
    //     How many co-components H_i contain at least one QK of C?
    //     Wait: earlier we constructed (P7 u {a}) bowtie {b, c} where ONLY 1 co-component (H_1)
    //     contained QKs of C!
    //     HOLD ON!! In (P7 u {a}) bowtie {b, c}:
    //     H_1 was the UNIQUE SOURCE of the quotient S (H_j <= N+(H_i))!
    //     AND every QK of C inside H_1 was a subset of H_1!
    //     WAIT A SECOND!!
    //     In (P7 u {a}) bowtie {b, c}, WHY did H_1 contain ALL the QKs of C, AND why did H_1
    //     alone give StrongSim(C)??
    //     Because H_1 = P7 u {a} had a StrongSim-like distribution INSIDE H_1 that ALSO covered H_2 = {b,c}!
    cout << "=== TEST 1: Out-Kernel & Single-Cocomponent QK Analysis on 10,000 Depth>=3 SC Cographs ===\n";
    int tested = 0, ok_cnt = 0, ok_nodisj = 0, ok_nodisj_nonindep_comp = 0;
    int only_one_comp_has_qks = 0;
    int single_comp_has_ok = 0;
    int single_comp_is_S_source = 0;

    for (int t = 0; t < 20000 && tested < 5000; ++t) {
        int n = 5 + (t % 6);
        bool dig = (t % 4 == 0);
        Digraph D = gen_cograph(n, dig);
        if (!D.is_sc()) continue;
        auto comps = get_cocomps(D);
        if (comps.size() < 2) continue;
        bool has_nonindep = false;
        vector<bool> is_indep(comps.size(), true);
        vector<uint32_t> cmask(comps.size(), 0);
        for (size_t i = 0; i < comps.size(); ++i) {
            for (int u : comps[i]) cmask[i] |= (1u << u);
            for (int u : comps[i]) for (int v : comps[i])
                if (D.has_arc(u, v)) { is_indep[i] = false; has_nonindep = true; }
        }
        if (!has_nonindep) continue;
        tested++;

        uint32_t full = (1u << n) - 1;
        auto qks = enumerate_qks(D);
        vector<int> comp_qk_cnt(comps.size(), 0);
        bool has_ok = false, has_ok_disj = false;
        int ok_comp = -1;
        for (uint32_t q : qks) {
            int ci = -1;
            for (size_t i = 0; i < comps.size(); ++i) if ((q & ~cmask[i]) == 0) { ci = i; break; }
            if (ci != -1) comp_qk_cnt[ci]++;
            if (D.closed_out(q) == full) {
                has_ok = true; ok_comp = ci;
                for (uint32_t q2 : qks) if ((q & q2) == 0) { has_ok_disj = true; break; }
            }
        }
        if (has_ok) {
            ok_cnt++;
            if (!has_ok_disj) {
                ok_nodisj++;
                if (ok_comp != -1 && !is_indep[ok_comp]) ok_nodisj_nonindep_comp++;
            }
        }
        int nonzero_comps = 0, last_ci = -1;
        for (size_t i = 0; i < comps.size(); ++i) if (comp_qk_cnt[i] > 0) { nonzero_comps++; last_ci = i; }
        if (nonzero_comps == 1) {
            only_one_comp_has_qks++;
            if (has_ok) single_comp_has_ok++;
            // Check if last_ci is source of S
            uint32_t out_i = 0;
            for (int u : comps[last_ci]) out_i |= D.out[u];
            if ((out_i | cmask[last_ci]) == full) single_comp_is_S_source++;
        }
    }
    cout << "tested=" << tested << ", has_ok=" << ok_cnt
         << ", ok_nodisj=" << ok_nodisj
         << " (in nonindep comp=" << ok_nodisj_nonindep_comp << ")\n";
    cout << "only_one_comp_has_qks=" << only_one_comp_has_qks
         << " (has_ok=" << single_comp_has_ok
         << ", is_S_source=" << single_comp_is_S_source << ")\n";
    return 0;
}
