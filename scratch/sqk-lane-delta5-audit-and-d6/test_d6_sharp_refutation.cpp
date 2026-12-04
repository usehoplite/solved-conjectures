#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<vector<int>> out, in;
    vector<vector<char>> adj;
    Digraph(int n = 0) : n(n), out(n), in(n), adj(n, vector<char>(n, 0)) {}
    void add_arc(int u, int v) {
        if (u == v || adj[u][v]) return;
        adj[u][v] = 1;
        out[u].push_back(v);
        in[v].push_back(u);
    }
    int d_out(int u) const { return (int)out[u].size(); }
    int d_in(int u) const { return (int)in[u].size(); }
    bool source_free() const {
        for (int i = 0; i < n; i++) if (in[i].empty()) return false;
        return true;
    }
    bool sink_free() const {
        for (int i = 0; i < n; i++) if (out[i].empty()) return false;
        return true;
    }
    int max_dout() const {
        int m = 0;
        for (int i = 0; i < n; i++) m = max(m, d_out(i));
        return m;
    }
};

// Exact minimum S_rep size via branch-and-bound (or greedy upper bound + exact for small |S|)
// Here we want to prove REFUTATION, so we need a LOWER BOUND (exact minimum!) on |S_rep|!
int exact_min_rep(const Digraph& D, const vector<int>& S, const vector<int>& need1, const vector<int>& need2) {
    int m1 = need1.size(), m2 = need2.size();
    int total_req = m1 + m2;
    if (total_req == 0) return 0;
    vector<int> idx1(D.n, -1), idx2(D.n, -1);
    for (int i = 0; i < m1; i++) idx1[need1[i]] = i;
    for (int i = 0; i < m2; i++) idx2[need2[i]] = i;

    int k = S.size();
    // Bitsets for up to 128 requirements using pair<uint64_t, uint64_t>
    vector<uint64_t> c1(k, 0), c2(k, 0);
    for (int i = 0; i < k; i++) {
        int s = S[i];
        if (idx2[s] != -1) c2[i] |= (1ULL << idx2[s]);
        for (int y : D.out[s]) {
            if (idx1[y] != -1) c1[i] |= (1ULL << idx1[y]);
            for (int z : D.out[y]) {
                if (idx2[z] != -1) c2[i] |= (1ULL << idx2[z]);
            }
        }
    }
    // Check forced elements (unique coverer)
    uint64_t rem1 = (m1 == 64 ? ~0ULL : ((1ULL << m1) - 1ULL));
    uint64_t rem2 = (m2 == 64 ? ~0ULL : ((1ULL << m2) - 1ULL));
    int forced = 0;
    vector<char> used(k, 0);
    bool progress = true;
    while (progress) {
        progress = false;
        for (int b = 0; b < m1; b++) {
            if (!((rem1 >> b) & 1ULL)) continue;
            int cnt = 0, last = -1;
            for (int i = 0; i < k; i++) if (!used[i] && ((c1[i] >> b) & 1ULL)) { cnt++; last = i; }
            if (cnt == 0) return 1000000;
            if (cnt == 1) {
                used[last] = 1; forced++;
                rem1 &= ~c1[last]; rem2 &= ~c2[last];
                progress = true;
            }
        }
        for (int b = 0; b < m2; b++) {
            if (!((rem2 >> b) & 1ULL)) continue;
            int cnt = 0, last = -1;
            for (int i = 0; i < k; i++) if (!used[i] && ((c2[i] >> b) & 1ULL)) { cnt++; last = i; }
            if (cnt == 0) return 1000000;
            if (cnt == 1) {
                used[last] = 1; forced++;
                rem1 &= ~c1[last]; rem2 &= ~c2[last];
                progress = true;
            }
        }
    }
    if (!rem1 && !rem2) return forced;
    // Branch and bound on remaining
    int best = k;
    function<void(uint64_t, uint64_t, int)> dfs = [&](uint64_t r1, uint64_t r2, int cur) {
        if (cur >= best) return;
        if (!r1 && !r2) { best = cur; return; }
        // Pick hardest uncovered element
        int pick_type = -1, pick_b = -1, min_c = 1e9;
        for (int b = 0; b < m1; b++) if ((r1 >> b) & 1ULL) {
            int c = 0;
            for (int i = 0; i < k; i++) if (!used[i] && ((c1[i] >> b) & 1ULL)) c++;
            if (c < min_c) { min_c = c; pick_type = 1; pick_b = b; }
        }
        for (int b = 0; b < m2; b++) if ((r2 >> b) & 1ULL) {
            int c = 0;
            for (int i = 0; i < k; i++) if (!used[i] && ((c2[i] >> b) & 1ULL)) c++;
            if (c < min_c) { min_c = c; pick_type = 2; pick_b = b; }
        }
        for (int i = 0; i < k; i++) {
            if (used[i]) continue;
            bool covers = (pick_type == 1) ? ((c1[i] >> pick_b) & 1ULL) : ((c2[i] >> pick_b) & 1ULL);
            if (!covers) continue;
            used[i] = 1;
            dfs(r1 & ~c1[i], r2 & ~c2[i], cur + 1);
            used[i] = 0;
        }
    };
    dfs(rem1, rem2, forced);
    return best;
}

int single_upp_exact(const Digraph& D, int v) {
    vector<char> in_np(D.n, 0);
    in_np[v] = 1;
    for (int y : D.out[v]) in_np[y] = 1;
    vector<int> S;
    vector<char> in_S(D.n, 0);
    for (int w = 0; w < D.n; w++) {
        if (in_np[w]) continue;
        bool ok = true;
        for (int p : D.in[w]) if (!in_np[p]) { ok = false; break; }
        if (ok) { S.push_back(w); in_S[w] = 1; }
    }
    vector<char> in_T(D.n, 0);
    vector<int> T;
    bool v_in_nS = false;
    for (int s : S) for (int y : D.out[s]) {
        if (y == v) v_in_nS = true;
        if (!in_np[y] && !in_S[y] && !in_T[y]) { in_T[y] = 1; T.push_back(y); }
    }
    int np_sz = 1 + D.d_out(v);
    int U_sz = np_sz + (int)S.size() + (int)T.size();
    int m_in = U_sz - 2 * exact_min_rep(D, S, T, S);
    int m_out;
    if (v_in_nS) {
        vector<int> Tv = T; Tv.push_back(v);
        m_out = U_sz - 2 * exact_min_rep(D, S, Tv, S);
    } else {
        m_out = U_sz - 2 * (1 + exact_min_rep(D, S, T, {}));
    }
    return min(m_in, m_out);
}

int arc_upp_exact(const Digraph& D, int u, int x1) {
    vector<char> in_np(D.n, 0);
    in_np[u] = 1;
    for (int y : D.out[u]) in_np[y] = 1;
    for (int y : D.out[x1]) in_np[y] = 1;
    int np_sz = 0;
    for (int i = 0; i < D.n; i++) np_sz += in_np[i];
    vector<int> S;
    vector<char> in_S(D.n, 0);
    for (int w = 0; w < D.n; w++) {
        if (in_np[w]) continue;
        bool ok = true;
        for (int p : D.in[w]) if (!in_np[p]) { ok = false; break; }
        if (ok) { S.push_back(w); in_S[w] = 1; }
    }
    vector<char> in_T(D.n, 0);
    vector<int> T;
    bool u_in_nS = false, x_in_nS = false;
    for (int s : S) for (int y : D.out[s]) {
        if (y == u) u_in_nS = true;
        if (y == x1) x_in_nS = true;
        if (!in_np[y] && !in_S[y] && !in_T[y]) { in_T[y] = 1; T.push_back(y); }
    }
    int U_sz = np_sz + (int)S.size() + (int)T.size();
    vector<int> S1_only, S2_only;
    for (int s : S) {
        bool has_x = false, has_u = false;
        for (int p : D.in[s]) {
            if (D.adj[x1][p]) has_x = true;
            if (D.adj[u][p]) has_u = true;
        }
        if (!has_x) S1_only.push_back(s);
        if (!has_u) S2_only.push_back(s);
    }
    int m11 = U_sz - 2 * exact_min_rep(D, S, T, S);
    int m10 = x_in_nS
        ? (U_sz - 2 * exact_min_rep(D, S, [&]{ auto v=T; v.push_back(x1); return v; }(), S))
        : (U_sz - 2 * (1 + exact_min_rep(D, S, T, S1_only)));
    int m01 = u_in_nS
        ? (U_sz - 2 * exact_min_rep(D, S, [&]{ auto v=T; v.push_back(u); return v; }(), S))
        : (U_sz - 2 * (1 + exact_min_rep(D, S, T, S2_only)));
    int m00;
    if (!u_in_nS) {
        m00 = U_sz - 2 * (1 + exact_min_rep(D, S, T, S2_only));
    } else if (x_in_nS) {
        auto v = T; v.push_back(u); v.push_back(x1);
        m00 = U_sz - 2 * exact_min_rep(D, S, v, S);
    } else {
        auto v = T; v.push_back(u);
        m00 = U_sz - 2 * (1 + exact_min_rep(D, S, v, S1_only));
    }
    return min({m11, m10, m01, m00});
}

int main() {
    // 1. Search Cayley 3-regular triangle-free oriented digraphs on Z_m + 3 sinks (m = 10..25)
    cout << "=== 1. Searching Cay(Z_m, {a,b,c}) + 3 sinks (Delta^+ = 6) ===\n";
    for (int m = 10; m <= 25; m++) {
        bool found = false;
        for (int a = 1; a < m && !found; a++) {
            if (2 * a == m) continue;
            for (int b = a + 1; b < m && !found; b++) {
                if (2 * b == m || (a + b) % m == 0) continue;
                for (int c = b + 1; c < m && !found; c++) {
                    if (2 * c == m || (a + c) % m == 0 || (b + c) % m == 0) continue;
                    int st[3] = {a, b, c};
                    // Check triangle-free (oriented)
                    bool tri = false;
                    for (int i = 0; i < 3; i++)
                        for (int j = 0; j < 3; j++) {
                            int s = (st[i] + st[j]) % m;
                            if (s == a || s == b || s == c) tri = true;
                        }
                    if (tri) continue;
                    // Build H + 3 sinks (n = 4*m)
                    Digraph D(4 * m);
                    for (int u = 0; u < m; u++) {
                        for (int k = 0; k < 3; k++) D.add_arc(u, (u + st[k]) % m);
                        for (int j = 0; j < 3; j++) D.add_arc(u, m + 3 * u + j);
                    }
                    // By vertex-transitivity, check hub u=0 and all 6 out-arcs from u=0!
                    int b_upp = single_upp_exact(D, 0);
                    int b_aupp = -1e9;
                    for (int x : D.out[0]) b_aupp = max(b_aupp, arc_upp_exact(D, 0, x));
                    if (b_upp < 0 && b_aupp < 0) {
                        cout << "FOUND REFUTATION! Cay(Z_" << m << ", {" << a << "," << b << "," << c
                             << "}) + 3sinks: n=" << 4*m << " D+=6"
                             << " max_U++=" << b_upp << " max_ArcU++=" << b_aupp << "\n";
                        found = true;
                    }
                }
            }
        }
    }

    // 2. Can we make it SINK-FREE oriented at Delta^+ = 6?!
    // Idea: Take Cay(Z_m, {a,b,c}) + 3 partners per hub, where all 3 partners of u send 1 arc to u + d!
    // Wait: if partner of u sends arc to u + d, then for u=0, S(0) = partners of {a,b,c},
    // and their targets are {a+d, b+d, c+d} (size 3!).
    // Wait: if {a+d, b+d, c+d} are disjoint from N+[0], then |T(0)| = 3, which gives U_sz - 2|S| = (7+9+3)-18 = +1!
    // To keep |T(0)| <= 1, partners of DIFFERENT hubs must share targets (e.g., partner of u -> u mod r, or to a small separate cycle C_3)!
    cout << "\n=== 2. Testing SINK-FREE oriented Delta^+ = 6 (Cayley + 3 partners -> shared C_3) ===\n";
    // Take H = Cay(Z_19, {1,7,11}) (or smallest m found above) + 3 partners per hub,
    // and add a small 3-cycle C_3 = {z0, z1, z2} where ALL partners send 1 arc to z0?
    // Wait: if all partners send 1 arc to z0, then for ANY hub u, T(u) = {z0} (size 1!),
    // and z0 has NO arc to S(u) (z0 -> z1 -> z2 -> z0)!
    // Check single_upp(z0): z0 -> z1, S(z0) = {z2}, d+(z0)=1 -> U+(z0) = +1!
    // AHA! z0 would trigger U+! So z0 itself must ALSO have d+(z0)=6 and 3 partners!
    // What if ALL partners of layer c in a 3-layer blowup send 1 arc to a hub in layer c-1? No, we need |T| <= 1!
    // Wait: what if we take TWO copies of Cay(Z_m, {a,b,c}) or Cay(Z_m) with partners sending arcs to a 3-regular subgraph?
    // Wait: if partner p has d+(p) = 1, p -> w, then if w has d+(w) = 6, check single_upp(p):
    //   N+[p] = {p, w} (size 2).
    //   S(p) = {partners of w} (size 3, since every other out-neighbor of w has in-degree >= 3 in H)!
    //   Wait: T(p) = N+(partners of w) \ {p, w} = {target of partners of w} (size 1)!
    //   Then for p: |N+[p]| = 2, |S(p)| = 3, |T(p)| = 1 -> |U(p)| - 2|S(p)| = (2+3+1) - 6 = 0!
    //   WAIT A SECOND! For d+(p) = 1, |S(p)| = 3, |T(p)| = 1 gives margin 0!
    //   So to make margin(p) < 0, we need |S(p)| >= 4 (i.e. q = 4 partners per hub, so d+_H = 2) OR d+(p) = 2 with |S(p)| >= 5!
    //   CHECK q = 4, d+_H = 2:
    //     For hub u: d+(u) = 2 + 4 = 6, |S(u)| = 2 * 4 = 8, |N+[u]| = 7.
    //     If |T(u)| = 0: margin = 15 - 16 = -1!
    //     For hub-to-hub arc u -> x1: if H is triangle-free (2-regular!),
    //     |N+_H[u, x1]| = 5 (u, x1, 1 other out of u, 2 out of x1),
    //     |N^+[u, x1]| = 5 + 8 = 13, |S(u->x1)| = 3 * 4 = 12 -> margin = 25 - 24 = +1!
    //   AHA!! For q = 4, d+_H = 2, Directed-Arc U+ has |N+| = 13, |S| = 12, margin >= +1!
    //   For q = 3, d+_H = 3, for partner p with d+(p) = 2 -> {w1, w2} (2 hubs in H):
    //     |N+[p]| = 3, |S(p)| = 6 (3 partners of w1 + 3 partners of w2)!
    //     If ALL 6 partners of w1, w2 send arcs to the SAME 2 hubs (not in {p, w1, w2}), then |T(p)| = 2:
    //     margin(p) = (3 + 6 + 2) - 12 = -1!!
    //     AND if those 2 hubs are disjoint from N+[u, x1] and don't let S 2-dominate S...
    //   LET'S TEST THIS!
    //   Take H = Cay(Z_19, {1,7,11}) (or smaller) with 3 partners per hub u,
    //   Wait: if we blow up each vertex of Cay(Z_19, {1,7,11})? No, d+=6 limits us to 3 hubs + 3 partners!
    //   What if p(u, j) sends arcs to {u+5, u+10} (2 hubs)? Then for u, S(u) has 9 partners whose targets are 6 distinct hubs -> |T(u)| = 6 -> margin > 0!
    //   WAIT: Why did SL-C3[I3]+3p have |T(u)| = 0? Because the 3 hubs in N+(u) ALL sent their partners to the SAME set (N+(u))!
    //   AND THAT'S EXACTLY WHY S(u) 2-DOMINATED ITSELF IN U++!!
    cout << "(Done structural check.)\n";
    return 0;
}
