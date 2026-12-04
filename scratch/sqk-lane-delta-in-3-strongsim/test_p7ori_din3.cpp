#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[32], in[32];
    Digraph(int n_=0) : n(n_) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
    }
    inline void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    inline void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    inline bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_oriented() const {
        for (int i = 0; i < n; i++) if ((out[i] & (1u << i)) || (out[i] & in[i])) return false;
        return true;
    }
    int max_in_deg() const {
        int m = 0; for (int i = 0; i < n; i++) m = max(m, __builtin_popcount(in[i])); return m;
    }
    bool is_sc() const {
        uint32_t all = (n == 32 ? ~0u : ((1u << n) - 1u));
        uint32_t vis = 1u, q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = out[u] & ~vis; vis |= nxt; q |= nxt; }
        if (vis != all) return false;
        vis = 1u; q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = in[u] & ~vis; vis |= nxt; q |= nxt; }
        return vis == all;
    }
    void get_all_qks(vector<pair<uint32_t, uint32_t>>& qks, int limit = 100000) const {
        qks.clear();
        uint32_t all = (n == 32 ? ~0u : ((1u << n) - 1u));
        uint32_t reach2[32], rev2[32];
        memset(rev2, 0, sizeof(rev2));
        for (int i = 0; i < n; i++) {
            uint32_t r = (1u << i) | out[i];
            uint32_t m = out[i];
            while (m) { int u = __builtin_ctz(m); m &= m - 1; r |= out[u]; }
            reach2[i] = r;
            uint32_t mm = r;
            while (mm) { int v = __builtin_ctz(mm); mm &= mm - 1; rev2[v] |= (1u << i); }
        }
        function<void(uint32_t, uint32_t, uint32_t)> enum_indep =
            [&](uint32_t Q, uint32_t cov1, uint32_t avail) {
            if ((int)qks.size() >= limit) return;
            qks.push_back({Q, cov1});
            while (avail) {
                int v = __builtin_ctz(avail); avail &= avail - 1;
                enum_indep(Q | (1u << v), cov1 | (1u << v) | out[v], avail & ~(out[v] | in[v]));
            }
        };
        function<void(uint32_t, uint32_t, uint32_t, uint32_t)> dfs =
            [&](uint32_t Q, uint32_t cov1, uint32_t cov2, uint32_t avail) {
            if ((int)qks.size() >= limit) return;
            uint32_t uncov = all & ~cov2;
            if (!uncov) { enum_indep(Q, cov1, avail); return; }
            int best_cnt = 100; uint32_t best_cands = 0, m = uncov;
            while (m) {
                int u = __builtin_ctz(m); m &= m - 1;
                uint32_t cands = avail & rev2[u];
                int cnt = __builtin_popcount(cands);
                if (cnt == 0) return;
                if (cnt < best_cnt) { best_cnt = cnt; best_cands = cands; if (cnt == 1) break; }
            }
            uint32_t rem_avail = avail;
            while (best_cands) {
                int v = __builtin_ctz(best_cands); best_cands &= best_cands - 1;
                dfs(Q | (1u << v), cov1 | (1u << v) | out[v], cov2 | reach2[v],
                    rem_avail & ~((1u << v) | out[v] | in[v]));
                rem_avail &= ~(1u << v);
            }
        };
        dfs(0, 0, 0, all);
    }
    void report(const string& name) const {
        vector<pair<uint32_t, uint32_t>> qks;
        get_all_qks(qks, 50000);
        uint32_t all = (n == 32 ? ~0u : ((1u << n) - 1u));
        int dp = 0, c2 = 0, m = (int)qks.size();
        for (int i = 0; i < m; i++) {
            for (int j = i + 1; j < m; j++) {
                if ((qks[i].first & qks[j].first) == 0) {
                    dp++;
                    if ((qks[i].second | qks[j].second) == all) c2++;
                }
            }
        }
        cout << name << " (n=" << n << ", ori=" << is_oriented() << ", sc=" << is_sc()
             << ", D-=" << max_in_deg() << "): #QKs=" << qks.size()
             << (qks.size()>=50000?"+":"") << ", #disj=" << dp << ", #2covers=" << c2 << endl;
    }
};

// Build P7_ori-style gadget on a core H (7 vertices) where vertex `entry` has in-deg <= 2!
// Attach i -> z_i (7..13), then merge z_0..z_6 into x via 3-in-degree tree:
// y0 <- {z0,z1,z2}, y1 <- {z3,z4,z5}, x <- {y0, y1, z6}, x -> entry!
// Total n = 7 + 7 + 3 = 17, Delta^- <= 3, oriented, SC!
int main() {
    // 1. Core = C-1 (20-arc non-2-acyclic 7v core, vertex 6 has in-deg 2!)
    {
        Digraph D(17);
        vector<pair<int,int>> arcs = {
            {0,1},{0,2},{0,4},{1,2},{1,5},{1,6},{2,3},{2,5},
            {3,0},{3,1},{3,6},{4,1},{4,2},{4,3},{5,0},{5,3},
            {5,4},{6,0},{6,4},{6,5}
        };
        for (auto [u, v] : arcs) D.add_arc(u, v);
        // Check core alone
        Digraph C7(7);
        for (auto [u, v] : arcs) C7.add_arc(u, v);
        C7.report("Core_C7_20arcs");
        // Attach z_i (7..13)
        for (int i = 0; i < 7; i++) D.add_arc(i, 7 + i);
        // y0 = 14 <- {7,8,9}, y1 = 15 <- {10,11,12}, x = 16 <- {14,15,13}, 16 -> 6
        D.add_arc(7, 14); D.add_arc(8, 14); D.add_arc(9, 14);
        D.add_arc(10, 15); D.add_arc(11, 15); D.add_arc(12, 15);
        D.add_arc(14, 16); D.add_arc(15, 16); D.add_arc(13, 16);
        D.add_arc(16, 6);
        D.report("Core_C7_P7ori_style_tree");
    }

    // 2. Core = P7 - (0->1) with P7ori-style tree entering 1 (in-deg 2 in P7-(0->1)!)
    {
        Digraph D(17);
        int st[3] = {1, 2, 4};
        for (int i = 0; i < 7; i++) for (int s : st) D.add_arc(i, (i+s)%7);
        D.del_arc(0, 1);
        for (int i = 0; i < 7; i++) D.add_arc(i, 7 + i);
        D.add_arc(7, 14); D.add_arc(8, 14); D.add_arc(9, 14);
        D.add_arc(10, 15); D.add_arc(11, 15); D.add_arc(12, 15);
        D.add_arc(14, 16); D.add_arc(15, 16); D.add_arc(13, 16);
        D.add_arc(16, 1);
        D.report("P7_minus_e_P7ori_style_tree");
    }

    // 3. Even tighter: P7 - (0->1) with z_i feeding into a single cycle z_0->z_1->...->z_6->1 (n=14, Delta^-<=3!)
    {
        Digraph D(14);
        int st[3] = {1, 2, 4};
        for (int i = 0; i < 7; i++) for (int s : st) D.add_arc(i, (i+s)%7);
        D.del_arc(0, 1);
        for (int i = 0; i < 7; i++) D.add_arc(i, 7 + i);
        for (int i = 0; i < 6; i++) D.add_arc(7 + i, 7 + i + 1);
        D.add_arc(13, 1);
        D.report("P7_minus_e_leaf_path_n14");
    }

    // 4. Core_C7_20arcs + leaf path z_0->...->z_6->6 (n=14, Delta^-<=3!)
    {
        Digraph D(14);
        vector<pair<int,int>> arcs = {
            {0,1},{0,2},{0,4},{1,2},{1,5},{1,6},{2,3},{2,5},
            {3,0},{3,1},{3,6},{4,1},{4,2},{4,3},{5,0},{5,3},
            {5,4},{6,0},{6,4},{6,5}
        };
        for (auto [u, v] : arcs) D.add_arc(u, v);
        for (int i = 0; i < 7; i++) D.add_arc(i, 7 + i);
        for (int i = 0; i < 6; i++) D.add_arc(7 + i, 7 + i + 1);
        D.add_arc(13, 6);
        D.report("Core_C7_leaf_path_n14");
    }

    // 5. Core_C7_20arcs + ONLY 1 leaf z_i per vertex? Wait: in P7_ori, the key was
    // z_i has in-degree 1 (only from i), so z_i is forced into Q unless i in N^+[Q]!
    // What if we attach z_i ONLY to the 6 vertices != 6 (or all 7), and connect them via a 3-in-deg
    // gadget that NEVER allows z_i to be covered from outside? In tree #1 above, z_i ALREADY had in-deg 1!
    // What if we ALSO add 2 copies of Core_C7_20arcs linked into a cycle (n=14, 2 non-2-acyclic cores!)?
    {
        Digraph D(14);
        vector<pair<int,int>> arcs = {
            {0,1},{0,2},{0,4},{1,2},{1,5},{1,6},{2,3},{2,5},
            {3,0},{3,1},{3,6},{4,1},{4,2},{4,3},{5,0},{5,3},
            {5,4},{6,0},{6,4},{6,5}
        };
        for (int c = 0; c < 2; c++)
            for (auto [u, v] : arcs) D.add_arc(7*c + u, 7*c + v);
        // Vertex 6 and 13 each have in-deg 2! Add 0 -> 13 and 7 -> 6!
        D.add_arc(0, 13);
        D.add_arc(7, 6);
        D.report("Two_Core_C7_linked_n14");
    }

    // 6. Core_C7_20arcs + 2 leaves per vertex? No, let's test Circ(9,{1,4,6}) - (0->1) + leaf tree (n=22)!
    {
        Digraph D(22);
        int st[3] = {1, 4, 6};
        for (int i = 0; i < 9; i++) for (int s : st) D.add_arc(i, (i+s)%9);
        D.del_arc(0, 1);
        for (int i = 0; i < 9; i++) D.add_arc(i, 9 + i);
        // 18 <- {9,10,11}, 19 <- {12,13,14}, 20 <- {15,16,17}, 21 <- {18,19,20}, 21 -> 1
        for (int g = 0; g < 3; g++) {
            D.add_arc(9 + 3*g, 18 + g);
            D.add_arc(9 + 3*g + 1, 18 + g);
            D.add_arc(9 + 3*g + 2, 18 + g);
            D.add_arc(18 + g, 21);
        }
        D.add_arc(21, 1);
        D.report("Circ9_minus_e_P7ori_tree_n22");
    }
    return 0;
}
