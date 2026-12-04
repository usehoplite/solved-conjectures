#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in, adj;
    Digraph(int n=0) : n(n), out(n,0), in(n,0), adj(n,0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
        adj[u] |= (1u << v);
        adj[v] |= (1u << u);
    }
    bool is_source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    bool is_qk_sub(uint32_t mask, uint32_t sub) const {
        if (mask & ~sub) return false;
        uint32_t dom1 = mask;
        for (int i = 0; i < n; i++) if (mask & (1u << i)) {
            if (adj[i] & mask) return false;
            dom1 |= (out[i] & sub);
        }
        uint32_t dom2 = dom1;
        for (int i = 0; i < n; i++) if (dom1 & (1u << i)) dom2 |= (out[i] & sub);
        return (dom2 & sub) == sub;
    }
    uint32_t dom1_sub(uint32_t mask, uint32_t sub) const {
        uint32_t d = mask;
        for (int i = 0; i < n; i++) if (mask & (1u << i)) d |= (out[i] & sub);
        return d;
    }
    // Find an out-kernel of a bipartite induced subgraph D[sub] with bipartition (L, R)
    // Every bipartite digraph is OKP; find out-kernel via Richardson / exact backtracking (n<=24)
    uint32_t find_out_kernel(uint32_t sub) const {
        if (sub == 0) return 0;
        // Exact backtracking with forced-source propagation (fast for n<=24)
        uint32_t forced = 0, banned = 0;
        function<bool(uint32_t, uint32_t, uint32_t&)> dfs = [&](uint32_t rem, uint32_t cur, uint32_t& ans) -> bool {
            // Propagate sources of D[rem]
            while (true) {
                bool ch = false;
                uint32_t m = rem;
                while (m) {
                    int v = __builtin_ctz(m); m &= m - 1;
                    if ((in[v] & rem) == 0) {
                        // v is a source of rem, must be in kernel
                        if (adj[v] & cur) return false;
                        cur |= (1u << v);
                        rem &= ~(1u << v);
                        rem &= ~out[v];
                        ch = true;
                    }
                }
                if (!ch) break;
            }
            if (rem == 0) {
                // Verify 1-domination of sub
                uint32_t d = cur;
                for (int i = 0; i < n; i++) if (cur & (1u << i)) d |= (out[i] & sub);
                if ((d & sub) == sub) { ans = cur; return true; }
                return false;
            }
            int v = __builtin_ctz(rem);
            // Branch 1: pick v
            if ((adj[v] & cur) == 0) {
                if (dfs(rem & ~(1u << v) & ~out[v], cur | (1u << v), ans)) return true;
            }
            // Branch 2: don't pick v (must be dominated by some in-neighbor in rem)
            uint32_t ins = in[v] & rem;
            while (ins) {
                int u = __builtin_ctz(ins); ins &= ins - 1;
                if ((adj[u] & cur) == 0) {
                    if (dfs(rem & ~(1u << u) & ~out[u], cur | (1u << u), ans)) return true;
                }
            }
            return false;
        };
        uint32_t ans = 0;
        bool ok = dfs(sub, 0, ans);
        if (!ok) return UINT32_MAX;
        return ans;
    }

    // Lane 68 2-KP Disjoint Pair-Covering on source-free D[sub] with OKP split (A1, A2)
    bool lane68_disj_pc(uint32_t A1, uint32_t A2, uint32_t& Q1, uint32_t& Q2) const {
        uint32_t sub = A1 | A2;
        // OKP Shift: tA1 = A1 U (A2 \ N+(A1)), tA2 = A2 & N+(A1)
        uint32_t outA1 = 0;
        for (int i = 0; i < n; i++) if (A1 & (1u << i)) outA1 |= (out[i] & sub);
        uint32_t tA1 = A1 | (A2 & ~outA1);
        uint32_t tA2 = A2 & outA1;
        // Q1 = K_U U K2' via OKP 1-Cover QK on (tA2, tA1):
        // Let K2 = out-kernel of tA2, U = tA1 \ N+(K2), K_U = out-kernel of U, K2' = K2 \ N+(K_U)
        uint32_t K2 = find_out_kernel(tA2);
        if (K2 == UINT32_MAX) return false;
        uint32_t outK2 = 0;
        for (int i = 0; i < n; i++) if (K2 & (1u << i)) outK2 |= (out[i] & sub);
        uint32_t U = tA1 & ~outK2;
        uint32_t KU = find_out_kernel(U);
        if (KU == UINT32_MAX) return false;
        uint32_t outKU = 0;
        for (int i = 0; i < n; i++) if (KU & (1u << i)) outKU |= (out[i] & sub);
        uint32_t K2p = K2 & ~outKU;
        Q1 = KU | K2p;

        // Q2: Y = tA2 \ N+(tA1 \ KU) <= N+(KU), K_Y = out-kernel of Y,
        // B1' = (tA1 \ KU) \ N+(K_Y), K_B1' = out-kernel of B1' (wait: check Lane 68 exact order!)
        uint32_t R1 = tA1 & ~KU;
        uint32_t outR1 = 0;
        for (int i = 0; i < n; i++) if (R1 & (1u << i)) outR1 |= (out[i] & sub);
        uint32_t Y = tA2 & ~outR1;
        uint32_t KY = find_out_kernel(Y);
        if (KY == UINT32_MAX) return false;
        uint32_t outKY = 0;
        for (int i = 0; i < n; i++) if (KY & (1u << i)) outKY |= (out[i] & sub);
        uint32_t B1p = R1 & ~outKY;
        uint32_t KB1p = find_out_kernel(B1p);
        if (KB1p == UINT32_MAX) return false;
        uint32_t outKB1p = 0;
        for (int i = 0; i < n; i++) if (KB1p & (1u << i)) outKB1p |= (out[i] & sub);
        uint32_t KYp = KY & ~outKB1p;
        Q2 = KYp | KB1p;
        // Verify disjoint PC
        if (Q1 & Q2) return false;
        if (!is_qk_sub(Q1, sub) || !is_qk_sub(Q2, sub)) return false;
        if ((dom1_sub(Q1, sub) | dom1_sub(Q2, sub)) != sub) return false;
        return true;
    }
};

int main() {
    mt19937 rng(42);
    int total_sf = 0, dr_sf = 0, dr_has_src = 0;
    int closed_by_6splits = 0, stuck_all_6 = 0;
    int closed_single_split = 0;
    int pairs[6][4] = {{0,1,2,3},{2,3,0,1},{0,2,1,3},{1,3,0,2},{0,3,1,2},{1,2,0,3}};

    for (int n = 7; n <= 16; n++) {
        for (int trial = 0; trial < 1000; trial++) {
            // Random 4-col + 1 vertex (vertex 0 is r, 1..n-1 colored 0..3)
            vector<int> col(n, -1);
            for (int i = 1; i < n; i++) col[i] = (i - 1) % 4;
            Digraph D(n);
            double p = (trial % 3 == 0) ? 0.25 : ((trial % 3 == 1) ? 0.45 : 0.65);
            bool allow_digon = (trial % 2 == 0);
            for (int i = 0; i < n; i++) {
                for (int j = 0; j < n; j++) {
                    if (i == j) continue;
                    if (i > 0 && j > 0 && col[i] == col[j]) continue;
                    if (!allow_digon && (D.out[j] & (1u << i))) continue;
                    if ((rng() % 1000) < p * 1000) D.add_arc(i, j);
                }
            }
            if (!D.is_source_free()) continue;
            total_sf++;
            uint32_t sub = ((1u << n) - 1u) ^ 1u;
            // Check if D - r is source-free
            bool sub_sf = true;
            for (int i = 1; i < n; i++) if ((D.in[i] & sub) == 0) { sub_sf = false; break; }
            if (!sub_sf) { dr_has_src++; continue; }
            dr_sf++;

            uint32_t C[4] = {0,0,0,0};
            for (int i = 1; i < n; i++) C[col[i]] |= (1u << i);
            bool any_ok = false;
            for (int s = 0; s < 6; s++) {
                uint32_t A1 = C[pairs[s][0]] | C[pairs[s][1]];
                uint32_t A2 = C[pairs[s][2]] | C[pairs[s][3]];
                uint32_t Q1, Q2;
                if (!D.lane68_disj_pc(A1, A2, Q1, Q2)) continue;
                bool q1_dom_r = D.is_qk_sub(Q1, (1u << n) - 1u);
                bool q2_dom_r = D.is_qk_sub(Q2, (1u << n) - 1u);
                bool ok = false;
                if (q1_dom_r && q2_dom_r) ok = true;
                else if (q1_dom_r && ((Q2 & D.out[0]) == 0)) ok = true; // Q1 and Q2 U {r} are two disjoint QKs!
                else if (q2_dom_r && ((Q1 & D.out[0]) == 0)) ok = true;
                if (ok) {
                    any_ok = true;
                    if (s == 0) closed_single_split++;
                }
            }
            if (any_ok) closed_by_6splits++;
            else stuck_all_6++;
        }
    }
    cout << "total_sf=" << total_sf << " dr_sf=" << dr_sf << " dr_has_src=" << dr_has_src << "\n";
    cout << "On dr_sf: closed_single_split=" << closed_single_split
         << " closed_by_6splits=" << closed_by_6splits
         << " stuck_all_6=" << stuck_all_6 << "\n";
    return 0;
}
