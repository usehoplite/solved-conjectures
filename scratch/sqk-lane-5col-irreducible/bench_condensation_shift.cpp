#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[24], in[24];
    Digraph(int n=0) : n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    void add(int u, int v) { if (u!=v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    bool source_free() const { for (int i = 0; i < n; ++i) if (!in[i]) return false; return true; }
    bool has_ok(uint32_t mask) const {
        if (!mask) return true;
        function<bool(uint32_t, uint32_t)> dfs = [&](uint32_t need, uint32_t allow) -> bool {
            if (!need) return true;
            int bv = -1, bd = 100;
            for (uint32_t t = need; t; t &= t - 1) {
                int v = __builtin_ctz(t);
                uint32_t doms = ((1u << v) | in[v]) & allow;
                int d = __builtin_popcount(doms);
                if (d == 0) return false;
                if (d < bd) { bd = d; bv = v; if (d == 1) break; }
            }
            for (uint32_t doms = ((1u << bv) | in[bv]) & allow; doms; doms &= doms - 1) {
                int u = __builtin_ctz(doms);
                if (dfs(need & ~((1u << u) | out[u]), allow & ~((1u << u) | out[u] | in[u]))) return true;
            }
            return false;
        };
        return dfs(mask, mask);
    }
    bool is_okp_exact(uint32_t mask) const {
        int verts[24], k = 0;
        for (int i = 0; i < n; ++i) if ((mask >> i) & 1u) verts[k++] = i;
        for (int sub = 1; sub < (1 << k); ++sub) {
            uint32_t m = 0;
            for (int j = 0; j < k; ++j) if ((sub >> j) & 1) m |= (1u << verts[j]);
            if (!has_ok(m)) return false;
        }
        return true;
    }
    // Compute a topological ordering of SCCs of D[A]: comp_id[v] in 1..num_scc (u->v => comp_id[u] <= comp_id[v])
    int scc_topo_order(uint32_t A, int comp_id[24]) const {
        int disc[24], low[24], timer = 0, scc_cnt = 0;
        bool on_st[24] = {};
        vector<int> st;
        memset(disc, 0, sizeof(disc));
        memset(comp_id, 0, sizeof(comp_id));
        function<void(int)> tarjan = [&](int u) {
            disc[u] = low[u] = ++timer;
            st.push_back(u); on_st[u] = true;
            for (uint32_t t = out[u] & A; t; t &= t - 1) {
                int v = __builtin_ctz(t);
                if (!disc[v]) { tarjan(v); low[u] = min(low[u], low[v]); }
                else if (on_st[v]) low[u] = min(low[u], disc[v]);
            }
            if (low[u] == disc[u]) {
                scc_cnt++;
                while (true) {
                    int w = st.back(); st.pop_back(); on_st[w] = false;
                    comp_id[w] = scc_cnt;
                    if (w == u) break;
                }
            }
        };
        for (uint32_t t = A; t; t &= t - 1) {
            int u = __builtin_ctz(t);
            if (!disc[u]) tarjan(u);
        }
        for (uint32_t t = A; t; t &= t - 1) {
            int u = __builtin_ctz(t);
            comp_id[u] = scc_cnt + 1 - comp_id[u];
        }
        return scc_cnt;
    }
    // Two-Stage Bipartite + Fixed-Condensation-Order Shift of R into (C0, C1)
    uint32_t two_stage_shift(uint32_t C0, uint32_t C1, uint32_t R) const {
        uint32_t S12 = 0;
        for (uint32_t t = R; t; t &= t - 1) {
            int x = __builtin_ctz(t);
            uint32_t nb = out[x] | in[x];
            if ((nb & C0) == 0 || (nb & C1) == 0) S12 |= (1u << x);
        }
        uint32_t Bp = C0 | C1 | S12;
        int comp_id[24];
        int t_scc = scc_topo_order(Bp, comp_id);
        uint32_t Rrem = R & ~S12;
        uint32_t Scond = 0;
        for (uint32_t t = Rrem; t; t &= t - 1) {
            int x = __builtin_ctz(t);
            int max_in = 0, min_out = t_scc + 1;
            for (uint32_t q = in[x] & Bp; q; q &= q - 1) max_in = max(max_in, comp_id[__builtin_ctz(q)]);
            for (uint32_t q = out[x] & Bp; q; q &= q - 1) min_out = min(min_out, comp_id[__builtin_ctz(q)]);
            if (max_in < min_out) Scond |= (1u << x);
        }
        return Bp | Scond;
    }
    bool reduces_lane71_15split(const uint32_t C[5]) const {
        for (int m = 0; m < 5; ++m) {
            int rem[4], idx = 0;
            for (int c = 0; c < 5; ++c) if (c != m) rem[idx++] = c;
            int pairs[3][4] = {{rem[0],rem[1],rem[2],rem[3]},{rem[0],rem[2],rem[1],rem[3]},{rem[0],rem[3],rem[1],rem[2]}};
            for (int p = 0; p < 3; ++p) {
                uint32_t c0 = C[pairs[p][0]], c1 = C[pairs[p][1]];
                uint32_t c2 = C[pairs[p][2]], c3 = C[pairs[p][3]];
                uint32_t A1 = c0 | c1, A2 = c2 | c3;
                bool all_sh = true;
                for (uint32_t t = C[m]; t; t &= t - 1) {
                    int x = __builtin_ctz(t);
                    uint32_t nb = out[x] | in[x];
                    bool to1 = ((nb & c0) == 0) || ((nb & c1) == 0) || ((in[x] & A1) == 0) || ((out[x] & A1) == 0);
                    bool to2 = ((nb & c2) == 0) || ((nb & c3) == 0) || ((in[x] & A2) == 0) || ((out[x] & A2) == 0);
                    if (!to1 && !to2) { all_sh = false; break; }
                }
                if (all_sh) return true;
            }
        }
        return false;
    }
    bool reduces_twostage_15split(const uint32_t C[5]) const {
        for (int m = 0; m < 5; ++m) {
            int rem[4], idx = 0;
            for (int c = 0; c < 5; ++c) if (c != m) rem[idx++] = c;
            int pairs[3][4] = {{rem[0],rem[1],rem[2],rem[3]},{rem[0],rem[2],rem[1],rem[3]},{rem[0],rem[3],rem[1],rem[2]}};
            for (int p = 0; p < 3; ++p) {
                uint32_t c0 = C[pairs[p][0]], c1 = C[pairs[p][1]];
                uint32_t c2 = C[pairs[p][2]], c3 = C[pairs[p][3]];
                uint32_t A1_new = two_stage_shift(c0, c1, C[m]);
                uint32_t R_left = C[m] & ~A1_new;
                uint32_t A2_new = two_stage_shift(c2, c3, R_left);
                if ((R_left & ~A2_new) == 0) return true;
                // Also try other order (A2 first, then A1)
                uint32_t A2_b = two_stage_shift(c2, c3, C[m]);
                uint32_t R_left_b = C[m] & ~A2_b;
                uint32_t A1_b = two_stage_shift(c0, c1, R_left_b);
                if ((R_left_b & ~A1_b) == 0) return true;
            }
        }
        return false;
    }
};

int main() {
    mt19937_64 rng(55555);
    cout << "=== Part 1: Exact All-Subsets OKP Verification of Two-Stage Fixed-Condensation-Order Shift (20,000 random ori+dig) ===\n";
    int verified = 0, failed = 0, nontrivial_cond = 0;
    for (int t = 0; t < 20000; ++t) {
        int n = 6 + (rng() % 6); // n = 6..11
        Digraph D(n);
        vector<int> col(n);
        for (int i = 0; i < n; ++i) col[i] = rng() % 3; // C0, C1, R
        uint32_t C0 = 0, C1 = 0, R = 0;
        for (int i = 0; i < n; ++i) {
            if (col[i] == 0) C0 |= (1u << i);
            else if (col[i] == 1) C1 |= (1u << i);
            else R |= (1u << i);
        }
        double p = 0.25 + 0.65 * ((double)(rng() % 100) / 100.0);
        bool dig = (t % 2 == 0);
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                if (col[i] != col[j] && ((double)(rng() % 10000) / 10000.0) < p) {
                    if (dig && (rng() % 5 == 0)) { D.add(i, j); D.add(j, i); }
                    else if (rng() & 1) D.add(i, j);
                    else D.add(j, i);
                }
        uint32_t shifted = D.two_stage_shift(C0, C1, R);
        // Count how many vertices in shifted \ (C0|C1) were NOT in Lane 71's 4-way shift
        uint32_t A = C0 | C1;
        uint32_t added = shifted & ~A;
        for (uint32_t u = added; u; u &= u - 1) {
            int x = __builtin_ctz(u);
            uint32_t nb = D.out[x] | D.in[x];
            bool l71 = ((nb & C0) == 0) || ((nb & C1) == 0) || ((D.in[x] & A) == 0) || ((D.out[x] & A) == 0);
            if (!l71) { nontrivial_cond++; break; }
        }
        if (D.is_okp_exact(shifted)) verified++;
        else failed++;
    }
    cout << "Verified OKP: " << verified << "/20000, failed=" << failed
         << " (instances with strictly-beyond-Lane-71 condensation-cut vertices: " << nontrivial_cond << ")\n";

    cout << "\n=== Part 2: Benchmark Lane 71 4-Way Shift vs Two-Stage Condensation-Cut Shift on Random 5-Col (n=10, 12, 15) ===\n";
    for (int n : {10, 12, 15}) {
        for (double p : {0.35, 0.50, 0.65, 0.80}) {
            int sf = 0, l71 = 0, ts = 0;
            for (int t = 0; t < 2000; ++t) {
                vector<int> col(n);
                for (int i = 0; i < 5; ++i) col[i] = i;
                for (int i = 5; i < n; ++i) col[i] = rng() % 5;
                uint32_t C[5] = {};
                for (int i = 0; i < n; ++i) C[col[i]] |= (1u << i);
                Digraph D(n);
                for (int i = 0; i < n; ++i)
                    for (int j = i + 1; j < n; ++j)
                        if (col[i] != col[j] && ((double)(rng() % 10000) / 10000.0) < p) {
                            if (rng() & 1) D.add(i, j); else D.add(j, i);
                        }
                if (!D.source_free()) continue;
                sf++;
                if (D.reduces_lane71_15split(C)) l71++;
                if (D.reduces_twostage_15split(C)) ts++;
            }
            cout << "n=" << n << " p=" << fixed << setprecision(2) << p
                 << ": sf=" << sf
                 << " Lane71=" << l71 << " (" << setprecision(1) << (100.0*l71/max(1,sf)) << "%)"
                 << " TwoStage=" << ts << " (" << (100.0*ts/max(1,sf)) << "%)"
                 << " [closed " << (ts - l71) << "/" << (sf - l71) << " of Lane71-irred!]\n";
        }
    }
    return 0;
}
