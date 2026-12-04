#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
    bool source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    uint64_t Nplus_closed(uint64_t S) const {
        uint64_t res = S, tmp = S;
        while (tmp) {
            int u = __builtin_ctzll(tmp);
            res |= out[u];
            tmp &= tmp - 1;
        }
        return res;
    }
    uint64_t Nplus_open(uint64_t S) const {
        uint64_t res = 0, tmp = S;
        while (tmp) {
            int u = __builtin_ctzll(tmp);
            res |= out[u];
            tmp &= tmp - 1;
        }
        return res;
    }
    bool has_out_kernel(uint64_t mask) const {
        if (mask == 0) return true;
        function<bool(uint64_t, uint64_t)> dfs = [&](uint64_t needed, uint64_t allowed) -> bool {
            if (needed == 0) return true;
            int bv = -1, bd = 100;
            uint64_t t = needed;
            while (t) {
                int v = __builtin_ctzll(t);
                uint64_t doms = ((1ULL << v) | in[v]) & allowed;
                int d = __builtin_popcountll(doms);
                if (d == 0) return false;
                if (d < bd) { bd = d; bv = v; if (d == 1) break; }
                t &= t - 1;
            }
            uint64_t doms = ((1ULL << bv) | in[bv]) & allowed;
            while (doms) {
                int u = __builtin_ctzll(doms);
                doms &= doms - 1;
                uint64_t new_needed = needed & ~((1ULL << u) | out[u]);
                uint64_t new_allowed = allowed & ~((1ULL << u) | out[u] | in[u]);
                if (dfs(new_needed, new_allowed)) return true;
            }
            return false;
        };
        return dfs(mask, mask);
    }

    bool no_odd_directed_cycle(uint64_t mask) const {
        uint64_t tmp = mask;
        while (tmp) {
            int s = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            uint64_t vis[2] = {1ULL << s, 0};
            uint64_t cur[2] = {1ULL << s, 0};
            while (cur[0] || cur[1]) {
                uint64_t nxt[2] = {0, 0};
                for (int p = 0; p < 2; ++p) {
                    uint64_t q = cur[p];
                    while (q) {
                        int u = __builtin_ctzll(q);
                        q &= q - 1;
                        uint64_t to = out[u] & mask;
                        if (p == 0 && ((to >> s) & 1ULL)) return false;
                        uint64_t fresh = to & ~vis[1 - p];
                        vis[1 - p] |= fresh;
                        nxt[1 - p] |= fresh;
                    }
                }
                cur[0] = nxt[0]; cur[1] = nxt[1];
            }
        }
        return true;
    }

    bool is_okp(uint64_t mask) const {
        if (no_odd_directed_cycle(mask)) return true;
        int verts[64], k = 0;
        for (int i = 0; i < n; ++i) if ((mask >> i) & 1ULL) verts[k++] = i;
        if (k > 15) return false;
        for (int sub = 1; sub < (1 << k); ++sub) {
            uint64_t m = 0;
            for (int j = 0; j < k; ++j) if ((sub >> j) & 1) m |= (1ULL << verts[j]);
            if (!has_out_kernel(m)) return false;
        }
        return true;
    }

    bool is_15_split_irreducible(const vector<int>& col) const {
        uint64_t C[5] = {0,0,0,0,0};
        for (int i = 0; i < n; ++i) C[col[i]] |= (1ULL << i);
        for (int m = 0; m < 5; ++m) {
            int rem[4], idx = 0;
            for (int c = 0; c < 5; ++c) if (c != m) rem[idx++] = c;
            int pairs[3][4] = {
                {rem[0], rem[1], rem[2], rem[3]},
                {rem[0], rem[2], rem[1], rem[3]},
                {rem[0], rem[3], rem[1], rem[2]}
            };
            for (int p = 0; p < 3; ++p) {
                uint64_t A1 = C[pairs[p][0]] | C[pairs[p][1]];
                uint64_t A2 = C[pairs[p][2]] | C[pairs[p][3]];
                uint64_t c0 = C[pairs[p][0]], c1 = C[pairs[p][1]];
                uint64_t c2 = C[pairs[p][2]], c3 = C[pairs[p][3]];
                bool all_shifted = true;
                uint64_t tmp = C[m];
                while (tmp) {
                    int x = __builtin_ctzll(tmp);
                    tmp &= tmp - 1;
                    uint64_t nb = out[x] | in[x];
                    bool to_A1 = ((nb & c0) == 0) || ((nb & c1) == 0) || ((in[x] & A1) == 0) || ((out[x] & A1) == 0);
                    bool to_A2 = ((nb & c2) == 0) || ((nb & c3) == 0) || ((in[x] & A2) == 0) || ((out[x] & A2) == 0);
                    if (!to_A1 && !to_A2) { all_shifted = false; break; }
                }
                if (all_shifted) return false;
            }
        }
        return true;
    }

    bool reduces_by_seq_no_odd_cycle(const vector<int>& col) const {
        uint64_t C[5] = {0,0,0,0,0};
        for (int i = 0; i < n; ++i) C[col[i]] |= (1ULL << i);
        for (int m = 0; m < 5; ++m) {
            int rem[4], idx = 0;
            for (int c = 0; c < 5; ++c) if (c != m) rem[idx++] = c;
            int pairs[3][4] = {
                {rem[0], rem[1], rem[2], rem[3]},
                {rem[0], rem[2], rem[1], rem[3]},
                {rem[0], rem[3], rem[1], rem[2]}
            };
            for (int p = 0; p < 3; ++p) {
                uint64_t A1 = C[pairs[p][0]] | C[pairs[p][1]];
                uint64_t A2 = C[pairs[p][2]] | C[pairs[p][3]];
                uint64_t R = C[m];
                bool progress = true;
                while (progress && R) {
                    progress = false;
                    uint64_t tmp = R;
                    while (tmp) {
                        int x = __builtin_ctzll(tmp);
                        tmp &= tmp - 1;
                        if (no_odd_directed_cycle(A1 | (1ULL << x))) {
                            A1 |= (1ULL << x); R &= ~(1ULL << x); progress = true;
                        } else if (no_odd_directed_cycle(A2 | (1ULL << x))) {
                            A2 |= (1ULL << x); R &= ~(1ULL << x); progress = true;
                        }
                    }
                }
                if (R == 0) return true;
            }
        }
        return false;
    }

    bool reduces_by_seq_okp(const vector<int>& col) const {
        uint64_t C[5] = {0,0,0,0,0};
        for (int i = 0; i < n; ++i) C[col[i]] |= (1ULL << i);
        for (int m = 0; m < 5; ++m) {
            int rem[4], idx = 0;
            for (int c = 0; c < 5; ++c) if (c != m) rem[idx++] = c;
            int pairs[3][4] = {
                {rem[0], rem[1], rem[2], rem[3]},
                {rem[0], rem[2], rem[1], rem[3]},
                {rem[0], rem[3], rem[1], rem[2]}
            };
            for (int p = 0; p < 3; ++p) {
                uint64_t A1 = C[pairs[p][0]] | C[pairs[p][1]];
                uint64_t A2 = C[pairs[p][2]] | C[pairs[p][3]];
                uint64_t R = C[m];
                bool progress = true;
                while (progress && R) {
                    progress = false;
                    uint64_t tmp = R;
                    while (tmp) {
                        int x = __builtin_ctzll(tmp);
                        tmp &= tmp - 1;
                        if (is_okp(A1 | (1ULL << x))) {
                            A1 |= (1ULL << x); R &= ~(1ULL << x); progress = true;
                        } else if (is_okp(A2 | (1ULL << x))) {
                            A2 |= (1ULL << x); R &= ~(1ULL << x); progress = true;
                        }
                    }
                }
                if (R == 0) return true;
            }
        }
        return false;
    }

    bool class_dom_semicomplete_sf(const vector<int>& col) const {
        uint64_t C[5] = {0,0,0,0,0};
        for (int i = 0; i < n; ++i) C[col[i]] |= (1ULL << i);
        int dom[5][5] = {};
        for (int i = 0; i < 5; ++i) {
            uint64_t np = Nplus_open(C[i]);
            for (int j = 0; j < 5; ++j) {
                if (i == j) continue;
                if ((C[j] & np) == C[j]) dom[i][j] = 1;
            }
        }
        for (int i = 0; i < 5; ++i) {
            int indeg = 0;
            for (int j = 0; j < 5; ++j) if (i != j && dom[j][i]) indeg++;
            if (indeg == 0) return false;
            for (int j = i + 1; j < 5; ++j)
                if (!dom[i][j] && !dom[j][i]) return false;
        }
        return true;
    }

    vector<uint64_t> all_qks() const {
        vector<uint64_t> res;
        uint64_t full = (1ULL << n) - 1;
        function<void(int, uint64_t, uint64_t)> dfs = [&](int idx, uint64_t S, uint64_t banned) {
            if (idx == n) {
                uint64_t d1 = Nplus_closed(S);
                uint64_t d2 = Nplus_closed(d1);
                if (d2 == full) res.push_back(S);
                return;
            }
            dfs(idx + 1, S, banned);
            if (!((banned >> idx) & 1ULL)) {
                dfs(idx + 1, S | (1ULL << idx), banned | out[idx] | in[idx]);
            }
        };
        dfs(0, 0, 0);
        return res;
    }
};

int main() {
    mt19937_64 rng(42);
    cout << "=== Part 1: Minimal Non-Complete 15-Split-Irreducible 5-Colorable Digraphs (ok=0) ===\n";
    for (int n = 5; n <= 10; ++n) {
        int found_irred = 0, found_noncomp = 0, found_nook = 0, found_noncomp_nook = 0;
        int reduced_noodd = 0, reduced_okp = 0, closed_classdom = 0;
        int trials = (n <= 8 ? 50000 : 20000);
        int min_arcs_noncomp_nook = 999;
        int min_missing_edges = 999, max_missing_edges = -1;
        for (int t = 0; t < trials; ++t) {
            vector<int> col(n);
            for (int i = 0; i < 5; ++i) col[i] = i;
            for (int i = 5; i < n; ++i) col[i] = rng() % 5;
            Digraph D(n);
            double p_edge = 0.55 + 0.40 * ((double)(rng() % 100) / 100.0);
            int allow_digon = (t % 3 == 0);
            int missing = 0, arcs = 0;
            for (int i = 0; i < n; ++i) {
                for (int j = i + 1; j < n; ++j) {
                    if (col[i] == col[j]) continue;
                    double r = (double)(rng() % 10000) / 10000.0;
                    if (r < p_edge) {
                        if (allow_digon && (rng() % 5 == 0)) {
                            D.add_arc(i, j); D.add_arc(j, i); arcs += 2;
                        } else if (rng() & 1) {
                            D.add_arc(i, j); arcs++;
                        } else {
                            D.add_arc(j, i); arcs++;
                        }
                    } else {
                        missing++;
                    }
                }
            }
            if (!D.source_free()) continue;
            if (!D.is_15_split_irreducible(col)) continue;
            found_irred++;
            bool comp = (missing == 0);
            bool nook = !D.has_out_kernel((1ULL << n) - 1);
            if (!comp) found_noncomp++;
            if (nook) found_nook++;
            if (!comp && nook) {
                found_noncomp_nook++;
                if (arcs < min_arcs_noncomp_nook) min_arcs_noncomp_nook = arcs;
                if (missing < min_missing_edges) min_missing_edges = missing;
                if (missing > max_missing_edges) max_missing_edges = missing;
                if (D.reduces_by_seq_no_odd_cycle(col)) reduced_noodd++;
                if (n <= 9 && D.reduces_by_seq_okp(col)) reduced_okp++;
                if (D.class_dom_semicomplete_sf(col)) closed_classdom++;
            }
        }
        cout << "n=" << n << ": irred=" << found_irred
             << " noncomp=" << found_noncomp
             << " nook=" << found_nook
             << " noncomp+nook=" << found_noncomp_nook;
        if (found_noncomp_nook > 0) {
            cout << " | min_arcs=" << min_arcs_noncomp_nook
                 << " miss=[" << min_missing_edges << "," << max_missing_edges << "]"
                 << " seq_noOdd=" << reduced_noodd
                 << " seq_OKP=" << reduced_okp
                 << " classDom=" << closed_classdom;
        }
        cout << "\n";
    }

    cout << "\n=== Part 2: 4-Colorable + 1 Vertex (|C5|=1) Structural Check ===\n";
    for (int n = 5; n <= 11; ++n) {
        int tested = 0, irred_okp = 0;
        int has_disj_pc = 0, has_r_in_Q1_disj_pc = 0, has_r_in_neither = 0;
        int trials = (n <= 9 ? 15000 : 4000);
        for (int t = 0; t < trials; ++t) {
            vector<int> col(n);
            col[0] = 4;
            for (int i = 1; i < 5; ++i) col[i] = i - 1;
            for (int i = 5; i < n; ++i) col[i] = rng() % 4;
            Digraph D(n);
            double p_edge = 0.55 + 0.40 * ((double)(rng() % 100) / 100.0);
            int allow_digon = (t % 3 == 0);
            for (int i = 0; i < n; ++i) {
                for (int j = i + 1; j < n; ++j) {
                    if (col[i] == col[j]) continue;
                    double r = (double)(rng() % 10000) / 10000.0;
                    if (r < p_edge) {
                        if (allow_digon && (rng() % 5 == 0)) {
                            D.add_arc(i, j); D.add_arc(j, i);
                        } else if (rng() & 1) {
                            D.add_arc(i, j);
                        } else {
                            D.add_arc(j, i);
                        }
                    }
                }
            }
            if (!D.source_free()) continue;
            uint64_t C[4] = {0,0,0,0};
            for (int i = 1; i < n; ++i) C[col[i]] |= (1ULL << i);
            int pairs[3][4] = {{0,1,2,3},{0,2,1,3},{0,3,1,2}};
            bool irred = true;
            for (int p = 0; p < 3; ++p) {
                uint64_t A1 = C[pairs[p][0]] | C[pairs[p][1]];
                uint64_t A2 = C[pairs[p][2]] | C[pairs[p][3]];
                bool to1 = ((D.out[0] | D.in[0]) & C[pairs[p][0]]) == 0 || ((D.out[0] | D.in[0]) & C[pairs[p][1]]) == 0 || (D.in[0] & A1) == 0 || (D.out[0] & A1) == 0;
                bool to2 = ((D.out[0] | D.in[0]) & C[pairs[p][2]]) == 0 || ((D.out[0] | D.in[0]) & C[pairs[p][3]]) == 0 || (D.in[0] & A2) == 0 || (D.out[0] & A2) == 0;
                if (to1 || to2) { irred = false; break; }
            }
            if (!irred) continue;
            if (D.has_out_kernel((1ULL << n) - 1)) continue;
            tested++;
            bool okp_red = false;
            if (n <= 9) {
                for (int p = 0; p < 3; ++p) {
                    uint64_t A1 = C[pairs[p][0]] | C[pairs[p][1]];
                    uint64_t A2 = C[pairs[p][2]] | C[pairs[p][3]];
                    if (D.is_okp(A1 | 1ULL) || D.is_okp(A2 | 1ULL)) { okp_red = true; break; }
                }
            }
            if (!okp_red) irred_okp++;
            auto qks = D.all_qks();
            uint64_t full = (1ULL << n) - 1;
            bool ok_any = false, ok_r1 = false, ok_neither = false;
            for (size_t i = 0; i < qks.size(); ++i) {
                uint64_t c1 = D.Nplus_closed(qks[i]);
                for (size_t j = i + 1; j < qks.size(); ++j) {
                    if (qks[i] & qks[j]) continue;
                    if ((c1 | D.Nplus_closed(qks[j])) == full) {
                        ok_any = true;
                        if ((qks[i] & 1ULL) || (qks[j] & 1ULL)) ok_r1 = true;
                        else ok_neither = true;
                    }
                }
            }
            if (ok_any) has_disj_pc++;
            if (ok_r1) has_r_in_Q1_disj_pc++;
            if (ok_neither) has_r_in_neither++;
        }
        cout << "n=" << n << " (|C5|=1, 3-split-irred, ok=0): tested=" << tested
             << " irred_okp=" << irred_okp
             << " disj_pc=" << has_disj_pc
             << " (r_in_Q1=" << has_r_in_Q1_disj_pc
             << ", r_in_neither=" << has_r_in_neither << ")\n";
    }
    return 0;
}
