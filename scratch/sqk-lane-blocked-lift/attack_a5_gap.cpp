#include <bits/stdc++.h>
using namespace std;

// Maximize GAP = val_{A5-pruned(opt-IS)}(D; Q) - val_{FSQK}(D; Q) on oriented source-free digraphs!
// Also track max val_{A5-pruned(opt-IS)} directly.

static inline uint32_t out_mask(const uint32_t* adj, uint32_t S) {
    uint32_t res = 0;
    while (S) { int u = __builtin_ctz(S); res |= adj[u]; S &= S - 1; }
    return res;
}

void enum_qks_induced(int n, const uint32_t* adj, uint32_t sub_mask, vector<uint32_t>& out_qks, int cap = 2000) {
    int verts[24], k = 0;
    uint32_t m = sub_mask;
    while (m) { verts[k++] = __builtin_ctz(m); m &= m - 1; }
    if (k == 0) { out_qks.push_back(0); return; }
    uint32_t sub_adj[24] = {}, n2[24] = {}, undir[24] = {};
    int in_deg[24] = {};
    for (int i = 0; i < k; ++i) {
        uint32_t a = adj[verts[i]] & sub_mask;
        for (int j = 0; j < k; ++j) if ((a >> verts[j]) & 1) { sub_adj[i] |= (1u << j); in_deg[j]++; }
    }
    for (int i = 0; i < k; ++i) {
        uint32_t o = sub_adj[i], r = (1u << i) | o;
        while (o) { int j = __builtin_ctz(o); r |= sub_adj[j]; o &= o - 1; }
        n2[i] = r;
        for (int j = 0; j < k; ++j)
            if (((sub_adj[i] >> j) & 1) || ((sub_adj[j] >> i) & 1)) undir[i] |= (1u << j);
    }
    uint32_t full = (1u << k) - 1;
    int order[24]; iota(order, order + k, 0);
    sort(order, order + k, [&](int a, int b) { return in_deg[a] < in_deg[b]; });
    function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t dom, uint32_t forb) {
        if ((int)out_qks.size() >= cap) return;
        if (dom == full) {
            uint32_t orig = 0, c = cur;
            while (c) { int i = __builtin_ctz(c); orig |= (1u << verts[i]); c &= c - 1; }
            out_qks.push_back(orig);
            return;
        }
        if (idx == k) return;
        uint32_t rem = dom;
        for (int t = idx; t < k; ++t) { int u = order[t]; if (!((forb >> u) & 1)) rem |= n2[u]; }
        if (rem != full) return;
        int u = order[idx];
        if (!((forb >> u) & 1)) {
            dfs(idx + 1, cur | (1u << u), dom | n2[u], forb | undir[u] | (1u << u));
            if (in_deg[u] == 0) return;
        }
        dfs(idx + 1, cur, dom, forb);
    };
    dfs(0, 0, 0, 0);
}

double solve_game_val(int m, const vector<uint32_t>& q_intersections, const int* q_verts) {
    vector<uint32_t> cols;
    cols.reserve(q_intersections.size());
    for (uint32_t f : q_intersections) {
        uint32_t col = 0;
        for (int i = 0; i < m; ++i) if ((f >> q_verts[i]) & 1) col |= (1u << i);
        if (col == 0) return 0.0;
        cols.push_back(col);
    }
    sort(cols.begin(), cols.end());
    cols.erase(unique(cols.begin(), cols.end()), cols.end());
    vector<uint32_t> min_cols;
    for (size_t i = 0; i < cols.size(); ++i) {
        bool dom = false;
        for (size_t j = 0; j < cols.size(); ++j)
            if (i != j && (cols[j] & cols[i]) == cols[j]) { dom = true; break; }
        if (!dom) min_cols.push_back(cols[i]);
    }
    int k = (int)min_cols.size();
    if (k == 0) return 1.0;
    int cols_tot = k + m + 1;
    vector<vector<double>> T(m + 1, vector<double>(cols_tot, 0.0));
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < k; ++j) T[i][j] = ((min_cols[j] >> i) & 1) ? 1.0 : 0.0;
        T[i][k + i] = 1.0; T[i][k + m] = 1.0;
    }
    for (int j = 0; j < k; ++j) T[m][j] = -1.0;
    for (int iter = 0; iter < 500; ++iter) {
        int enter = -1; double best_rc = -1e-9;
        for (int c = 0; c < k + m; ++c) if (T[m][c] < best_rc) { best_rc = T[m][c]; enter = c; }
        if (enter == -1) break;
        int leave = -1; double best_r = 1e18;
        for (int r = 0; r < m; ++r) if (T[r][enter] > 1e-9) {
            double ratio = T[r][k + m] / T[r][enter];
            if (ratio < best_r - 1e-12) { best_r = ratio; leave = r; }
        }
        if (leave == -1) break;
        double piv = T[leave][enter];
        for (int c = 0; c < cols_tot; ++c) T[leave][c] /= piv;
        for (int r = 0; r <= m; ++r) if (r != leave && fabs(T[r][enter]) > 1e-12) {
            double f = T[r][enter];
            for (int c = 0; c < cols_tot; ++c) T[r][c] -= f * T[leave][c];
        }
    }
    double max_sum = T[m][k + m];
    return (max_sum <= 1e-9) ? 1.0 : (1.0 / max_sum);
}

struct EvalRes {
    double a5_val;
    double fsqk_val;
};

EvalRes eval_both(int n, const uint32_t* adj, uint32_t Q_mask) {
    uint32_t full = (1u << n) - 1;
    uint32_t VmQ = full ^ Q_mask;
    int q_verts[24], q_cnt = 0;
    for (int i = 0; i < n; ++i) if ((Q_mask >> i) & 1) q_verts[q_cnt++] = i;

    vector<uint32_t> all_qks;
    enum_qks_induced(n, adj, full, all_qks, 3000);
    double fsqk_v = solve_game_val(q_cnt, all_qks, q_verts);

    uint32_t n2[24] = {};
    for (int u = 0; u < n; ++u) {
        uint32_t o = adj[u], r = (1u << u) | o;
        while (o) { int v = __builtin_ctz(o); r |= adj[v]; o &= o - 1; }
        n2[u] = r;
    }
    int u_verts[24], u_cnt = 0;
    for (int i = 0; i < n; ++i) if ((VmQ >> i) & 1) u_verts[u_cnt++] = i;
    uint32_t u_undir[24] = {};
    for (int i = 0; i < u_cnt; ++i)
        for (int j = 0; j < u_cnt; ++j)
            if (i != j && (((adj[u_verts[i]] >> u_verts[j]) & 1) || ((adj[u_verts[j]] >> u_verts[i]) & 1)))
                u_undir[i] |= (1u << j);
    vector<uint32_t> is_list;
    function<void(int, uint32_t, uint32_t)> dfs_is = [&](int i, uint32_t cur, uint32_t forb) {
        if (i == u_cnt) {
            if (cur) {
                uint32_t orig = 0, c = cur;
                while (c) { int j = __builtin_ctz(c); orig |= (1u << u_verts[j]); c &= c - 1; }
                is_list.push_back(orig);
            }
            return;
        }
        if (!((forb >> i) & 1)) dfs_is(i + 1, cur | (1u << i), forb | u_undir[i] | (1u << i));
        dfs_is(i + 1, cur, forb);
    };
    dfs_is(0, 0, 0);

    unordered_set<uint32_t> lifted_set;
    vector<uint32_t> qps;
    for (uint32_t S : is_list) {
        uint32_t H = full ^ (S | out_mask(adj, S));
        qps.clear();
        enum_qks_induced(n, adj, H, qps, 500);
        for (uint32_t Qp : qps) {
            uint32_t L = Qp | (S & ~out_mask(adj, Qp));
            lifted_set.insert(L);
        }
    }
    vector<uint32_t> cand_F_Q;
    for (uint32_t F : all_qks) {
        for (uint32_t L : lifted_set) {
            if ((F & L) == F) { cand_F_Q.push_back(F); break; }
        }
    }
    double a5_v = solve_game_val(q_cnt, cand_F_Q, q_verts);
    return {a5_v, fsqk_v};
}

bool is_oriented_sf(int n, const uint32_t* adj, uint32_t Q_mask) {
    uint32_t in_has = 0;
    for (int u = 0; u < n; ++u) {
        if ((adj[u] >> u) & 1) return false;
        in_has |= adj[u];
        for (int v = u + 1; v < n; ++v)
            if (((adj[u] >> v) & 1) && ((adj[v] >> u) & 1)) return false;
        if (((Q_mask >> u) & 1) && (adj[u] & Q_mask)) return false;
    }
    return in_has == ((1u << n) - 1);
}

int main() {
    mt19937 rng(424242);
    for (int n : {6, 7, 8, 9, 10, 11}) {
        double best_gap = -1.0, best_a5 = 0.0;
        double best_gap_a5 = 0.0, best_gap_fsqk = 0.0;
        uint32_t best_adj[24] = {};
        uint32_t best_Qm = 0;
        for (int r = 0; r < 20; ++r) {
            int q_sz = 3 + (r % max(1, min(4, n - 4)));
            int u_sz = n - q_sz;
            uint32_t Qm = 0;
            for (int i = u_sz; i < n; ++i) Qm |= (1u << i);
            uint32_t adj[24] = {};
            for (int i = 0; i < u_sz; ++i)
                for (int j = i + 1; j < u_sz; ++j)
                    if (rng() % 10 < 7) {
                        if (rng() & 1) adj[i] |= (1u << j);
                        else adj[j] |= (1u << i);
                    }
            for (int q = u_sz; q < n; ++q) {
                int u0 = (q - u_sz) % u_sz;
                adj[u0] |= (1u << q);
                for (int u = 0; u < u_sz; ++u) {
                    if (u == u0) continue;
                    int x = rng() % 10;
                    if (x < 2) adj[u] |= (1u << q);
                    else if (x < 6) adj[q] |= (1u << u);
                }
            }
            for (int u = 0; u < u_sz; ++u) {
                bool has_in = false;
                for (int x = 0; x < n; ++x) if ((adj[x] >> u) & 1) has_in = true;
                if (!has_in) {
                    for (int x = 0; x < n; ++x)
                        if (x != u && !((adj[u] >> x) & 1)) { adj[x] |= (1u << u); break; }
                }
            }
            if (!is_oriented_sf(n, adj, Qm)) continue;
            auto cur = eval_both(n, adj, Qm);
            double cur_obj = (cur.a5_val - cur.fsqk_val) + 0.3 * cur.a5_val;
            double temp = 0.06;
            int steps = (n <= 9) ? 1000 : 500;
            for (int s = 0; s < steps; ++s) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if (((Qm >> u) & 1) && ((Qm >> v) & 1)) continue;
                uint32_t ou = adj[u], ov = adj[v];
                int st = (((adj[u] >> v) & 1) ? 1 : 0) + (((adj[v] >> u) & 1) ? 2 : 0);
                int ns = (st + 1 + (rng() % 2)) % 3;
                adj[u] &= ~(1u << v); adj[v] &= ~(1u << u);
                if (ns == 1) adj[u] |= (1u << v);
                else if (ns == 2) adj[v] |= (1u << u);
                if (!is_oriented_sf(n, adj, Qm)) { adj[u] = ou; adj[v] = ov; continue; }
                auto nxt = eval_both(n, adj, Qm);
                double nxt_obj = (nxt.a5_val - nxt.fsqk_val) + 0.3 * nxt.a5_val;
                if (nxt_obj >= cur_obj - 1e-12 || uniform_real_distribution<>(0,1)(rng) < exp((nxt_obj - cur_obj) / temp)) {
                    cur = nxt; cur_obj = nxt_obj;
                    double gap = cur.a5_val - cur.fsqk_val;
                    if (cur.a5_val > best_a5) best_a5 = cur.a5_val;
                    if (gap > best_gap + 1e-9 || (fabs(gap - best_gap) < 1e-9 && cur.a5_val > best_gap_a5)) {
                        best_gap = gap; best_gap_a5 = cur.a5_val; best_gap_fsqk = cur.fsqk_val;
                        memcpy(best_adj, adj, sizeof(adj)); best_Qm = Qm;
                    }
                    if (cur.a5_val > 0.500001) {
                        cout << "!!! ORIENTED A5-PRUNED COUNTEREXAMPLE at n=" << n << " a5=" << cur.a5_val << " fsqk=" << cur.fsqk_val << " Qm=" << Qm << endl;
                        for (int i = 0; i < n; ++i) cout << "  adj[" << i << "]=" << adj[i] << "\n";
                        return 0;
                    }
                } else {
                    adj[u] = ou; adj[v] = ov;
                }
                temp *= 0.996;
            }
        }
        cout << "n=" << n << ": max_gap=" << fixed << setprecision(6) << best_gap
             << " (a5=" << best_gap_a5 << ", fsqk=" << best_gap_fsqk << "), max_a5=" << best_a5 << endl;
        if (best_gap > 1e-6) {
            cout << "  gap witness Qm=" << best_Qm << " adj:";
            for (int i = 0; i < n; ++i) cout << " " << best_adj[i];
            cout << endl;
        }
    }
    return 0;
}
