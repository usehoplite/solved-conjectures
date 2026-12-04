#include <bits/stdc++.h>
using namespace std;

// Fast C++17 adversarial attacker on Oriented A5-pruned(opt-IS)
// Evaluates BOTH uniform w AND optimal non-uniform w in Delta(Q) via exact/FP LP!
// Uses bitmasks up to n <= 24.

struct Digraph {
    int n;
    uint32_t adj[24];
    uint32_t Q_mask;
};

static inline uint32_t out_mask(int n, const uint32_t* adj, uint32_t S) {
    uint32_t res = 0;
    while (S) {
        int u = __builtin_ctz(S);
        res |= adj[u];
        S &= S - 1;
    }
    return res;
}

// Enumerate all QKs of induced subgraph on `sub_mask` (returned in original vertex bits)
void enum_qks_induced(int n, const uint32_t* adj, uint32_t sub_mask, vector<uint32_t>& out_qks, int cap = 20000) {
    int verts[24], k = 0;
    uint32_t m = sub_mask;
    while (m) {
        int u = __builtin_ctz(m);
        verts[k++] = u;
        m &= m - 1;
    }
    if (k == 0) { out_qks.push_back(0); return; }
    uint32_t sub_adj[24] = {};
    uint32_t n2[24] = {};
    uint32_t undir[24] = {};
    for (int i = 0; i < k; ++i) {
        uint32_t a = adj[verts[i]] & sub_mask;
        for (int j = 0; j < k; ++j) {
            if ((a >> verts[j]) & 1) sub_adj[i] |= (1u << j);
        }
    }
    for (int i = 0; i < k; ++i) {
        uint32_t o = sub_adj[i];
        uint32_t r = (1u << i) | o;
        while (o) {
            int j = __builtin_ctz(o);
            r |= sub_adj[j];
            o &= o - 1;
        }
        n2[i] = r;
        for (int j = 0; j < k; ++j) {
            if (((sub_adj[i] >> j) & 1) || ((sub_adj[j] >> i) & 1))
                undir[i] |= (1u << j);
        }
    }
    uint32_t full = (1u << k) - 1;
    // Order vertices by fewest in-neighbors (sources first!)
    int in_deg[24] = {};
    for (int i = 0; i < k; ++i) {
        uint32_t o = sub_adj[i];
        while (o) { int j = __builtin_ctz(o); in_deg[j]++; o &= o - 1; }
    }
    int order[24];
    iota(order, order + k, 0);
    sort(order, order + k, [&](int a, int b) { return in_deg[a] < in_deg[b]; });

    // Precompute suffix coverage masks
    function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t dom, uint32_t forb) {
        if ((int)out_qks.size() >= cap) return;
        if (dom == full) {
            uint32_t orig = 0;
            uint32_t c = cur;
            while (c) { int i = __builtin_ctz(c); orig |= (1u << verts[i]); c &= c - 1; }
            out_qks.push_back(orig);
            return;
        }
        if (idx == k) return;
        uint32_t rem_cov = dom;
        for (int t = idx; t < k; ++t) {
            int u = order[t];
            if (!((forb >> u) & 1)) rem_cov |= n2[u];
        }
        if (rem_cov != full) return;
        int u = order[idx];
        // If u is a source of remaining graph (no in-neighbor among remaining non-forbidden? Actually if in_deg[u]==0 and not forbidden, u MUST be included!)
        if (!((forb >> u) & 1)) {
            dfs(idx + 1, cur | (1u << u), dom | n2[u], forb | undir[u] | (1u << u));
            if (in_deg[u] == 0) return; // source MUST be in every QK!
        }
        dfs(idx + 1, cur, dom, forb);
    };
    dfs(0, 0, 0, 0);
}

// Compute game value max_{w in Delta(m)} min_j sum_i w_i A[i][j] using simplex (double, verified in Python if > 0.499)
double solve_game_val(int m, const vector<uint32_t>& q_intersections, const int* q_verts) {
    // Deduplicate bitmasks of F cap Q (in 0..m-1 bits)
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
    // Remove dominated columns (if colA is subset of colB, colB is useless for minimizer)
    vector<uint32_t> min_cols;
    for (size_t i = 0; i < cols.size(); ++i) {
        bool dom = false;
        for (size_t j = 0; j < cols.size(); ++j) {
            if (i != j && (cols[j] & cols[i]) == cols[j]) { dom = true; break; }
        }
        if (!dom) min_cols.push_back(cols[i]);
    }
    int k = (int)min_cols.size();
    if (k == 0) return 1.0;
    // Standard simplex: max sum x_j s.t. A x <= 1, x >= 0
    int cols_tot = k + m + 1;
    vector<vector<double>> T(m + 1, vector<double>(cols_tot, 0.0));
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < k; ++j) T[i][j] = ((min_cols[j] >> i) & 1) ? 1.0 : 0.0;
        T[i][k + i] = 1.0;
        T[i][k + m] = 1.0;
    }
    for (int j = 0; j < k; ++j) T[m][j] = -1.0;
    for (int iter = 0; iter < 500; ++iter) {
        int enter = -1;
        double best_rc = -1e-9;
        for (int c = 0; c < k + m; ++c) {
            if (T[m][c] < best_rc) { best_rc = T[m][c]; enter = c; }
        }
        if (enter == -1) break;
        int leave = -1;
        double best_r = 1e18;
        for (int r = 0; r < m; ++r) {
            if (T[r][enter] > 1e-9) {
                double ratio = T[r][k + m] / T[r][enter];
                if (ratio < best_r - 1e-12) { best_r = ratio; leave = r; }
            }
        }
        if (leave == -1) break;
        double piv = T[leave][enter];
        for (int c = 0; c < cols_tot; ++c) T[leave][c] /= piv;
        for (int r = 0; r <= m; ++r) {
            if (r != leave && fabs(T[r][enter]) > 1e-12) {
                double f = T[r][enter];
                for (int c = 0; c < cols_tot; ++c) T[r][c] -= f * T[leave][c];
            }
        }
    }
    double max_sum = T[m][k + m];
    if (max_sum <= 1e-9) return 1.0;
    return 1.0 / max_sum;
}

// Evaluate A5-pruned(opt-IS) for a given (D, Q_mask): returns {opt_w_val, unif_val}
pair<double, double> eval_a5_pruned(int n, const uint32_t* adj, uint32_t Q_mask) {
    uint32_t full = (1u << n) - 1;
    uint32_t VmQ = full ^ Q_mask;
    int q_verts[24], q_cnt = 0;
    for (int i = 0; i < n; ++i) if ((Q_mask >> i) & 1) q_verts[q_cnt++] = i;

    // Precompute n2 of full graph D
    uint32_t n2[24] = {};
    for (int u = 0; u < n; ++u) {
        uint32_t o = adj[u];
        uint32_t r = (1u << u) | o;
        while (o) { int v = __builtin_ctz(o); r |= adj[v]; o &= o - 1; }
        n2[u] = r;
    }

    // Enumerate all nonempty IS S subseteq V\Q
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
                uint32_t orig = 0;
                uint32_t c = cur;
                while (c) { int j = __builtin_ctz(c); orig |= (1u << u_verts[j]); c &= c - 1; }
                is_list.push_back(orig);
            }
            return;
        }
        if (!((forb >> i) & 1)) dfs_is(i + 1, cur | (1u << i), forb | u_undir[i] | (1u << i));
        dfs_is(i + 1, cur, forb);
    };
    dfs_is(0, 0, 0);

    // Collect lifted sets L_S(Q')
    unordered_set<uint32_t> lifted_set;
    vector<uint32_t> qps;
    for (uint32_t S : is_list) {
        uint32_t closed_out = S | out_mask(n, adj, S);
        uint32_t H = full ^ closed_out;
        qps.clear();
        enum_qks_induced(n, adj, H, qps, 500);
        for (uint32_t Qp : qps) {
            uint32_t oQ = out_mask(n, adj, Qp);
            uint32_t L = Qp | (S & ~oQ);
            lifted_set.insert(L);
        }
    }

    // For each L in lifted_set, find minimal Q-subsets of L that still 2-dominate D
    // Notice: dropping non-Q vertices NEVER helps 2-domination and doesn't reduce w(F cap Q)!
    // So we ONLY need to consider subsets of L that keep ALL of L \ Q, and drop subsets of L cap Q!
    vector<uint32_t> cand_F_Q;
    int best_unif_cnt = q_cnt;
    for (uint32_t L : lifted_set) {
        uint32_t L_nonQ = L & ~Q_mask;
        uint32_t L_Q = L & Q_mask;
        uint32_t base_dom = 0;
        uint32_t t = L_nonQ;
        while (t) { int u = __builtin_ctz(t); base_dom |= n2[u]; t &= t - 1; }
        if (base_dom == full) {
            return {0.0, 0.0};
        }
        int lq_verts[24], lq_cnt = 0;
        t = L_Q;
        while (t) { int u = __builtin_ctz(t); lq_verts[lq_cnt++] = u; t &= t - 1; }
        // Enumerate minimal subsets of lq_verts covering full \ base_dom
        uint32_t need = full ^ base_dom;
        // Fast DFS over lq_verts
        function<void(int, uint32_t, uint32_t)> dfs_pr = [&](int idx, uint32_t chosen, uint32_t dom) {
            if ((dom & need) == need) {
                cand_F_Q.push_back(chosen);
                int pc = __builtin_popcount(chosen);
                if (pc < best_unif_cnt) best_unif_cnt = pc;
                return;
            }
            if (idx == lq_cnt) return;
            uint32_t rem = dom;
            for (int j = idx; j < lq_cnt; ++j) rem |= n2[lq_verts[j]];
            if ((rem & need) != need) return;
            // Try omitting first (to find smaller sets fast)
            dfs_pr(idx + 1, chosen, dom);
            dfs_pr(idx + 1, chosen | (1u << lq_verts[idx]), dom | n2[lq_verts[idx]]);
        };
        dfs_pr(0, 0, 0);
    }
    double unif_val = (double)best_unif_cnt / (double)q_cnt;
    double opt_val = solve_game_val(q_cnt, cand_F_Q, q_verts);
    return {opt_val, unif_val};
}

bool is_oriented_sf(int n, const uint32_t* adj, uint32_t Q_mask) {
    uint32_t in_has = 0;
    for (int u = 0; u < n; ++u) {
        if ((adj[u] >> u) & 1) return false;
        in_has |= adj[u];
        for (int v = u + 1; v < n; ++v) {
            if (((adj[u] >> v) & 1) && ((adj[v] >> u) & 1)) return false;
        }
        if (((Q_mask >> u) & 1) && (adj[u] & Q_mask)) return false;
    }
    return in_has == ((1u << n) - 1);
}

int main() {
    mt19937 rng(20261204);

    // 1. Test structured family: G6_A5 with digons replaced by C3's (n=12: U=9 (3 C3's with blowup arcs? Wait: blowup of C3 by C3!) + Q=3)
    // Wait: G6_A5 has 3 blobs in U, each blob is a C3, and between blobs?
    // If blob A -> blob B -> blob C -> blob A (oriented!), that's C3[C3]!
    // Let's test C3[C3] (9v) + Q (3v or 9v), and Paley_7^+ with random non-symmetric back-arcs + opt-w!
    {
        // Paley_7^+ with 500 random non-symmetric back-arc masks + opt-w!
        int m = 7, n = 14;
        uint32_t base_adj[24] = {};
        int qr[3] = {1, 2, 4};
        for (int i = 0; i < 7; ++i) {
            for (int d : qr) base_adj[i] |= (1u << ((i + d) % 7));
            base_adj[i] |= (1u << (7 + i));
        }
        uint32_t Qm = 0;
        for (int i = 0; i < 7; ++i) Qm |= (1u << (7 + i));
        double best_o = 0, best_u = 0;
        for (int t = 0; t < 400; ++t) {
            uint32_t adj[24];
            memcpy(adj, base_adj, sizeof(adj));
            double p = (t % 5 + 1) * 0.15;
            for (int q = 0; q < 7; ++q) {
                for (int u = 0; u < 7; ++u) {
                    if (u != q && uniform_real_distribution<>(0,1)(rng) < p) {
                        adj[7 + q] |= (1u << u);
                    }
                }
            }
            auto [ov, uv] = eval_a5_pruned(n, adj, Qm);
            if (ov > best_o) { best_o = ov; cout << "[Paley7+ rand back] new best opt-w=" << ov << " unif=" << uv << endl; }
            if (uv > best_u) best_u = uv;
        }
        cout << "Paley7+ 400 rand non-sym back-arcs: max opt-w=" << best_o << " max unif=" << best_u << endl;
    }

    // 2. SA attack on oriented A5-pruned(opt-IS) with opt-w for n = 7..13!
    for (int n : {7, 8, 9, 10, 11, 12, 13}) {
        double global_best = 0.0;
        uint32_t best_adj[24] = {};
        uint32_t best_Q = 0;
        for (int restart = 0; restart < 12; ++restart) {
            int q_sz = (n <= 8) ? 3 + (restart % 2) : (n / 2) - (restart % 2);
            if (q_sz < 3) q_sz = 3;
            int u_sz = n - q_sz;
            uint32_t Qm = 0;
            for (int i = u_sz; i < n; ++i) Qm |= (1u << i);
            uint32_t adj[24] = {};
            // Init U as dense oriented / tournament + matching to Q + sparse back-arcs
            for (int i = 0; i < u_sz; ++i)
                for (int j = i + 1; j < u_sz; ++j)
                    if (rng() % 10 < 8) {
                        if (rng() & 1) adj[i] |= (1u << j);
                        else adj[j] |= (1u << i);
                    }
            for (int q = u_sz; q < n; ++q) {
                int u0 = (q - u_sz) % u_sz;
                adj[u0] |= (1u << q);
                for (int u = 0; u < u_sz; ++u) {
                    if (u == u0) continue;
                    int r = rng() % 10;
                    if (r < 2) adj[u] |= (1u << q);
                    else if (r < 5) adj[q] |= (1u << u);
                }
            }
            // Fix sources
            for (int u = 0; u < u_sz; ++u) {
                bool has_in = false;
                for (int x = 0; x < n; ++x) if ((adj[x] >> u) & 1) has_in = true;
                if (!has_in) {
                    for (int x = 0; x < n; ++x) {
                        if (x != u && !((adj[u] >> x) & 1)) { adj[x] |= (1u << u); break; }
                    }
                }
            }
            if (!is_oriented_sf(n, adj, Qm)) continue;
            auto [cur_v, cur_u] = eval_a5_pruned(n, adj, Qm);
            double temp = 0.08;
            int steps = (n <= 10) ? 1200 : 600;
            for (int step = 0; step < steps; ++step) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if (((Qm >> u) & 1) && ((Qm >> v) & 1)) continue;
                uint32_t old_u = adj[u], old_v = adj[v];
                int state = (((adj[u] >> v) & 1) ? 1 : 0) + (((adj[v] >> u) & 1) ? 2 : 0);
                // Oriented states: 0 (none), 1 (u->v), 2 (v->u)
                int ns = (state + 1 + (rng() % 2)) % 3;
                adj[u] &= ~(1u << v); adj[v] &= ~(1u << u);
                if (ns == 1) adj[u] |= (1u << v);
                else if (ns == 2) adj[v] |= (1u << u);
                if (!is_oriented_sf(n, adj, Qm)) { adj[u] = old_u; adj[v] = old_v; continue; }
                auto [nv, nu] = eval_a5_pruned(n, adj, Qm);
                if (nv >= cur_v || uniform_real_distribution<>(0,1)(rng) < exp((nv - cur_v) / temp)) {
                    cur_v = nv; cur_u = nu;
                    if (nv > global_best + 1e-9) {
                        global_best = nv;
                        memcpy(best_adj, adj, sizeof(adj));
                        best_Q = Qm;
                        if (nv > 0.500001) {
                            cout << "!!! COUNTEREXAMPLE FOUND at n=" << n << " |Q|=" << q_sz << " val=" << nv << " unif=" << nu << endl;
                            for (int i = 0; i < n; ++i) cout << "  adj[" << i << "]=" << adj[i] << "\n";
                            return 0;
                        }
                    }
                } else {
                    adj[u] = old_u; adj[v] = old_v;
                }
                temp *= 0.997;
            }
        }
        cout << "SA n=" << n << ": best opt-w A5-pruned(opt-IS) = " << fixed << setprecision(6) << global_best << endl;
    }
    return 0;
}
