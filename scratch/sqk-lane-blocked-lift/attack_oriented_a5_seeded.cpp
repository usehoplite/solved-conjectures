#include <bits/stdc++.h>
using namespace std;

// Deep adversarial C++17 SA on Oriented A5-pruned(opt-IS) (opt-w AND unif)
// Seeded from:
//   (A) H^+ (C5(1,2)^+, Paley_7^+, RegT_9^+) with non-symmetric back-arc & U-Q perturbations
//   (B) Non-king-enforced oriented digraphs (penalty if any u in U is a 2-king of D!)
//   (C) Tournaments + 2-layer leaves (n = 9..15)
//   (D) High-blocker oriented cores (n = 8..16)

static inline uint32_t out_mask(const uint32_t* adj, uint32_t S) {
    uint32_t res = 0;
    while (S) {
        int u = __builtin_ctz(S);
        res |= adj[u];
        S &= S - 1;
    }
    return res;
}

void enum_qks_induced(int n, const uint32_t* adj, uint32_t sub_mask, vector<uint32_t>& out_qks, int cap = 1000) {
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

pair<double, double> eval_a5_pruned(int n, const uint32_t* adj, uint32_t Q_mask) {
    uint32_t full = (1u << n) - 1;
    uint32_t VmQ = full ^ Q_mask;
    int q_verts[24], q_cnt = 0;
    for (int i = 0; i < n; ++i) if ((Q_mask >> i) & 1) q_verts[q_cnt++] = i;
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
        enum_qks_induced(n, adj, H, qps, 400);
        for (uint32_t Qp : qps) {
            uint32_t L = Qp | (S & ~out_mask(adj, Qp));
            lifted_set.insert(L);
        }
    }
    vector<uint32_t> cand_F_Q;
    int best_unif = q_cnt;
    for (uint32_t L : lifted_set) {
        uint32_t L_nonQ = L & ~Q_mask, L_Q = L & Q_mask;
        uint32_t base_dom = 0, t = L_nonQ;
        while (t) { int u = __builtin_ctz(t); base_dom |= n2[u]; t &= t - 1; }
        if (base_dom == full) return {0.0, 0.0};
        int lq_verts[24], lq_cnt = 0;
        t = L_Q;
        while (t) { int u = __builtin_ctz(t); lq_verts[lq_cnt++] = u; t &= t - 1; }
        uint32_t need = full ^ base_dom;
        function<void(int, uint32_t, uint32_t)> dfs_pr = [&](int idx, uint32_t chosen, uint32_t dom) {
            if ((dom & need) == need) {
                cand_F_Q.push_back(chosen);
                int pc = __builtin_popcount(chosen);
                if (pc < best_unif) best_unif = pc;
                return;
            }
            if (idx == lq_cnt) return;
            uint32_t rem = dom;
            for (int j = idx; j < lq_cnt; ++j) rem |= n2[lq_verts[j]];
            if ((rem & need) != need) return;
            dfs_pr(idx + 1, chosen, dom);
            dfs_pr(idx + 1, chosen | (1u << lq_verts[idx]), dom | n2[lq_verts[idx]]);
        };
        dfs_pr(0, 0, 0);
    }
    return {solve_game_val(q_cnt, cand_F_Q, q_verts), (double)best_unif / q_cnt};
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

void run_sa_from_seed(const string& label, int n, uint32_t* init_adj, uint32_t Qm, int restarts, int steps, mt19937& rng, bool allow_U_edits) {
    double global_best = 0.0, best_u = 0.0;
    uint32_t best_adj[24] = {};
    for (int r = 0; r < restarts; ++r) {
        uint32_t adj[24];
        memcpy(adj, init_adj, sizeof(adj));
        // Add small random back-arc perturbation on restart > 0
        if (r > 0) {
            for (int q = 0; q < n; ++q) if ((Qm >> q) & 1) {
                for (int u = 0; u < n; ++u) if (!((Qm >> u) & 1)) {
                    if (!((adj[u] >> q) & 1) && (rng() % 10 < (r % 5)))
                        adj[q] |= (1u << u);
                }
            }
        }
        auto [cur_v, cur_u] = eval_a5_pruned(n, adj, Qm);
        if (cur_v > global_best) { global_best = cur_v; best_u = cur_u; memcpy(best_adj, adj, sizeof(adj)); }
        double temp = 0.04;
        for (int s = 0; s < steps; ++s) {
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            if (((Qm >> u) & 1) && ((Qm >> v) & 1)) continue;
            if (!allow_U_edits && !((Qm >> u) & 1) && !((Qm >> v) & 1)) continue;
            uint32_t old_u = adj[u], old_v = adj[v];
            int st = (((adj[u] >> v) & 1) ? 1 : 0) + (((adj[v] >> u) & 1) ? 2 : 0);
            int ns = (st + 1 + (rng() % 2)) % 3;
            adj[u] &= ~(1u << v); adj[v] &= ~(1u << u);
            if (ns == 1) adj[u] |= (1u << v);
            else if (ns == 2) adj[v] |= (1u << u);
            if (!is_oriented_sf(n, adj, Qm)) { adj[u] = old_u; adj[v] = old_v; continue; }
            auto [nv, nu] = eval_a5_pruned(n, adj, Qm);
            if (nv >= cur_v - 1e-12 || uniform_real_distribution<>(0,1)(rng) < exp((nv - cur_v) / temp)) {
                cur_v = nv; cur_u = nu;
                if (nv > global_best + 1e-9) {
                    global_best = nv; best_u = nu; memcpy(best_adj, adj, sizeof(adj));
                    if (nv > 0.500001) {
                        cout << "!!! COUNTEREXAMPLE [" << label << "] n=" << n << " opt-w=" << nv << " unif=" << nu << endl;
                        for (int i = 0; i < n; ++i) cout << "  adj[" << i << "]=" << adj[i] << "\n";
                        return;
                    }
                }
            } else {
                adj[u] = old_u; adj[v] = old_v;
            }
            temp *= 0.996;
        }
    }
    cout << "[" << label << "] best opt-w=" << fixed << setprecision(6) << global_best << " (unif=" << best_u << ")" << endl;
}

int main() {
    mt19937 rng(987654321);

    // Seed 1: C5(1,2)^+ (n=10)
    {
        uint32_t adj[24] = {};
        for (int i = 0; i < 5; ++i) {
            adj[i] |= (1u << ((i+1)%5)) | (1u << ((i+2)%5)) | (1u << (5+i));
        }
        uint32_t Qm = ((1u << 5) - 1) << 5;
        run_sa_from_seed("C5(1,2)^+ SA-all", 10, adj, Qm, 15, 1000, rng, true);
    }

    // Seed 2: Paley_7^+ (n=14) - back-arc + U-Q SA, and full SA
    {
        uint32_t adj[24] = {};
        for (int i = 0; i < 7; ++i) {
            adj[i] |= (1u << ((i+1)%7)) | (1u << ((i+2)%7)) | (1u << ((i+4)%7)) | (1u << (7+i));
        }
        uint32_t Qm = ((1u << 7) - 1) << 7;
        run_sa_from_seed("Paley_7^+ SA-UQ", 14, adj, Qm, 12, 600, rng, false);
        run_sa_from_seed("Paley_7^+ SA-all", 14, adj, Qm, 10, 500, rng, true);
    }

    // Seed 3: RegT_9(1,2,3,4)^+ (n=18) - back-arc SA
    {
        uint32_t adj[24] = {};
        for (int i = 0; i < 9; ++i) {
            for (int d : {1,2,3,4}) adj[i] |= (1u << ((i+d)%9));
            adj[i] |= (1u << (9+i));
        }
        uint32_t Qm = ((1u << 9) - 1) << 9;
        run_sa_from_seed("RegT_9^+ SA-UQ", 18, adj, Qm, 6, 200, rng, false);
    }

    // Seed 4: T8^+ (8v tournament with 3-4-regular out-degrees + Q8, n=16)
    {
        uint32_t adj[24] = {};
        for (int i = 0; i < 8; ++i) {
            for (int d : {1,2,3}) adj[i] |= (1u << ((i+d)%8));
            if (i < 4) adj[i] |= (1u << (i+4));
            adj[i] |= (1u << (8+i));
        }
        uint32_t Qm = ((1u << 8) - 1) << 8;
        run_sa_from_seed("T8^+ SA-all", 16, adj, Qm, 8, 300, rng, true);
    }

    // Seed 5: 2-layer C5(1,2) -> L1(5) -> Q(5) (n=15)
    {
        uint32_t adj[24] = {};
        for (int i = 0; i < 5; ++i) {
            adj[i] |= (1u << ((i+1)%5)) | (1u << ((i+2)%5)) | (1u << (5+i));
            adj[5+i] |= (1u << (10+i));
        }
        uint32_t Qm = ((1u << 5) - 1) << 10;
        run_sa_from_seed("2-layer C5->L5->Q5", 15, adj, Qm, 8, 300, rng, true);
    }

    return 0;
}
