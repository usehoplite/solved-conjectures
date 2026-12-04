#include <bits/stdc++.h>
using namespace std;

// Deep adversarial attack on Oriented A5-pruned(opt-IS) across targeted families:
// 1. G6_A5 with digons replaced by C3's (both Q_3 and Q_9, with non-uniform opt-w & SA)
// 2. Tournaments + 2-layer leaves (C3, C5, Paley_7 + L1 + Q, with arbitrary back-arcs to both T and L1)
// 3. High-blocker non-tournament oriented cores (chi=4,5, sparse/dense, n=10..15) with SA

static inline uint32_t out_mask(const uint32_t* adj, uint32_t S) {
    uint32_t res = 0;
    while (S) { int u = __builtin_ctz(S); res |= adj[u]; S &= S - 1; }
    return res;
}

void enum_qks_induced(int n, const uint32_t* adj, uint32_t sub_mask, vector<uint32_t>& out_qks, int cap = 600) {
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
        if ((int)is_list.size() >= 200) return;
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
        enum_qks_induced(n, adj, H, qps, 250);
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

int main() {
    mt19937 rng(31415926);

    // Family 1: C3[C3]^+ (n=18, U=9, Q=9) with 200 random back-arc perturbations
    {
        int n = 18;
        uint32_t base[24] = {};
        for (int b = 0; b < 3; ++b) {
            int nb = (b + 1) % 3;
            for (int k = 0; k < 3; ++k) {
                int u = 3*b + k;
                base[u] |= (1u << (3*b + (k+1)%3));
                for (int l = 0; l < 3; ++l) base[u] |= (1u << (3*nb + l));
                base[u] |= (1u << (9 + u));
            }
        }
        uint32_t Qm = ((1u << 9) - 1) << 9;
        double best_o = 0, best_u = 0;
        for (int t = 0; t < 150; ++t) {
            uint32_t adj[24]; memcpy(adj, base, sizeof(adj));
            double p = (t % 5) * 0.15;
            for (int q = 0; q < 9; ++q)
                for (int u = 0; u < 9; ++u)
                    if (u != q && uniform_real_distribution<>(0,1)(rng) < p)
                        adj[9 + q] |= (1u << u);
            auto [ov, uv] = eval_a5_pruned(n, adj, Qm);
            if (ov > best_o) best_o = ov;
            if (uv > best_u) best_u = uv;
            if (ov > 0.500001) { cout << "!!! CE C3[C3]+ val=" << ov << endl; return 0; }
        }
        cout << "Family 1 C3[C3]^+ (n=18, 150 rand back): max opt-w=" << best_o << " unif=" << best_u << endl;
    }

    // Family 2: G6_A5 digon-replaced by 3-cycles (each digon u<->v replaced by u->w->v->u):
    // 3 vertices {0,1,2} + 3 subdivision vertices {3,4,5} forming oriented K3-subdivision + Q={6,7,8} (n=9)
    // and blowups n=12, 15 with random back-arcs
    {
        int n = 9;
        uint32_t base[24] = {};
        // 0->1, 1->3->0; 1->2, 2->4->1; 2->0, 0->5->2
        base[0] |= (1<<1)|(1<<5)|(1<<6);
        base[1] |= (1<<2)|(1<<3)|(1<<7);
        base[2] |= (1<<0)|(1<<4)|(1<<8);
        base[3] |= (1<<0);
        base[4] |= (1<<1);
        base[5] |= (1<<2);
        uint32_t Qm = (1<<6)|(1<<7)|(1<<8);
        double best_o = 0;
        for (int t = 0; t < 400; ++t) {
            uint32_t adj[24]; memcpy(adj, base, sizeof(adj));
            for (int q = 6; q < 9; ++q)
                for (int u = 0; u < 6; ++u)
                    if (!((adj[u]>>q)&1) && (rng()%10 < 4)) adj[q] |= (1u<<u);
            auto [ov, uv] = eval_a5_pruned(n, adj, Qm);
            if (ov > best_o) best_o = ov;
            if (ov > 0.500001) { cout << "!!! CE G6_C3sub val=" << ov << endl; return 0; }
        }
        cout << "Family 2 G6_A5 C3-subdivision (n=9, 400 rand back): max opt-w=" << best_o << endl;
    }

    // Family 3: High-blocker non-tournament oriented cores (chi=4,5, C7(1,2)+, C9(1,2,3)+, C11(1,2,3,4)+)
    // Note: non-tournaments have |S| >= 2, and many blockers!
    for (auto [m, steps] : vector<pair<int, vector<int>>>{
            {7, {1, 2}},
            {8, {1, 2, 3}},
            {9, {1, 2, 3}},
            {10, {1, 2, 3, 4}}
        }) {
        int n = 2 * m;
        uint32_t base[24] = {};
        for (int i = 0; i < m; ++i) {
            for (int d : steps) base[i] |= (1u << ((i + d) % m));
            base[i] |= (1u << (m + i));
        }
        uint32_t Qm = ((1u << m) - 1) << m;
        double best_o = 0, best_u = 0;
        int trials = (m <= 8) ? 200 : 80;
        for (int t = 0; t < trials; ++t) {
            uint32_t adj[24]; memcpy(adj, base, sizeof(adj));
            double p = (t % 5) * 0.15;
            for (int q = 0; q < m; ++q)
                for (int u = 0; u < m; ++u)
                    if (u != q && uniform_real_distribution<>(0,1)(rng) < p)
                        adj[m + q] |= (1u << u);
            auto [ov, uv] = eval_a5_pruned(n, adj, Qm);
            if (ov > best_o) best_o = ov;
            if (uv > best_u) best_u = uv;
            if (ov > 0.500001) { cout << "!!! CE non-tourn m=" << m << " val=" << ov << endl; return 0; }
        }
        cout << "Family 3 non-tourn m=" << m << " (n=" << n << ", " << trials << " rand back): max opt-w=" << best_o << " unif=" << best_u << endl;
    }

    // Family 4: Non-symmetric random 9- and 10-vertex tournaments T^+ (100 random tournaments x 5 back-arc masks)
    for (int m : {7, 8, 9, 10}) {
        int n = 2 * m;
        uint32_t Qm = ((1u << m) - 1) << m;
        double best_o = 0, best_u = 0;
        int nt = (m <= 8) ? 100 : 40;
        for (int t = 0; t < nt; ++t) {
            uint32_t adj[24] = {};
            // Random nearly-regular tournament
            for (int i = 0; i < m; ++i)
                for (int j = i + 1; j < m; ++j)
                    if (rng() & 1) adj[i] |= (1u << j);
                    else adj[j] |= (1u << i);
            // Fix sources in T
            for (int i = 0; i < m; ++i) {
                bool has_in = false;
                for (int j = 0; j < m; ++j) if ((adj[j] >> i) & 1) has_in = true;
                if (!has_in) {
                    int j = (i + 1) % m;
                    adj[i] &= ~(1u << j); adj[j] |= (1u << i);
                }
            }
            for (int i = 0; i < m; ++i) adj[i] |= (1u << (m + i));
            double p = (t % 4) * 0.18;
            for (int q = 0; q < m; ++q)
                for (int u = 0; u < m; ++u)
                    if (u != q && uniform_real_distribution<>(0,1)(rng) < p)
                        adj[m + q] |= (1u << u);
            auto [ov, uv] = eval_a5_pruned(n, adj, Qm);
            if (ov > best_o) best_o = ov;
            if (uv > best_u) best_u = uv;
            if (ov > 0.500001) { cout << "!!! CE rand T" << m << "+ val=" << ov << endl; return 0; }
        }
        cout << "Family 4 rand T_" << m << "^+ (n=" << n << ", " << nt << " instances): max opt-w=" << best_o << " unif=" << best_u << endl;
    }

    return 0;
}
