#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n = 0;
    uint32_t out[32]{};
    uint32_t in[32]{};
    uint32_t all_mask = 0;

    void init(int n_) {
        n = n_;
        all_mask = (n == 32) ? ~0u : ((1u << n) - 1u);
        for (int i = 0; i < n; ++i) out[i] = in[i] = 0;
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool is_sc() const {
        if (n <= 1) return true;
        uint32_t vis = 1u, q = 1u;
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            uint32_t nxt = out[u] & ~vis;
            vis |= nxt; q |= nxt;
        }
        if (vis != all_mask) return false;
        vis = 1u; q = 1u;
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            uint32_t nxt = in[u] & ~vis;
            vis |= nxt; q |= nxt;
        }
        return vis == all_mask;
    }
    bool is_sf(uint32_t mask) const {
        for (uint32_t m = mask; m; m &= m - 1) {
            int u = __builtin_ctz(m);
            if ((in[u] & mask) == 0) return false;
        }
        return true;
    }
    pair<uint32_t, uint32_t> peel_sources(uint32_t mask) const {
        uint32_t cur = mask, peeled = 0;
        bool changed = true;
        while (changed) {
            changed = false;
            for (uint32_t m = cur; m; m &= m - 1) {
                int u = __builtin_ctz(m);
                if ((in[u] & cur) == 0) {
                    cur &= ~(1u << u);
                    peeled |= (1u << u);
                    changed = true;
                }
            }
        }
        return {cur, peeled};
    }
};

static void compute_R(const Digraph& D, uint32_t H, uint32_t R[32], uint32_t N_undir[32]) {
    for (uint32_t m = H; m; m &= m - 1) {
        int u = __builtin_ctz(m);
        N_undir[u] = (D.out[u] | D.in[u]) & H;
    }
    for (uint32_t m = H; m; m &= m - 1) {
        int w = __builtin_ctz(m);
        uint32_t in1 = D.in[w] & H;
        uint32_t r = (1u << w) | in1;
        for (uint32_t x = in1; x; x &= x - 1) r |= (D.in[__builtin_ctz(x)] & H);
        R[w] = r;
    }
}

static bool is_qk_dead(uint32_t H, const uint32_t R[32], const uint32_t N_undir[32], uint32_t forbid, int u) {
    uint32_t blk = forbid | N_undir[u];
    for (uint32_t m = H; m; m &= m - 1) if ((R[__builtin_ctz(m)] & ~blk) == 0) return true;
    return false;
}

static bool is_qk_incompat(uint32_t H, const uint32_t R[32], const uint32_t N_undir[32], uint32_t forbid, int u, int v) {
    if (N_undir[u] & (1u << v)) return true;
    uint32_t blk = forbid | N_undir[u] | N_undir[v];
    for (uint32_t m = H; m; m &= m - 1) if ((R[__builtin_ctz(m)] & ~blk) == 0) return true;
    return false;
}

static bool has_hb_plus(const Digraph& D, uint32_t H, const uint32_t R[32], const uint32_t N_undir[32], uint32_t forbid, uint32_t B) {
    uint32_t B_live = 0;
    for (uint32_t m = B & ~forbid; m; m &= m - 1) {
        int b = __builtin_ctz(m);
        if (!is_qk_dead(H, R, N_undir, forbid, b)) B_live |= (1u << b);
    }
    if (__builtin_popcount(B_live) <= 1) return true;
    uint32_t dead_mask = 0;
    for (uint32_t m = H & ~forbid; m; m &= m - 1) {
        int u = __builtin_ctz(m);
        if (is_qk_dead(H, R, N_undir, forbid, u)) dead_mask |= (1u << u);
    }
    for (uint32_t cm = H; cm; cm &= cm - 1) {
        int c = __builtin_ctz(cm);
        uint32_t U = ((D.in[c] | (1u << c)) & H) & ~forbid & ~dead_mask;
        if (U & B_live) continue;
        bool ok = true;
        for (uint32_t bm = B_live; bm && ok; bm &= bm - 1) {
            int b = __builtin_ctz(bm);
            for (uint32_t um = U; um; um &= um - 1) {
                if (!is_qk_incompat(H, R, N_undir, forbid, b, __builtin_ctz(um))) { ok = false; break; }
            }
        }
        if (ok) return true;
    }
    return false;
}

static bool is_2reach_obstructed(uint32_t H, const uint32_t R[32], const uint32_t N_undir[32], uint32_t forbid, int b) {
    uint32_t F = forbid | N_undir[b];
    uint32_t X[32]; int nc = 0;
    for (uint32_t m = H; m; m &= m - 1) {
        int v = __builtin_ctz(m);
        if (R[v] & (1u << b)) continue;
        uint32_t xv = R[v] & ~F;
        if (xv == 0) return true;
        X[nc++] = xv;
    }
    for (int i = 0; i < nc; ++i) {
        for (int j = i + 1; j < nc; ++j) {
            if (X[i] & X[j]) continue;
            bool ok = true;
            for (uint32_t m1 = X[i]; m1 && ok; m1 &= m1 - 1) {
                int x1 = __builtin_ctz(m1);
                for (uint32_t m2 = X[j]; m2; m2 &= m2 - 1) {
                    if (!is_qk_incompat(H, R, N_undir, F, x1, __builtin_ctz(m2))) { ok = false; break; }
                }
            }
            if (ok) return true;
        }
    }
    return false;
}

static bool check_thm21_for_K(const Digraph& D, uint32_t K) {
    uint32_t H = D.all_mask & ~K;
    if (H == 0 || !D.is_sf(H)) return false;
    uint32_t R[32], N_undir[32];
    compute_R(D, H, R, N_undir);
    for (uint32_t km = K; km; km &= km - 1) {
        int k = __builtin_ctz(km);
        uint32_t Ak = D.in[k] & H;
        if (Ak == 0) return false;
        uint32_t Bk = (D.out[k] & H) & ~Ak;
        uint32_t Mk = 0;
        for (uint32_t am = Ak; am; am &= am - 1) Mk |= (D.in[__builtin_ctz(am)] & H);
        if (!has_hb_plus(D, H, R, N_undir, Ak, Bk)) return false;
        for (uint32_t bm = Bk & ~Mk; bm; bm &= bm - 1) {
            int b = __builtin_ctz(bm);
            if (is_qk_dead(H, R, N_undir, Ak, b)) continue;
            if (!is_2reach_obstructed(H, R, N_undir, Ak | Mk, b)) return false;
        }
    }
    return true;
}

static bool hit_l209_thm21(const Digraph& D, bool allow_k2 = true) {
    for (int k = 0; k < D.n; ++k) if (check_thm21_for_K(D, 1u << k)) return true;
    if (!allow_k2) return false;
    for (int i = 0; i < D.n; ++i)
        for (int j = i + 1; j < D.n; ++j)
            if (!((D.out[i] | D.in[i]) & (1u << j)))
                if (check_thm21_for_K(D, (1u << i) | (1u << j))) return true;
    return false;
}

static bool hit_hb_serial_star(const Digraph& D) {
    for (int k = 0; k < D.n; ++k) {
        uint32_t H0 = D.all_mask & ~(1u << k), Sk = 0;
        for (uint32_t m = H0; m; m &= m - 1) {
            int s = __builtin_ctz(m);
            if ((D.in[s] & H0) == 0) Sk |= (1u << s);
        }
        if (Sk == 0) continue;
        uint32_t H = D.all_mask & ~((1u << k) | Sk);
        if (H == 0) return true;
        if (!D.is_sf(H)) continue;
        uint32_t Ak = D.in[k] & H;
        bool digon_S = (D.in[k] & Sk) != 0;
        if (Ak == 0 && !digon_S) continue;
        uint32_t Bk = (D.out[k] & H) & ~Ak;
        uint32_t Bs = 0;
        for (uint32_t sm = Sk; sm; sm &= sm - 1) Bs |= (D.out[__builtin_ctz(sm)] & H);
        uint32_t R[32], N_undir[32];
        compute_R(D, H, R, N_undir);
        if (Ak == 0) {
            if (Bk == 0 && has_hb_plus(D, H, R, N_undir, 0, Bs)) return true;
            continue;
        }
        uint32_t Mk = 0;
        for (uint32_t am = Ak; am; am &= am - 1) Mk |= (D.in[__builtin_ctz(am)] & H);
        if (!has_hb_plus(D, H, R, N_undir, Ak, Bk)) continue;
        bool ok2r = true;
        for (uint32_t bm = Bk & ~Mk; bm; bm &= bm - 1) {
            int b = __builtin_ctz(bm);
            if (is_qk_dead(H, R, N_undir, Ak, b)) continue;
            if (!is_2reach_obstructed(H, R, N_undir, Ak | Mk, b)) { ok2r = false; break; }
        }
        if (!ok2r) continue;
        if (digon_S) {
            if (has_hb_plus(D, H, R, N_undir, 0, Bs)) return true;
        } else {
            if (Bs == 0) return true;
            for (uint32_t am = Ak; am; am &= am - 1) {
                int astar = __builtin_ctz(am);
                uint32_t U = (D.in[astar] | (1u << astar)) & H;
                if (U & Bs) continue;
                bool ok = true;
                for (uint32_t bm = Bs; bm && ok; bm &= bm - 1) {
                    int b = __builtin_ctz(bm);
                    for (uint32_t um = U; um; um &= um - 1) {
                        if (!is_qk_incompat(H, R, N_undir, 0, b, __builtin_ctz(um))) { ok = false; break; }
                    }
                }
                if (ok) return true;
            }
        }
    }
    return false;
}

static bool hit_modular(const Digraph& D) {
    for (int u = 0; u < D.n; ++u) for (int v = u + 1; v < D.n; ++v) {
        uint32_t M = (1u << u) | (1u << v);
        bool changed = true;
        while (changed && __builtin_popcount(M) < D.n) {
            changed = false;
            for (uint32_t om = D.all_mask & ~M; om; om &= om - 1) {
                int x = __builtin_ctz(om);
                uint32_t xo = D.out[x] & M, xi = D.in[x] & M;
                if ((xo != 0 && xo != M) || (xi != 0 && xi != M)) { M |= (1u << x); changed = true; }
            }
        }
        if (__builtin_popcount(M) < D.n) return true;
    }
    return false;
}

struct Branch {
    uint32_t A = 0, Di = 0, Si = 0;
    int P[32]{}, C[32]{};
};

static bool build_branch(const Digraph& D, uint32_t A, Branch& br, bool allow_peeling, bool allow_hb_plus) {
    uint32_t NpA = 0;
    for (uint32_t am = A; am; am &= am - 1) NpA |= D.out[__builtin_ctz(am)];
    uint32_t rem0 = D.all_mask & ~(A | NpA);
    uint32_t Di = 0, Si = 0;
    if (allow_peeling) {
        auto pr = D.peel_sources(rem0);
        Di = pr.first; Si = pr.second;
    } else {
        if (rem0 != 0 && !D.is_sf(rem0)) return false;
        Di = rem0;
    }
    uint32_t R[32]{}, N_undir[32]{};
    if (Di) compute_R(D, Di, R, N_undir);
    uint32_t Mi[32]{};
    for (uint32_t am = A; am; am &= am - 1) {
        int a = __builtin_ctz(am);
        Mi[a] = D.in[a] & Di;
    }
    for (uint32_t sm = Si; sm; sm &= sm - 1) {
        int s = __builtin_ctz(sm);
        uint32_t in1_s = D.in[s], in2_s = 0;
        for (uint32_t m = in1_s; m; m &= m - 1) in2_s |= D.in[__builtin_ctz(m)];
        uint32_t Ri_s = (in1_s | in2_s) & Di;
        uint32_t A2 = in2_s & A;
        bool ok_s = false;
        for (uint32_t am = A2; am; am &= am - 1) if (Mi[__builtin_ctz(am)] == 0) { ok_s = true; break; }
        if (!ok_s && Di) {
            for (uint32_t wm = Di; wm; wm &= wm - 1) if ((R[__builtin_ctz(wm)] & ~Ri_s) == 0) { ok_s = true; break; }
        }
        if (!ok_s && Di) {
            for (uint32_t am = A2; am && !ok_s; am &= am - 1) {
                int a = __builtin_ctz(am);
                bool all_ok = true;
                for (uint32_t bm = Mi[a] & ~Ri_s; bm; bm &= bm - 1) {
                    if (!is_2reach_obstructed(Di, R, N_undir, Ri_s, __builtin_ctz(bm))) { all_ok = false; break; }
                }
                if (all_ok) ok_s = true;
            }
        }
        if (!ok_s) return false;
    }
    br.A = A; br.Di = Di; br.Si = Si;
    for (int v = 0; v < D.n; ++v) {
        uint32_t bit = 1u << v;
        if (Di & bit) { br.P[v] = 0; br.C[v] = 0; }
        else if (A & bit) {
            br.C[v] = 1;
            bool ph = false;
            if (Di) for (uint32_t wm = Di; wm; wm &= wm - 1) {
                int w = __builtin_ctz(wm);
                if ((((D.in[w] | (1u << w)) & Di) & ~Mi[v]) == 0) { ph = true; break; }
            }
            br.P[v] = ph ? 0 : -1;
        } else if (NpA & bit) {
            br.P[v] = 1;
            uint32_t Nv = D.in[v] & Di;
            int cv = -1;
            uint32_t Ain = A & D.in[v];
            for (uint32_t am = Ain; am; am &= am - 1) if ((Mi[__builtin_ctz(am)] & ~Nv) == 0) { cv = 1; break; }
            if (cv < 0 && Di) {
                for (uint32_t wm = Di; wm; wm &= wm - 1) {
                    int w = __builtin_ctz(wm);
                    if ((((D.in[w] | (1u << w)) & Di) & ~Nv) == 0) { cv = 0; break; }
                }
            }
            if (cv < 0 && Di) {
                for (uint32_t am = Ain; am; am &= am - 1) {
                    uint32_t rem = Mi[__builtin_ctz(am)] & ~Nv;
                    if (__builtin_popcount(rem) <= 1) { cv = 0; break; }
                    if (allow_hb_plus && has_hb_plus(D, Di, R, N_undir, Nv, rem)) { cv = 0; break; }
                }
            }
            br.C[v] = cv;
        } else {
            br.P[v] = 1; br.C[v] = -1;
        }
    }
    return true;
}

static bool check_lp_feasible(const vector<Branch>& brs, int n, bool* hit_k2_out = nullptr) {
    int B = (int)brs.size();
    if (B == 0) return false;
    for (int i = 0; i < B; ++i) {
        bool ok = true;
        for (int v = 0; v < n; ++v) if (brs[i].P[v] < 0 || brs[i].C[v] < 0) { ok = false; break; }
        if (ok) { if (hit_k2_out) *hit_k2_out = true; return true; }
    }
    for (int i = 0; i < B; ++i) for (int j = i + 1; j < B; ++j) {
        bool ok = true;
        for (int v = 0; v < n; ++v) if (brs[i].P[v] + brs[j].P[v] < 0 || brs[i].C[v] + brs[j].C[v] < 0) { ok = false; break; }
        if (ok) { if (hit_k2_out) *hit_k2_out = true; return true; }
    }
    if (hit_k2_out) *hit_k2_out = false;
    for (int v = 0; v < n; ++v) {
        bool okP = false, okC = false;
        for (int i = 0; i < B; ++i) {
            if (brs[i].P[v] >= 0) okP = true;
            if (brs[i].C[v] >= 0) okC = true;
        }
        if (!okP || !okC) return false;
    }
    int R = 2 * n, m = R + 1, cols = B + 1;
    vector<vector<double>> T(m + 1, vector<double>(cols + 1, 0.0));
    for (int v = 0; v < n; ++v) {
        for (int i = 0; i < B; ++i) {
            T[v][i] = -(double)(brs[i].P[v] + 1);
            T[n + v][i] = -(double)(brs[i].C[v] + 1);
        }
        T[v][B] = 1.0; T[n + v][B] = 1.0;
    }
    for (int i = 0; i < B; ++i) T[R][i] = 1.0;
    T[R][cols] = 1.0; T[m][B] = -1.0;
    vector<int> basis(m), nonbasis(cols);
    for (int j = 0; j < cols; ++j) nonbasis[j] = j;
    for (int i = 0; i < m; ++i) basis[i] = cols + i;
    const double EPS = 1e-9;
    for (int iter = 0; iter < 5000; ++iter) {
        int enter = -1;
        for (int j = 0; j < cols; ++j) if (T[m][j] < -EPS) if (enter == -1 || nonbasis[j] < nonbasis[enter]) enter = j;
        if (enter == -1) break;
        int leave = -1; double best = 1e100;
        for (int i = 0; i < m; ++i) if (T[i][enter] > EPS) {
            double r = T[i][cols] / T[i][enter];
            if (leave == -1 || r < best - 1e-12 || (fabs(r - best) <= 1e-12 && basis[i] < basis[leave])) { best = r; leave = i; }
        }
        if (leave == -1) return true;
        double inv = 1.0 / T[leave][enter];
        for (int j = 0; j <= cols; ++j) if (j != enter) T[leave][j] *= inv;
        T[leave][enter] = inv;
        for (int i = 0; i <= m; ++i) if (i != leave) {
            double f = T[i][enter];
            if (fabs(f) < 1e-15) continue;
            T[i][enter] = 0.0;
            for (int j = 0; j <= cols; ++j) T[i][j] -= f * T[leave][j];
            T[i][enter] = -f * inv;
        }
        swap(basis[leave], nonbasis[enter]);
    }
    return T[m][cols] >= 1.0 - 1e-6;
}

static bool hit_thm2d_plus(const Digraph& D, bool allow_peeling, bool allow_hb_plus, bool include_pairs, bool* hit_k2 = nullptr) {
    vector<Branch> brs;
    for (int u = 0; u < D.n; ++u) {
        Branch br;
        if (build_branch(D, 1u << u, br, allow_peeling, allow_hb_plus)) brs.push_back(br);
    }
    if (include_pairs) {
        for (int u = 0; u < D.n; ++u) for (int v = u + 1; v < D.n; ++v) {
            if ((D.out[u] | D.in[u]) & (1u << v)) continue;
            Branch br;
            if (build_branch(D, (1u << u) | (1u << v), br, allow_peeling, allow_hb_plus)) brs.push_back(br);
        }
    }
    return check_lp_feasible(brs, D.n, hit_k2);
}

static mt19937_64 rng(20261205ULL);

static Digraph gen_random_ori_sc_dplus3(int n) {
    Digraph D;
    while (true) {
        D.init(n);
        vector<int> perm(n);
        iota(perm.begin(), perm.end(), 0);
        shuffle(perm.begin(), perm.end(), rng);
        for (int i = 0; i < n; ++i) D.add_arc(perm[i], perm[(i + 1) % n]);
        for (int u = 0; u < n; ++u) {
            int target_d = 1 + (int)(rng() % 3);
            vector<int> cands;
            for (int v = 0; v < n; ++v) if (v != u && !((D.out[u] | D.in[u]) & (1u << v))) cands.push_back(v);
            shuffle(cands.begin(), cands.end(), rng);
            int cur_d = __builtin_popcount(D.out[u]);
            for (int v : cands) { if (cur_d >= target_d) break; D.add_arc(u, v); cur_d++; }
        }
        if (D.is_sc()) return D;
    }
}

static Digraph gen_random_ori_sc_dminus3(int n) {
    Digraph D = gen_random_ori_sc_dplus3(n);
    Digraph R; R.init(n);
    for (int u = 0; u < n; ++u)
        for (uint32_t m = D.out[u]; m; m &= m - 1) R.add_arc(__builtin_ctz(m), u);
    return R;
}

static Digraph gen_random_3reg_ori_sc(int n) {
    Digraph D; D.init(n);
    for (int i = 0; i < n; ++i) {
        D.add_arc(i, (i + 1) % n);
        D.add_arc(i, (i + 2) % n);
        D.add_arc(i, (i + 3) % n);
    }
    for (int step = 0; step < 300; ++step) {
        int u1 = rng() % n, u2 = rng() % n;
        if (u1 == u2) continue;
        int r1 = rng() % 3, r2 = rng() % 3, v1 = -1, v2 = -1;
        for (uint32_t m = D.out[u1]; m; m &= m - 1) if (r1-- == 0) { v1 = __builtin_ctz(m); break; }
        for (uint32_t m = D.out[u2]; m; m &= m - 1) if (r2-- == 0) { v2 = __builtin_ctz(m); break; }
        if (v1 == v2 || u1 == v2 || u2 == v1) continue;
        if ((D.out[u1] | D.in[u1]) & (1u << v2)) continue;
        if ((D.out[u2] | D.in[u2]) & (1u << v1)) continue;
        D.out[u1] ^= (1u << v1) | (1u << v2); D.in[v1] ^= (1u << u1) | (1u << u2);
        D.out[u2] ^= (1u << v2) | (1u << v1); D.in[v2] ^= (1u << u2) | (1u << u1);
        if (!D.is_sc()) {
            D.out[u1] ^= (1u << v1) | (1u << v2); D.in[v1] ^= (1u << u1) | (1u << u2);
            D.out[u2] ^= (1u << v2) | (1u << v1); D.in[v2] ^= (1u << u2) | (1u << u1);
        }
    }
    return D;
}

static Digraph make_paley7() {
    Digraph D; D.init(7);
    for (int i = 0; i < 7; ++i) {
        D.add_arc(i, (i + 1) % 7); D.add_arc(i, (i + 2) % 7); D.add_arc(i, (i + 4) % 7);
    }
    return D;
}

static void run_suite(const string& label, int n, int N, function<Digraph(int)> gen, bool print_escapers = false) {
    int c_t21 = 0, c_2dp = 0, c_2dp_k2 = 0, c_ss = 0, c_mod = 0, c_comb = 0;
    int esc_shown = 0, esc_min_dplus = 99, esc_min_dminus = 99, esc_has_sf_del = 0, esc_cnt = 0;
    for (int it = 0; it < N; ++it) {
        Digraph D = gen(n);
        bool h_t21 = hit_l209_thm21(D, true);
        bool h_k2 = false;
        bool h_2dp = hit_thm2d_plus(D, true, true, true, &h_k2);
        bool h_ss  = hit_hb_serial_star(D);
        bool h_mod = hit_modular(D);
        if (h_t21) c_t21++;
        if (h_2dp) c_2dp++;
        if (h_k2)  c_2dp_k2++;
        if (h_ss)  c_ss++;
        if (h_mod) c_mod++;
        if (h_t21 || h_2dp || h_ss || h_mod) c_comb++;
        else {
            esc_cnt++;
            int mdp = 99, mdm = 99; bool sf_del = false;
            for (int u = 0; u < n; ++u) {
                mdp = min(mdp, __builtin_popcount(D.out[u]));
                mdm = min(mdm, __builtin_popcount(D.in[u]));
                if (D.is_sf(D.all_mask & ~(1u << u))) sf_del = true;
            }
            esc_min_dplus = min(esc_min_dplus, mdp);
            esc_min_dminus = min(esc_min_dminus, mdm);
            if (sf_del) esc_has_sf_del++;
            if (print_escapers && esc_shown < 2) {
                esc_shown++;
                cout << "    [Escaper #" << esc_shown << " n=" << n << "] arcs:";
                for (int u = 0; u < n; ++u)
                    for (uint32_t m = D.out[u]; m; m &= m - 1) cout << " " << u << "->" << __builtin_ctz(m);
                cout << "\n";
            }
        }
    }
    cout << fixed << setprecision(1);
    cout << label << " n=" << n << " (N=" << N << "): "
         << "L209_T21=" << (100.0 * c_t21 / N) << "% "
         << "T2D+_k2=" << (100.0 * c_2dp_k2 / N) << "% "
         << "T2D+_all=" << (100.0 * c_2dp / N) << "% "
         << "SS=" << (100.0 * c_ss / N) << "% "
         << "Mod=" << (100.0 * c_mod / N) << "% "
         << "=> COMBINED=" << (100.0 * c_comb / N) << "% "
         << "(esc=" << esc_cnt;
    if (esc_cnt > 0) cout << ", sf_del=" << esc_has_sf_del << "/" << esc_cnt << ", min_d+=" << esc_min_dplus << ", min_d-=" << esc_min_dminus;
    cout << ")\n";
}

int main() {
    cout << "=== TARGET 2: COMBINED UNIFIED SCREEN (L209 Thm 2.1 + NEW Thm 2.D+ + HB Serial-Star + Modular) ===\n";
    {
        Digraph P7 = make_paley7();
        bool hk2 = false;
        cout << "Paley P_7 (3-reg ori SC, n=7): L209_T21=" << hit_l209_thm21(P7, true)
             << " T2D+_k2=" << (hit_thm2d_plus(P7, true, true, true, &hk2), hk2)
             << " T2D+_all=" << hit_thm2d_plus(P7, true, true, true, nullptr)
             << " SS=" << hit_hb_serial_star(P7)
             << " Mod=" << hit_modular(P7) << "\n";
    }
    for (int n : {8, 10, 11, 12}) run_suite("OriSC Delta+<=3", n, 2000, gen_random_ori_sc_dplus3, n == 8);
    for (int n : {8, 10, 11, 12}) run_suite("OriSC Delta-<=3", n, 2000, gen_random_ori_sc_dminus3, n == 8);
    for (int n : {7, 8, 9, 10, 11, 12}) run_suite("3-Reg OriSC    ", n, 500, gen_random_3reg_ori_sc, n == 7 || n == 8);
    return 0;
}
