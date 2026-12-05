#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n = 0;
    uint32_t out[16]{}, in[16]{}, all_mask = 0;
    void init(int n_) {
        n = n_; all_mask = (1u << n) - 1u;
        for (int i = 0; i < n; ++i) out[i] = in[i] = 0;
    }
    bool is_sc() const {
        if (n <= 1) return true;
        uint32_t vis = 1u, q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = out[u] & ~vis; vis |= nxt; q |= nxt; }
        if (vis != all_mask) return false;
        vis = 1u; q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = in[u] & ~vis; vis |= nxt; q |= nxt; }
        return vis == all_mask;
    }
    bool is_sf(uint32_t mask) const {
        for (uint32_t m = mask; m; m &= m - 1) if ((in[__builtin_ctz(m)] & mask) == 0) return false;
        return true;
    }
    pair<uint32_t, uint32_t> peel_sources(uint32_t mask) const {
        uint32_t cur = mask, peeled = 0;
        bool changed = true;
        while (changed) {
            changed = false;
            for (uint32_t m = cur; m; m &= m - 1) {
                int u = __builtin_ctz(m);
                if ((in[u] & cur) == 0) { cur &= ~(1u << u); peeled |= (1u << u); changed = true; }
            }
        }
        return {cur, peeled};
    }
};

static void compute_R(const Digraph& D, uint32_t H, uint32_t R[16], uint32_t N_undir[16]) {
    for (uint32_t m = H; m; m &= m - 1) { int u = __builtin_ctz(m); N_undir[u] = (D.out[u] | D.in[u]) & H; }
    for (uint32_t m = H; m; m &= m - 1) {
        int w = __builtin_ctz(m);
        uint32_t in1 = D.in[w] & H, r = (1u << w) | in1;
        for (uint32_t x = in1; x; x &= x - 1) r |= (D.in[__builtin_ctz(x)] & H);
        R[w] = r;
    }
}
static bool is_qk_dead(uint32_t H, const uint32_t R[16], const uint32_t N_undir[16], uint32_t forbid, int u) {
    uint32_t blk = forbid | N_undir[u];
    for (uint32_t m = H; m; m &= m - 1) if ((R[__builtin_ctz(m)] & ~blk) == 0) return true;
    return false;
}
static bool is_qk_incompat(uint32_t H, const uint32_t R[16], const uint32_t N_undir[16], uint32_t forbid, int u, int v) {
    if (N_undir[u] & (1u << v)) return true;
    uint32_t blk = forbid | N_undir[u] | N_undir[v];
    for (uint32_t m = H; m; m &= m - 1) if ((R[__builtin_ctz(m)] & ~blk) == 0) return true;
    return false;
}
static bool has_hb_plus(const Digraph& D, uint32_t H, const uint32_t R[16], const uint32_t N_undir[16], uint32_t forbid, uint32_t B) {
    uint32_t B_live = 0;
    for (uint32_t m = B & ~forbid; m; m &= m - 1) {
        int b = __builtin_ctz(m); if (!is_qk_dead(H, R, N_undir, forbid, b)) B_live |= (1u << b);
    }
    if (__builtin_popcount(B_live) <= 1) return true;
    uint32_t dead_mask = 0;
    for (uint32_t m = H & ~forbid; m; m &= m - 1) {
        int u = __builtin_ctz(m); if (is_qk_dead(H, R, N_undir, forbid, u)) dead_mask |= (1u << u);
    }
    for (uint32_t cm = H; cm; cm &= cm - 1) {
        int c = __builtin_ctz(cm);
        uint32_t U = ((D.in[c] | (1u << c)) & H) & ~forbid & ~dead_mask;
        if (U & B_live) continue;
        bool ok = true;
        for (uint32_t bm = B_live; bm && ok; bm &= bm - 1) {
            int b = __builtin_ctz(bm);
            for (uint32_t um = U; um; um &= um - 1)
                if (!is_qk_incompat(H, R, N_undir, forbid, b, __builtin_ctz(um))) { ok = false; break; }
        }
        if (ok) return true;
    }
    return false;
}
static bool is_2reach_obstructed(uint32_t H, const uint32_t R[16], const uint32_t N_undir[16], uint32_t forbid, int b) {
    uint32_t F = forbid | N_undir[b], X[16]; int nc = 0;
    for (uint32_t m = H; m; m &= m - 1) {
        int v = __builtin_ctz(m);
        if (R[v] & (1u << b)) continue;
        uint32_t xv = R[v] & ~F;
        if (xv == 0) return true;
        X[nc++] = xv;
    }
    for (int i = 0; i < nc; ++i) for (int j = i + 1; j < nc; ++j) {
        if (X[i] & X[j]) continue;
        bool ok = true;
        for (uint32_t m1 = X[i]; m1 && ok; m1 &= m1 - 1) {
            int x1 = __builtin_ctz(m1);
            for (uint32_t m2 = X[j]; m2; m2 &= m2 - 1)
                if (!is_qk_incompat(H, R, N_undir, F, x1, __builtin_ctz(m2))) { ok = false; break; }
        }
        if (ok) return true;
    }
    return false;
}
static bool hit_thm21(const Digraph& D) {
    for (int k = 0; k < D.n; ++k) {
        uint32_t H = D.all_mask & ~(1u << k);
        if (H == 0 || !D.is_sf(H)) continue;
        uint32_t R[16], N_undir[16]; compute_R(D, H, R, N_undir);
        uint32_t Ak = D.in[k] & H, Bk = (D.out[k] & H) & ~Ak;
        if (Ak == 0) continue;
        uint32_t Mk = 0;
        for (uint32_t am = Ak; am; am &= am - 1) Mk |= (D.in[__builtin_ctz(am)] & H);
        if (!has_hb_plus(D, H, R, N_undir, Ak, Bk)) continue;
        bool ok = true;
        for (uint32_t bm = Bk & ~Mk; bm; bm &= bm - 1) {
            int b = __builtin_ctz(bm);
            if (is_qk_dead(H, R, N_undir, Ak, b)) continue;
            if (!is_2reach_obstructed(H, R, N_undir, Ak | Mk, b)) { ok = false; break; }
        }
        if (ok) return true;
    }
    return false;
}
static bool hit_serial_star(const Digraph& D) {
    for (int k = 0; k < D.n; ++k) {
        uint32_t H0 = D.all_mask & ~(1u << k), Sk = 0;
        for (uint32_t m = H0; m; m &= m - 1) { int s = __builtin_ctz(m); if ((D.in[s] & H0) == 0) Sk |= (1u << s); }
        if (Sk == 0) continue;
        uint32_t H = D.all_mask & ~((1u << k) | Sk);
        if (H == 0) return true;
        if (!D.is_sf(H)) continue;
        uint32_t Ak = D.in[k] & H; bool digon_S = (D.in[k] & Sk) != 0;
        if (Ak == 0 && !digon_S) continue;
        uint32_t Bk = (D.out[k] & H) & ~Ak, Bs = 0;
        for (uint32_t sm = Sk; sm; sm &= sm - 1) Bs |= (D.out[__builtin_ctz(sm)] & H);
        uint32_t R[16], N_undir[16]; compute_R(D, H, R, N_undir);
        if (Ak == 0) { if (Bk == 0 && has_hb_plus(D, H, R, N_undir, 0, Bs)) return true; continue; }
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
        if (digon_S) { if (has_hb_plus(D, H, R, N_undir, 0, Bs)) return true; }
        else {
            if (Bs == 0) return true;
            for (uint32_t am = Ak; am; am &= am - 1) {
                int astar = __builtin_ctz(am); uint32_t U = (D.in[astar] | (1u << astar)) & H;
                if (U & Bs) continue;
                bool ok = true;
                for (uint32_t bm = Bs; bm && ok; bm &= bm - 1) {
                    int b = __builtin_ctz(bm);
                    for (uint32_t um = U; um; um &= um - 1)
                        if (!is_qk_incompat(H, R, N_undir, 0, b, __builtin_ctz(um))) { ok = false; break; }
                }
                if (ok) return true;
            }
        }
    }
    return false;
}
struct Branch { int P[16]{}, C[16]{}; };
static bool build_branch(const Digraph& D, uint32_t A, Branch& br) {
    uint32_t NpA = 0;
    for (uint32_t am = A; am; am &= am - 1) NpA |= D.out[__builtin_ctz(am)];
    auto pr = D.peel_sources(D.all_mask & ~(A | NpA));
    uint32_t Di = pr.first, Si = pr.second;
    uint32_t R[16]{}, N_undir[16]{};
    if (Di) compute_R(D, Di, R, N_undir);
    uint32_t Mi[16]{};
    for (uint32_t am = A; am; am &= am - 1) { int a = __builtin_ctz(am); Mi[a] = D.in[a] & Di; }
    for (uint32_t sm = Si; sm; sm &= sm - 1) {
        int s = __builtin_ctz(sm);
        uint32_t in1 = D.in[s], in2 = 0;
        for (uint32_t m = in1; m; m &= m - 1) in2 |= D.in[__builtin_ctz(m)];
        uint32_t Ri_s = (in1 | in2) & Di, A2 = in2 & A;
        bool ok_s = false;
        for (uint32_t am = A2; am; am &= am - 1) if (Mi[__builtin_ctz(am)] == 0) { ok_s = true; break; }
        if (!ok_s && Di) for (uint32_t wm = Di; wm; wm &= wm - 1) if ((R[__builtin_ctz(wm)] & ~Ri_s) == 0) { ok_s = true; break; }
        if (!ok_s && Di) for (uint32_t am = A2; am && !ok_s; am &= am - 1) {
            int a = __builtin_ctz(am); bool all_ok = true;
            for (uint32_t bm = Mi[a] & ~Ri_s; bm; bm &= bm - 1)
                if (!is_2reach_obstructed(Di, R, N_undir, Ri_s, __builtin_ctz(bm))) { all_ok = false; break; }
            if (all_ok) ok_s = true;
        }
        if (!ok_s) return false;
    }
    for (int v = 0; v < D.n; ++v) {
        uint32_t bit = 1u << v;
        if (Di & bit) { br.P[v] = 0; br.C[v] = 0; }
        else if (A & bit) {
            br.C[v] = 1; bool ph = false;
            if (Di) for (uint32_t wm = Di; wm; wm &= wm - 1) {
                int w = __builtin_ctz(wm);
                if ((((D.in[w] | (1u << w)) & Di) & ~Mi[v]) == 0) { ph = true; break; }
            }
            br.P[v] = ph ? 0 : -1;
        } else if (NpA & bit) {
            br.P[v] = 1; uint32_t Nv = D.in[v] & Di; int cv = -1; uint32_t Ain = A & D.in[v];
            for (uint32_t am = Ain; am; am &= am - 1) if ((Mi[__builtin_ctz(am)] & ~Nv) == 0) { cv = 1; break; }
            if (cv < 0 && Di) for (uint32_t wm = Di; wm; wm &= wm - 1) {
                int w = __builtin_ctz(wm);
                if ((((D.in[w] | (1u << w)) & Di) & ~Nv) == 0) { cv = 0; break; }
            }
            if (cv < 0 && Di) for (uint32_t am = Ain; am; am &= am - 1) {
                uint32_t rem = Mi[__builtin_ctz(am)] & ~Nv;
                if (__builtin_popcount(rem) <= 1 || has_hb_plus(D, Di, R, N_undir, Nv, rem)) { cv = 0; break; }
            }
            br.C[v] = cv;
        } else { br.P[v] = 1; br.C[v] = -1; }
    }
    return true;
}
static bool hit_thm2d_plus(const Digraph& D) {
    vector<Branch> brs;
    for (int u = 0; u < D.n; ++u) { Branch br; if (build_branch(D, 1u << u, br)) brs.push_back(br); }
    for (int u = 0; u < D.n; ++u) for (int v = u + 1; v < D.n; ++v) {
        if ((D.out[u] | D.in[u]) & (1u << v)) continue;
        Branch br; if (build_branch(D, (1u << u) | (1u << v), br)) brs.push_back(br);
    }
    int B = (int)brs.size();
    if (B == 0) return false;
    for (int i = 0; i < B; ++i) {
        bool ok = true; for (int v = 0; v < D.n; ++v) if (brs[i].P[v] < 0 || brs[i].C[v] < 0) { ok = false; break; }
        if (ok) return true;
    }
    for (int i = 0; i < B; ++i) for (int j = i + 1; j < B; ++j) {
        bool ok = true; for (int v = 0; v < D.n; ++v) if (brs[i].P[v] + brs[j].P[v] < 0 || brs[i].C[v] + brs[j].C[v] < 0) { ok = false; break; }
        if (ok) return true;
    }
    int R = 2 * D.n, m = R + 1, cols = B + 1;
    vector<vector<double>> T(m + 1, vector<double>(cols + 1, 0.0));
    for (int v = 0; v < D.n; ++v) {
        for (int i = 0; i < B; ++i) { T[v][i] = -(double)(brs[i].P[v] + 1); T[D.n + v][i] = -(double)(brs[i].C[v] + 1); }
        T[v][B] = 1.0; T[D.n + v][B] = 1.0;
    }
    for (int i = 0; i < B; ++i) T[R][i] = 1.0;
    T[R][cols] = 1.0; T[m][B] = -1.0;
    vector<int> basis(m), nonbasis(cols);
    for (int j = 0; j < cols; ++j) nonbasis[j] = j;
    for (int i = 0; i < m; ++i) basis[i] = cols + i;
    const double EPS = 1e-9;
    for (int iter = 0; iter < 2000; ++iter) {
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
            double f = T[i][enter]; if (fabs(f) < 1e-15) continue;
            T[i][enter] = 0.0;
            for (int j = 0; j <= cols; ++j) T[i][j] -= f * T[leave][j];
            T[i][enter] = -f * inv;
        }
        swap(basis[leave], nonbasis[enter]);
    }
    return T[m][cols] >= 1.0 - 1e-6;
}
static bool hit_modular(const Digraph& D) {
    for (int u = 0; u < D.n; ++u) for (int v = u + 1; v < D.n; ++v) {
        uint32_t M = (1u << u) | (1u << v); bool changed = true;
        while (changed && __builtin_popcount(M) < D.n) {
            changed = false;
            for (uint32_t om = D.all_mask & ~M; om; om &= om - 1) {
                int x = __builtin_ctz(om); uint32_t xo = D.out[x] & M, xi = D.in[x] & M;
                if ((xo != 0 && xo != M) || (xi != 0 && xi != M)) { M |= (1u << x); changed = true; }
            }
        }
        if (__builtin_popcount(M) < D.n) return true;
    }
    return false;
}

static void test_exhaustive_d2(int n, bool oriented_only) {
    vector<uint32_t> choices[16];
    for (int u = 0; u < n; ++u) {
        for (int v = 0; v < n; ++v) if (v != u) choices[u].push_back(1u << v);
        for (int v = 0; v < n; ++v) if (v != u)
            for (int w = v + 1; w < n; ++w) if (w != u) choices[u].push_back((1u << v) | (1u << w));
    }
    long long total_sc = 0, esc_cnt = 0;
    int esc_shown = 0;
    Digraph D; D.init(n);
    function<void(int)> dfs = [&](int u) {
        if (u == n) {
            if (!D.is_sc()) return;
            total_sc++;
            bool hit = hit_thm21(D) || hit_serial_star(D) || hit_thm2d_plus(D) || hit_modular(D);
            if (!hit) {
                esc_cnt++;
                if (esc_shown < 3) {
                    esc_shown++;
                    cout << "    [Delta+<=2 Escaper #" << esc_shown << " n=" << n << "] arcs:";
                    for (int i = 0; i < n; ++i)
                        for (uint32_t m = D.out[i]; m; m &= m - 1) cout << " " << i << "->" << __builtin_ctz(m);
                    cout << "\n";
                }
            }
            return;
        }
        for (uint32_t mask : choices[u]) {
            if (oriented_only) {
                bool digon = false;
                for (int prev = 0; prev < u; ++prev)
                    if ((mask & (1u << prev)) && (D.out[prev] & (1u << u))) { digon = true; break; }
                if (digon) continue;
            }
            D.out[u] = mask;
            for (uint32_t m = mask; m; m &= m - 1) D.in[__builtin_ctz(m)] |= (1u << u);
            dfs(u + 1);
            for (uint32_t m = mask; m; m &= m - 1) D.in[__builtin_ctz(m)] &= ~(1u << u);
            D.out[u] = 0;
        }
    };
    dfs(0);
    cout << (oriented_only ? "Exhaustive Ori SC" : "Exhaustive Gen SC")
         << " Delta^+<=2 n=" << n << ": total_SC=" << total_sc << ", escapers=" << esc_cnt << "\n";
}

int main() {
    cout << "=== TARGET 3: EXHAUSTIVE Delta^+ <= 2 SC JSS REDUCTION SCREEN ===\n";
    for (int n = 2; n <= 5; ++n) test_exhaustive_d2(n, false);
    for (int n = 3; n <= 6; ++n) test_exhaustive_d2(n, true);
    return 0;
}
