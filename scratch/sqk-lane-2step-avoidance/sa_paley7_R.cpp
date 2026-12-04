#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    uint32_t out[32];
    uint32_t in[32];
    Digraph(int n_ = 0) : n(n_) {
        for (int i = 0; i < 32; ++i) out[i] = in[i] = 0;
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void remove_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    uint32_t nplus_closed(uint32_t S) const {
        uint32_t res = S, tmp = S;
        while (tmp) { int u = __builtin_ctz(tmp); res |= out[u]; tmp &= tmp - 1; }
        return res;
    }
    uint32_t npp_closed(uint32_t S) const { return nplus_closed(nplus_closed(S)); }
};

bool has_out_kernel(const Digraph& D, uint32_t mask) {
    if (mask == 0) return true;
    uint32_t adj[32];
    for (int i = 0; i < D.n; ++i) adj[i] = (D.out[i] | D.in[i]) & mask;
    bool found = false;
    auto dfs = [&](auto&& self, uint32_t cur, uint32_t avail, uint32_t dom) -> void {
        if (found) return;
        if (dom == mask) { found = true; return; }
        uint32_t pot = dom, tmp = avail;
        while (tmp) { int v = __builtin_ctz(tmp); pot |= (1u << v) | (D.out[v] & mask); tmp &= tmp - 1; }
        if (pot != mask) return;
        while (avail && !found) {
            int v = __builtin_ctz(avail);
            avail &= avail - 1;
            self(self, cur | (1u << v), avail & ~adj[v], dom | (1u << v) | (D.out[v] & mask));
        }
    };
    dfs(dfs, 0, mask, 0);
    return found;
}

bool is_out_kp(const Digraph& D, uint32_t mask) {
    for (uint32_t sub = mask; sub > 0; sub = (sub - 1) & mask) {
        if (__builtin_popcount(sub) <= 2) continue;
        if (!has_out_kernel(D, sub)) return false;
    }
    return true;
}

// 1. Exhaustive check of 4-vertex out-KP monotonicity across all 4096 4-vertex digraphs!
void verify_4v_monotonicity() {
    cout << "=== 1. Exhaustive 4-vertex out-KP monotonicity (all 4096 digraphs) ===" << endl;
    int pairs[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    int violations = 0, checked = 0;
    for (int bits = 0; bits < (1 << 12); ++bits) {
        Digraph D(4);
        for (int p = 0; p < 6; ++p) {
            if ((bits >> (2*p)) & 1) D.add_arc(pairs[p][0], pairs[p][1]);
            if ((bits >> (2*p + 1)) & 1) D.add_arc(pairs[p][1], pairs[p][0]);
        }
        if (is_out_kp(D, 15)) continue; // already out-KP
        // Check ALL tournament completions T of D: can ANY completion T be out-KP (transitive)?
        vector<int> free_pairs;
        Digraph base(4);
        for (int p = 0; p < 6; ++p) {
            int u = pairs[p][0], v = pairs[p][1];
            bool uv = D.has_arc(u, v), vu = D.has_arc(v, u);
            if (uv && !vu) base.add_arc(u, v);
            else if (!uv && vu) base.add_arc(v, u);
            else free_pairs.push_back(p);
        }
        int nf = free_pairs.size();
        for (int m = 0; m < (1 << nf); ++m) {
            Digraph T = base;
            for (int k = 0; k < nf; ++k) {
                int p = free_pairs[k];
                if ((m >> k) & 1) T.add_arc(pairs[p][0], pairs[p][1]);
                else T.add_arc(pairs[p][1], pairs[p][0]);
            }
            checked++;
            if (is_out_kp(T, 15)) {
                violations++;
            }
        }
    }
    cout << "Checked " << checked << " completions of all non-out-KP 4-digraphs: violations=" << violations << endl;
}

uint32_t npp_induced(const Digraph& D, uint32_t mask, uint32_t S) {
    uint32_t d1 = S, tmp = S;
    while (tmp) { int u = __builtin_ctz(tmp); d1 |= (D.out[u] & mask); tmp &= tmp - 1; }
    uint32_t d2 = d1; tmp = d1;
    while (tmp) { int u = __builtin_ctz(tmp); d2 |= (D.out[u] & mask); tmp &= tmp - 1; }
    return d2;
}

bool king_rl_succeeds(const Digraph& D, int u_idx) {
    // W = N+_U[u_idx] where U = {7..13}
    int qr[3] = {1, 2, 4};
    uint32_t W = (1u << (7 + u_idx));
    for (int d : qr) W |= (1u << (7 + (u_idx + d) % 7));
    uint32_t all = (1u << D.n) - 1;
    uint32_t R_u = all & ~D.nplus_closed(W);
    // Check if there exists ANY Q' in Q(D[R_u]) such that W \ N+_D(Q') has an out-1-kernel!
    // Even faster: find Q' in Q(D[R_u]) with dfs
    uint32_t adj[32];
    for (int i = 0; i < D.n; ++i) adj[i] = (D.out[i] | D.in[i]) & R_u;
    bool ok = false;
    auto dfs = [&](auto&& self, uint32_t cur, uint32_t avail) -> void {
        if (ok) return;
        if (npp_induced(D, R_u, cur) == R_u) {
            // Check W' = W \ N+_D(cur)
            uint32_t hit = 0, tmp = cur;
            while (tmp) { int x = __builtin_ctz(tmp); hit |= D.out[x]; tmp &= tmp - 1; }
            uint32_t Wp = W & ~hit;
            // Since W is u_idx -> C3, Wp has an out-1-kernel iff Wp != (W ^ (1<<(7+u_idx)))!
            if (Wp != (W ^ (1u << (7 + u_idx)))) {
                ok = true;
                return;
            }
        }
        if (npp_induced(D, R_u, cur | avail) != R_u) return;
        while (avail && !ok) {
            int v = __builtin_ctz(avail);
            avail &= avail - 1;
            self(self, cur | (1u << v), avail & ~adj[v]);
        }
    };
    dfs(dfs, 0, R_u);
    return ok;
}

bool exists_qk_avoiding(const Digraph& D, uint32_t E) {
    uint32_t all = (1u << D.n) - 1;
    uint32_t adj[32];
    for (int i = 0; i < D.n; ++i) adj[i] = (D.out[i] | D.in[i]) & all;
    bool found = false;
    auto dfs = [&](auto&& self, uint32_t cur, uint32_t avail) -> void {
        if (found) return;
        if (D.npp_closed(cur) == all) { found = true; return; }
        if (D.npp_closed(cur | avail) != all) return;
        while (avail && !found) {
            int v = __builtin_ctz(avail);
            avail &= avail - 1;
            self(self, cur | (1u << v), avail & ~adj[v]);
        }
    };
    dfs(dfs, 0, all & ~E);
    return found;
}

int max_indep_set(const Digraph& D) {
    uint32_t all = (1u << D.n) - 1;
    uint32_t adj[32];
    for (int i = 0; i < D.n; ++i) adj[i] = (D.out[i] | D.in[i]) & all;
    int best = 0;
    auto dfs = [&](auto&& self, int sz, uint32_t avail) -> void {
        if (sz + __builtin_popcount(avail) <= best) return;
        if (sz > best) best = sz;
        while (avail) {
            int v = __builtin_ctz(avail);
            avail &= avail - 1;
            self(self, sz + 1, avail & ~adj[v]);
        }
    };
    dfs(dfs, 0, all);
    return best;
}

// 2. SA attack on Paley_7 + Q + R (|R| = rsize): minimize # of succeeding kings in King RL!
void sa_paley7_R(int rsize, int restarts, int steps) {
    int n = 14 + rsize;
    mt19937 rng(1000 + rsize);
    // Editable pairs:
    // (a) back-arcs q -> u (49 possible, wait: keep u_i -> q_i fixed and no other u->q)
    // (b) arcs between R and Q (only q -> r if we assume no r -> q, or both!)
    // (c) arcs between R and U (both directions)
    // (d) arcs inside R
    struct Move { int u, v; bool single_dir; };
    vector<Move> moves;
    for (int q = 0; q < 7; ++q)
        for (int u = 0; u < 7; ++u)
            if (q != u) moves.push_back({q, 7 + u, true}); // back-arc q -> u
    for (int r = 14; r < n; ++r) {
        for (int q = 0; q < 7; ++q) moves.push_back({q, r, true}); // q -> r (no r -> q so U is sole in-cover!)
        for (int u = 7; u < 14; ++u) moves.push_back({r, u, false}); // 0, r->u, u->r
    }
    for (int r1 = 14; r1 < n; ++r1)
        for (int r2 = r1 + 1; r2 < n; ++r2)
            moves.push_back({r1, r2, false});

    int best_rl_ok = 7;
    int best_exact_ok = 7;
    Digraph bestD(n);

    for (int rep = 0; rep < restarts; ++rep) {
        Digraph D(n);
        for (int i = 0; i < 7; ++i) {
            D.add_arc(7 + i, i);
            for (int d : {1, 2, 4}) D.add_arc(7 + i, 7 + (i + d) % 7);
        }
        // Random init
        for (auto& mv : moves) {
            if (mv.single_dir) {
                if (rng() % 3 == 0) D.add_arc(mv.u, mv.v);
            } else {
                int m = rng() % 3;
                if (m == 1) D.add_arc(mv.u, mv.v);
                else if (m == 2) D.add_arc(mv.v, mv.u);
            }
        }
        auto eval = [&](const Digraph& G) -> int {
            if (!G.is_source_free()) return 100;
            int ok = 0;
            for (int i = 0; i < 7; ++i) if (king_rl_succeeds(G, i)) ok++;
            return ok;
        };
        int cur = eval(D);
        for (int s = 0; s < steps; ++s) {
            auto& mv = moves[rng() % moves.size()];
            int old_st = (D.has_arc(mv.u, mv.v) ? 1 : 0) | (D.has_arc(mv.v, mv.u) ? 2 : 0);
            int new_st;
            if (mv.single_dir) {
                new_st = old_st ^ 1;
            } else {
                new_st = (old_st + 1 + (rng() % 2)) % 3;
            }
            D.remove_arc(mv.u, mv.v);
            if (!mv.single_dir) D.remove_arc(mv.v, mv.u);
            if (new_st & 1) D.add_arc(mv.u, mv.v);
            if (new_st & 2) D.add_arc(mv.v, mv.u);

            int nxt = eval(D);
            double temp = 1.5 * (1.0 - (double)s / steps) + 0.05;
            if (nxt <= cur || uniform_real_distribution<>(0,1)(rng) < exp((cur - nxt) / temp)) {
                cur = nxt;
                if (cur < best_rl_ok) {
                    // Check alpha(D) <= 7!
                    if (max_indep_set(D) <= 7) {
                        best_rl_ok = cur;
                        bestD = D;
                        // Also check exact exists_qk_avoiding!
                        int ex = 0;
                        for (int i = 0; i < 7; ++i) {
                            uint32_t E = (1u<<i)|(1u<<((i+1)%7))|(1u<<((i+2)%7))|(1u<<((i+4)%7));
                            if (exists_qk_avoiding(D, E)) ex++;
                        }
                        best_exact_ok = min(best_exact_ok, ex);
                    }
                }
            } else {
                D.remove_arc(mv.u, mv.v);
                if (!mv.single_dir) D.remove_arc(mv.v, mv.u);
                if (old_st & 1) D.add_arc(mv.u, mv.v);
                if (old_st & 2) D.add_arc(mv.v, mv.u);
            }
        }
    }
    cout << "SA Paley_7+Q+R (|R|=" << rsize << ", alpha<=7): min_king_RL_ok=" << best_rl_ok
         << "/7, min_exact_king_avoid=" << best_exact_ok << "/7" << endl;
    if (best_rl_ok <= 1) {
        cout << "  FOUND <=1 KING RL OK! exact_ok=" << best_exact_ok << "/7" << endl;
    }
}

int main() {
    verify_4v_monotonicity();
    cout << "\n=== 2. SA on Paley_7 + Q + R (alpha(D) <= 7) ===" << endl;
    for (int r = 1; r <= 5; ++r) {
        sa_paley7_R(r, 25, 1500);
    }
    return 0;
}
