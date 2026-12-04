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

void sa_exact_king_avoid(int rsize, bool enforce_alpha7, int restarts, int steps) {
    int n = 14 + rsize;
    mt19937 rng(3000 + rsize * 10 + (enforce_alpha7 ? 1 : 0));
    struct Move { int u, v; bool single_dir; };
    vector<Move> moves;
    for (int q = 0; q < 7; ++q)
        for (int u = 0; u < 7; ++u)
            if (q != u) moves.push_back({q, 7 + u, true}); // back-arc q -> u
    for (int r = 14; r < n; ++r) {
        for (int q = 0; q < 7; ++q) moves.push_back({q, r, true}); // q -> r
        for (int u = 7; u < 14; ++u) moves.push_back({r, u, false}); // 0, r->u, u->r
    }
    for (int r1 = 14; r1 < n; ++r1)
        for (int r2 = r1 + 1; r2 < n; ++r2)
            moves.push_back({r1, r2, false});

    int best_ok = 7;
    Digraph bestD(n);

    for (int rep = 0; rep < restarts; ++rep) {
        Digraph D(n);
        for (int i = 0; i < 7; ++i) {
            D.add_arc(7 + i, i);
            for (int d : {1, 2, 4}) D.add_arc(7 + i, 7 + (i + d) % 7);
        }
        for (auto& mv : moves) {
            if (mv.single_dir) {
                if (rng() % 4 == 0) D.add_arc(mv.u, mv.v);
            } else {
                int m = rng() % 3;
                if (m == 1) D.add_arc(mv.u, mv.v);
                else if (m == 2) D.add_arc(mv.v, mv.u);
            }
        }
        auto eval = [&](const Digraph& G) -> int {
            if (!G.is_source_free()) return 100;
            if (enforce_alpha7 && max_indep_set(G) > 7) return 50;
            int ok = 0;
            for (int i = 0; i < 7; ++i) {
                uint32_t E = (1u<<i)|(1u<<((i+1)%7))|(1u<<((i+2)%7))|(1u<<((i+4)%7));
                if (exists_qk_avoiding(G, E)) ok++;
            }
            return ok;
        };
        int cur = eval(D);
        if (cur < best_ok) { best_ok = cur; bestD = D; }
        for (int s = 0; s < steps; ++s) {
            auto& mv = moves[rng() % moves.size()];
            int old_st = (D.has_arc(mv.u, mv.v) ? 1 : 0) | (D.has_arc(mv.v, mv.u) ? 2 : 0);
            int new_st = mv.single_dir ? (old_st ^ 1) : ((old_st + 1 + (rng() % 2)) % 3);
            D.remove_arc(mv.u, mv.v);
            if (!mv.single_dir) D.remove_arc(mv.v, mv.u);
            if (new_st & 1) D.add_arc(mv.u, mv.v);
            if (new_st & 2) D.add_arc(mv.v, mv.u);

            int nxt = eval(D);
            double temp = 1.0 * (1.0 - (double)s / steps) + 0.05;
            if (nxt <= cur || uniform_real_distribution<>(0,1)(rng) < exp((cur - nxt) / temp)) {
                cur = nxt;
                if (cur < best_ok) { best_ok = cur; bestD = D; }
            } else {
                D.remove_arc(mv.u, mv.v);
                if (!mv.single_dir) D.remove_arc(mv.v, mv.u);
                if (old_st & 1) D.add_arc(mv.u, mv.v);
                if (old_st & 2) D.add_arc(mv.v, mv.u);
            }
            if (best_ok <= 1) break;
        }
        if (best_ok <= 1) break;
    }
    cout << "SA Exact King Avoid |R|=" << rsize << " alpha7=" << enforce_alpha7
         << ": min_kings_avoidable=" << best_ok << "/7" << endl;
    if (best_ok <= 1) {
        cout << "  FOUND <=1 KING AVOIDABLE! alpha=" << max_indep_set(bestD) << endl;
    }
}

int main() {
    for (int r : {0, 1, 2, 3, 4, 6, 7}) {
        sa_exact_king_avoid(r, true, 20, 800);
    }
    cout << "--- Now WITHOUT alpha<=7 constraint ---" << endl;
    for (int r : {1, 2, 3, 5, 7}) {
        sa_exact_king_avoid(r, false, 20, 800);
    }
    return 0;
}
