#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

using namespace std;

// Search for n=10 SC oriented/general digraph with alpha(D)=2, w > 0 (integer weights),
// strict Heavy-IS-free: w(S) < w(N^+(S)) for all IS S of size 1, 2,
// unique max-weight IS I* (size 2), B(I*) != empty,
// minimizing max(Phi_1QK, B(I*)_hit) / W.

struct State {
    int n = 10;
    uint16_t out[10];
    uint16_t in[10];
    int w[10];
};

static bool is_sc(const State& s) {
    uint16_t full = (1u << s.n) - 1;
    uint16_t vis = 1, fr = 1;
    while (fr) {
        uint16_t nxt = 0, f = fr;
        while (f) { int u = __builtin_ctz(f); f &= f - 1; nxt |= s.out[u]; }
        fr = nxt & (~vis) & full;
        vis |= fr;
    }
    if (vis != full) return false;
    vis = 1; fr = 1;
    while (fr) {
        uint16_t nxt = 0, f = fr;
        while (f) { int u = __builtin_ctz(f); f &= f - 1; nxt |= s.in[u]; }
        fr = nxt & (~vis) & full;
        vis |= fr;
    }
    return vis == full;
}

struct Eval {
    bool valid_alpha2_sc = false;
    bool strict_his = false;
    bool unique_istar = false;
    bool has_b = false;
    int W = 0;
    int phi_1qk = 0;
    int b_hit = 0;
    int his_deficit = 0; // sum of max(0, w(S) - w(N^+(S)) + 1)
    int alpha3_count = 0;
    uint16_t istar = 0;
    uint16_t B = 0;
};

static Eval evaluate(const State& s) {
    Eval e;
    int n = s.n;
    uint16_t full = (1u << n) - 1;
    uint16_t adj[10];
    for (int i = 0; i < n; ++i) {
        adj[i] = s.out[i] | s.in[i] | (1u << i);
        e.W += s.w[i];
    }
    // Check alpha(D) <= 2 (no independent triple)
    int a3 = 0;
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            if ((adj[i] >> j) & 1u) continue;
            uint16_t non = full & ~(adj[i] | adj[j]);
            non &= ~((1u << (j + 1)) - 1);
            a3 += __builtin_popcount(non);
        }
    }
    e.alpha3_count = a3;
    if (a3 > 0) return e;
    if (!is_sc(s)) return e;
    e.valid_alpha2_sc = true;

    // Compute N2 for all vertices
    uint16_t n1[10], n2[10];
    for (int i = 0; i < n; ++i) {
        n1[i] = s.out[i] | (1u << i);
        uint16_t m = n1[i];
        for (uint16_t o = s.out[i]; o; o &= o - 1) m |= s.out[__builtin_ctz(o)];
        n2[i] = m;
    }

    // Collect all IS of size 1, 2; check strict HIS and find max-weight IS I*
    int best_w = -1;
    int best_cnt = 0;
    uint16_t best_mask = 0;
    int def = 0;

    auto wmask = [&](uint16_t m) {
        int sum = 0;
        for (uint16_t t = m; t; t &= t - 1) sum += s.w[__builtin_ctz(t)];
        return sum;
    };

    // Size 1
    for (int i = 0; i < n; ++i) {
        int wi = s.w[i];
        int wout = wmask(s.out[i]);
        if (wi >= wout) def += (wi - wout + 1);
        if (wi > best_w) { best_w = wi; best_cnt = 1; best_mask = (1u << i); }
        else if (wi == best_w) { ++best_cnt; }
    }
    // Size 2
    vector<pair<int,int>> is2;
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            if ((adj[i] >> j) & 1u) continue;
            is2.push_back({i, j});
            int wij = s.w[i] + s.w[j];
            int wout = wmask(s.out[i] | s.out[j]);
            if (wij >= wout) def += (wij - wout + 1);
            if (wij > best_w) { best_w = wij; best_cnt = 1; best_mask = (1u << i) | (1u << j); }
            else if (wij == best_w) { ++best_cnt; }
        }
    }
    e.his_deficit = def;
    e.strict_his = (def == 0);
    e.unique_istar = (best_cnt == 1);
    e.istar = best_mask;

    // B(I*) = V \ N^{++}[I*]
    uint16_t reach2 = 0;
    for (uint16_t t = best_mask; t; t &= t - 1) reach2 |= n2[__builtin_ctz(t)];
    e.B = full & ~reach2;
    e.has_b = (e.B != 0);

    // Phi_1QK and B(I*)_hit
    int phi1 = 0, bhit = 0;
    for (int i = 0; i < n; ++i) {
        if (n2[i] == full) {
            int c = wmask(n1[i]);
            if (c > phi1) phi1 = c;
            if ((e.B >> i) & 1u) {
                if (c > bhit) bhit = c;
            }
        }
    }
    for (auto [i, j] : is2) {
        if ((n2[i] | n2[j]) == full) {
            if (((e.B >> i) & 1u) || ((e.B >> j) & 1u)) {
                int c = wmask(n1[i] | n1[j]);
                if (c > bhit) bhit = c;
            }
        }
    }
    e.phi_1qk = phi1;
    e.b_hit = bhit;
    return e;
}

int main() {
    mt19937 rng(12345);
    // Start from a tournament on 10 vertices, delete a few arcs to get alpha=2, run SA!
    double best_ratio_both = 1.0;
    double best_ratio_bhit = 1.0;
    State best_both{}, best_bhit{};
    Eval best_e_both{}, best_e_bhit{};

    for (int restart = 0; restart < 200; ++restart) {
        State cur{};
        cur.n = 10;
        // Random tournament
        for (int i = 0; i < 10; ++i) {
            cur.w[i] = 50 + (rng() % 200);
            for (int j = i + 1; j < 10; ++j) {
                if (rng() & 1) { cur.out[i] |= (1u << j); cur.in[j] |= (1u << i); }
                else { cur.out[j] |= (1u << i); cur.in[i] |= (1u << j); }
            }
        }
        // Remove 3..6 random arcs while keeping alpha <= 2
        for (int k = 0; k < 5; ++k) {
            int u = rng() % 10, v = rng() % 10;
            if (u == v) continue;
            State nxt = cur;
            nxt.out[u] &= ~(1u << v); nxt.in[v] &= ~(1u << u);
            nxt.out[v] &= ~(1u << u); nxt.in[u] &= ~(1u << v);
            if (evaluate(nxt).valid_alpha2_sc) cur = nxt;
        }

        auto score_fn = [&](const Eval& e) -> double {
            if (!e.valid_alpha2_sc) return 1e9 + e.alpha3_count * 1e6;
            double pen = 0.0;
            if (!e.has_b) pen += 5.0;
            if (!e.unique_istar) pen += 0.5;
            pen += 20.0 * ((double)e.his_deficit / max(1, e.W));
            double ratio = (double)max(e.phi_1qk, e.b_hit) / max(1, e.W);
            return pen + ratio;
        };

        Eval ce = evaluate(cur);
        double csc = score_fn(ce);

        for (int step = 0; step < 3000; ++step) {
            State nxt = cur;
            int mv = rng() % 10;
            if (mv < 6) {
                // Weight move
                int v = rng() % 10;
                int delta = (int)(rng() % 81) - 40;
                nxt.w[v] = max(1, min(1000, nxt.w[v] + delta));
            } else {
                // Arc flip / delete / add (oriented)
                int u = rng() % 10, v = rng() % 10;
                if (u == v) continue;
                int mode = rng() % 3; // 0: none, 1: u->v, 2: v->u
                nxt.out[u] &= ~(1u << v); nxt.in[v] &= ~(1u << u);
                nxt.out[v] &= ~(1u << u); nxt.in[u] &= ~(1u << v);
                if (mode == 1) { nxt.out[u] |= (1u << v); nxt.in[v] |= (1u << u); }
                else if (mode == 2) { nxt.out[v] |= (1u << u); nxt.in[u] |= (1u << v); }
            }
            Eval ne = evaluate(nxt);
            double nsc = score_fn(ne);
            double temp = 0.05 * pow(0.01, (double)step / 3000.0);
            if (nsc <= csc || exp((csc - nsc) / temp) > (double)(rng() % 10000) / 10000.0) {
                cur = nxt; ce = ne; csc = nsc;
                if (ce.valid_alpha2_sc && ce.strict_his && ce.unique_istar && ce.has_b) {
                    double rb = (double)max(ce.phi_1qk, ce.b_hit) / ce.W;
                    double rh = (double)ce.b_hit / ce.W;
                    if (rb < best_ratio_both) {
                        best_ratio_both = rb;
                        best_both = cur;
                        best_e_both = ce;
                    }
                    if (rh < best_ratio_bhit) {
                        best_ratio_bhit = rh;
                        best_bhit = cur;
                        best_e_bhit = ce;
                    }
                }
            }
        }
    }

    auto dump = [&](const char* name, const State& s, const Eval& e) {
        cout << name << ": W=" << e.W << " phi1=" << e.phi_1qk
             << " bhit=" << e.b_hit << " ratio_both=" << (double)max(e.phi_1qk, e.b_hit) / e.W
             << " ratio_bhit=" << (double)e.b_hit / e.W
             << " istar=" << e.istar << " B=" << e.B << "\n";
        cout << "  w = [";
        for (int i = 0; i < 10; ++i) cout << s.w[i] << (i + 1 < 10 ? ", " : "]\n");
        cout << "  out = [";
        for (int i = 0; i < 10; ++i) cout << s.out[i] << (i + 1 < 10 ? ", " : "]\n");
    };
    if (best_ratio_both < 1.0) dump("BEST_BOTH", best_both, best_e_both);
    if (best_ratio_bhit < 1.0) dump("BEST_BHIT", best_bhit, best_e_bhit);
    return 0;
}
