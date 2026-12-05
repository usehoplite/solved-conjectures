#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n_) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    void rem_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
};

static inline int popc(uint64_t x) { return __builtin_popcountll(x); }

// Compute penalty for even-n oriented Delta+<=6 min-CE conditions:
// 1) source-free (d- >= 1) and delta+ >= 2
// 2) Thm 3.B: |S_init(v)| - |U(v)| >= d+(v) + 3
// 3) Sharpened Thm 1: |S_init(v)| >= 2 * max_{s in S_init(v)} d+(s) + 5
// 4) Lemma B1: no u != v with N-(v) <= N-(u) and N+(u) <= N+(v)
struct EvalResult {
    int pen_3B;
    int pen_T1;
    int pen_B1;
    int pen_deg;
    int total() const { return 10 * pen_deg + 3 * pen_3B + 3 * pen_T1 + 2 * pen_B1; }
    int core() const { return pen_deg + pen_3B + pen_T1 + pen_B1; }
};

EvalResult evaluate(const Digraph& D) {
    int n = D.n;
    int pen_deg = 0, pen_3B = 0, pen_T1 = 0, pen_B1 = 0;
    int dplus[64];
    for (int v = 0; v < n; ++v) {
        dplus[v] = popc(D.out[v]);
        if (dplus[v] < 2) pen_deg += (2 - dplus[v]);
        if (dplus[v] > 6) pen_deg += (dplus[v] - 6);
        if (D.in[v] == 0) pen_deg += 3;
    }
    for (int v = 0; v < n; ++v) {
        uint64_t Nv = D.out[v] | (1ULL << v);
        uint64_t S = 0;
        int max_ds = 0;
        for (int s = 0; s < n; ++s) {
            if ((Nv >> s) & 1ULL) continue;
            if (D.in[s] != 0 && (D.in[s] & ~Nv) == 0) {
                S |= (1ULL << s);
                if (dplus[s] > max_ds) max_ds = dplus[s];
            }
        }
        int s_cnt = popc(S);
        uint64_t U = 0;
        uint64_t tmp = S;
        while (tmp) {
            int s = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            U |= D.out[s];
        }
        U &= ~(Nv | S);
        int u_cnt = popc(U);
        int need_3B = dplus[v] + 3;
        if (s_cnt - u_cnt < need_3B) pen_3B += (need_3B - (s_cnt - u_cnt));
        int need_T1 = (s_cnt > 0 ? 2 * max_ds + 5 : 9);
        if (s_cnt < need_T1) pen_T1 += (need_T1 - s_cnt);
    }
    for (int u = 0; u < n; ++u) {
        for (int v = 0; v < n; ++v) {
            if (u == v) continue;
            if ((D.in[v] & ~D.in[u]) == 0 && (D.out[u] & ~D.out[v]) == 0) {
                pen_B1++;
            }
        }
    }
    return {pen_3B, pen_T1, pen_B1, pen_deg};
}

int main() {
    mt19937_64 rng(20261205ULL);
    vector<int> sizes = {18, 22, 26, 30, 36, 42, 48};
    for (int n : sizes) {
        int best_core = 1e9;
        EvalResult best_res{0, 0, 0, 0};
        int best_w1 = -1;
        int restarts = (n <= 30 ? 8 : 5);
        int steps = (n <= 30 ? 25000 : 12000);
        for (int r = 0; r < restarts; ++r) {
            Digraph D(n);
            // Seed with a hub-leaf-like oriented structure (Delta+ <= 6)
            int hubs = max(4, n / 4);
            for (int u = 0; u < n; ++u) {
                int target_d = (u < hubs ? 6 : 2 + (rng() % 3));
                int tries = 0;
                while (popc(D.out[u]) < target_d && tries++ < 40) {
                    int v = rng() % n;
                    if (v == u || D.has_arc(u, v) || D.has_arc(v, u)) continue;
                    D.add_arc(u, v);
                }
            }
            EvalResult cur = evaluate(D);
            double T = 4.0;
            for (int st = 0; st < steps; ++st) {
                if (st % 500 == 0) T *= 0.94;
                int move = rng() % 3;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if (move == 0) {
                    // Toggle arc (respecting orientation and Delta+ <= 6)
                    bool had = D.has_arc(u, v);
                    if (had) {
                        if (popc(D.out[u]) <= 2) continue;
                        D.rem_arc(u, v);
                        EvalResult nxt = evaluate(D);
                        int diff = nxt.total() - cur.total();
                        if (diff <= 0 || uniform_real_distribution<double>(0, 1)(rng) < exp(-diff / T)) {
                            cur = nxt;
                        } else {
                            D.add_arc(u, v);
                        }
                    } else {
                        if (D.has_arc(v, u) || popc(D.out[u]) >= 6) continue;
                        D.add_arc(u, v);
                        EvalResult nxt = evaluate(D);
                        int diff = nxt.total() - cur.total();
                        if (diff <= 0 || uniform_real_distribution<double>(0, 1)(rng) < exp(-diff / T)) {
                            cur = nxt;
                        } else {
                            D.rem_arc(u, v);
                        }
                    }
                } else if (move == 1) {
                    // Rewire one out-arc of u from v1 to v2
                    if (D.out[u] == 0) continue;
                    int v1 = -1;
                    int k = rng() % popc(D.out[u]);
                    uint64_t tmp = D.out[u];
                    while (k--) tmp &= tmp - 1;
                    v1 = __builtin_ctzll(tmp);
                    int v2 = v;
                    if (v2 == v1 || D.has_arc(u, v2) || D.has_arc(v2, u)) continue;
                    D.rem_arc(u, v1);
                    D.add_arc(u, v2);
                    EvalResult nxt = evaluate(D);
                    int diff = nxt.total() - cur.total();
                    if (diff <= 0 || uniform_real_distribution<double>(0, 1)(rng) < exp(-diff / T)) {
                        cur = nxt;
                    } else {
                        D.rem_arc(u, v2);
                        D.add_arc(u, v1);
                    }
                } else {
                    // Flip orientation of arc u -> v
                    if (!D.has_arc(u, v) || popc(D.out[u]) <= 2 || popc(D.out[v]) >= 6) continue;
                    D.rem_arc(u, v);
                    D.add_arc(v, u);
                    EvalResult nxt = evaluate(D);
                    int diff = nxt.total() - cur.total();
                    if (diff <= 0 || uniform_real_distribution<double>(0, 1)(rng) < exp(-diff / T)) {
                        cur = nxt;
                    } else {
                        D.rem_arc(v, u);
                        D.add_arc(u, v);
                    }
                }
                if (cur.core() < best_core) {
                    best_core = cur.core();
                    best_res = cur;
                    int w1 = 0;
                    for (int i = 0; i < n; ++i) if (popc(D.in[i]) == 1) w1++;
                    best_w1 = w1;
                }
            }
        }
        cout << "n=" << n << " best_core=" << best_core
             << " (3B=" << best_res.pen_3B << ", T1=" << best_res.pen_T1
             << ", B1=" << best_res.pen_B1 << ", deg=" << best_res.pen_deg
             << ", |W1|=" << best_w1 << ")\n";
    }
    return 0;
}
