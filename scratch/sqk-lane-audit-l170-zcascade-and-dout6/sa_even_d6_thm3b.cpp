#include <bits/stdc++.h>
using namespace std;

// Bounded SA searching for an oriented source-free digraph with 2 <= d^+(v) <= DMAX
// minimizing total Thm 3.B deficit: sum_v max(0, d^+(v) + 2 + e - (|S_init(v)| - |U(v)|)).
static inline int popcnt64(uint64_t x) { return __builtin_popcountll(x); }

struct Result {
    int best_def;
    int n;
    int dmax;
    int e;
    int min_in;
    int max_in;
    int w1_cnt;
    long long evals;
};

int eval_thm3b(int n, const vector<uint64_t>& outm, const vector<uint64_t>& inm, int e) {
    int def = 0;
    uint64_t all_mask = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    for (int v = 0; v < n; ++v) {
        int dp = popcnt64(outm[v]);
        if (dp < 2) { def += 50 * (2 - dp); }
        if (inm[v] == 0) { def += 50; }
        uint64_t npv = outm[v] | (1ULL << v);
        uint64_t h0 = all_mask & ~npv;
        uint64_t sinit = 0;
        uint64_t u_set = 0;
        uint64_t rem = h0;
        while (rem) {
            int u = __builtin_ctzll(rem);
            rem &= rem - 1;
            if (inm[u] != 0 && (inm[u] & ~npv) == 0) {
                sinit |= (1ULL << u);
                u_set |= (outm[u] & h0);
            }
        }
        u_set &= ~sinit;
        int margin = popcnt64(sinit) - popcnt64(u_set) - (dp + 2 + e);
        if (margin < 0) def += -margin;
    }
    return def;
}

Result run_sa(int n, int dmax, int e, uint64_t seed, int steps) {
    mt19937_64 rng(seed);
    vector<uint64_t> outm(n, 0), inm(n, 0);
    // Initialize oriented graph with out-degrees in [2, dmax]
    for (int u = 0; u < n; ++u) {
        int target = 2 + (rng() % (dmax - 1));
        int tries = 0;
        while (popcnt64(outm[u]) < target && tries < 200) {
            ++tries;
            int v = rng() % n;
            if (v == u) continue;
            if ((outm[u] >> v) & 1ULL) continue;
            if ((outm[v] >> u) & 1ULL) continue; // oriented
            outm[u] |= (1ULL << v);
            inm[v] |= (1ULL << u);
        }
    }
    int cur = eval_thm3b(n, outm, inm, e);
    int best = cur;
    vector<uint64_t> best_out = outm, best_in = inm;

    double T0 = 3.0, T1 = 0.05;
    for (int it = 0; it < steps; ++it) {
        if (best == 0) break;
        double temp = T0 * pow(T1 / T0, (double)it / steps);
        int move_type = rng() % 3;
        if (move_type == 0) {
            // Add or remove an arc respecting oriented & 2 <= d^+ <= dmax
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            bool has_uv = (outm[u] >> v) & 1ULL;
            if (has_uv) {
                if (popcnt64(outm[u]) <= 2) continue;
                outm[u] &= ~(1ULL << v);
                inm[v] &= ~(1ULL << u);
                int nxt = eval_thm3b(n, outm, inm, e);
                int diff = nxt - cur;
                if (diff <= 0 || uniform_real_distribution<double>(0, 1)(rng) < exp(-diff / temp)) {
                    cur = nxt;
                    if (cur < best) { best = cur; best_out = outm; best_in = inm; }
                } else {
                    outm[u] |= (1ULL << v);
                    inm[v] |= (1ULL << u);
                }
            } else {
                if (((outm[v] >> u) & 1ULL) || popcnt64(outm[u]) >= dmax) continue;
                outm[u] |= (1ULL << v);
                inm[v] |= (1ULL << u);
                int nxt = eval_thm3b(n, outm, inm, e);
                int diff = nxt - cur;
                if (diff <= 0 || uniform_real_distribution<double>(0, 1)(rng) < exp(-diff / temp)) {
                    cur = nxt;
                    if (cur < best) { best = cur; best_out = outm; best_in = inm; }
                } else {
                    outm[u] &= ~(1ULL << v);
                    inm[v] &= ~(1ULL << u);
                }
            }
        } else if (move_type == 1) {
            // Rewire u->v1 to u->v2
            int u = rng() % n;
            if (outm[u] == 0) continue;
            int deg = popcnt64(outm[u]);
            int idx = rng() % deg;
            int v1 = -1;
            uint64_t tmp = outm[u];
            for (int k = 0; k <= idx; ++k) { v1 = __builtin_ctzll(tmp); tmp &= tmp - 1; }
            int v2 = rng() % n;
            if (v2 == u || v2 == v1 || ((outm[u] >> v2) & 1ULL) || ((outm[v2] >> u) & 1ULL)) continue;
            outm[u] &= ~(1ULL << v1); inm[v1] &= ~(1ULL << u);
            outm[u] |= (1ULL << v2); inm[v2] |= (1ULL << u);
            int nxt = eval_thm3b(n, outm, inm, e);
            int diff = nxt - cur;
            if (diff <= 0 || uniform_real_distribution<double>(0, 1)(rng) < exp(-diff / temp)) {
                cur = nxt;
                if (cur < best) { best = cur; best_out = outm; best_in = inm; }
            } else {
                outm[u] &= ~(1ULL << v2); inm[v2] &= ~(1ULL << u);
                outm[u] |= (1ULL << v1); inm[v1] |= (1ULL << u);
            }
        } else {
            // Reverse an arc u->v to v->u
            int u = rng() % n;
            if (popcnt64(outm[u]) <= 2) continue;
            int deg = popcnt64(outm[u]);
            int idx = rng() % deg;
            int v = -1;
            uint64_t tmp = outm[u];
            for (int k = 0; k <= idx; ++k) { v = __builtin_ctzll(tmp); tmp &= tmp - 1; }
            if (popcnt64(outm[v]) >= dmax) continue;
            outm[u] &= ~(1ULL << v); inm[v] &= ~(1ULL << u);
            outm[v] |= (1ULL << u); inm[u] |= (1ULL << v);
            int nxt = eval_thm3b(n, outm, inm, e);
            int diff = nxt - cur;
            if (diff <= 0 || uniform_real_distribution<double>(0, 1)(rng) < exp(-diff / temp)) {
                cur = nxt;
                if (cur < best) { best = cur; best_out = outm; best_in = inm; }
            } else {
                outm[v] &= ~(1ULL << u); inm[u] &= ~(1ULL << v);
                outm[u] |= (1ULL << v); inm[v] |= (1ULL << u);
            }
        }
    }
    int min_in = 999, max_in = 0, w1 = 0;
    for (int i = 0; i < n; ++i) {
        int di = popcnt64(best_in[i]);
        min_in = min(min_in, di);
        max_in = max(max_in, di);
        if (di == 1) ++w1;
    }
    return {best, n, dmax, e, min_in, max_in, w1, steps};
}

int main() {
    vector<tuple<int,int,int>> configs = {
        {16, 6, 1}, {20, 6, 1}, {24, 6, 1}, {28, 6, 1}, {36, 6, 1}, {48, 6, 1},
        {17, 6, 0}, {21, 6, 0}, {25, 6, 0}, {31, 6, 0}
    };
    for (auto [n, dmax, e] : configs) {
        int best_all = 1e9;
        Result best_r{};
        for (int r = 0; r < 6; ++r) {
            auto res = run_sa(n, dmax, e, 10007ULL * n + 97ULL * r + 13ULL * e, 40000);
            if (res.best_def < best_all) { best_all = res.best_def; best_r = res; }
        }
        cout << "n=" << n << " D+<=" << dmax << " e=" << e
             << " best_thm3b_def=" << best_r.best_def
             << " d-=[" << best_r.min_in << "," << best_r.max_in << "]"
             << " |W1|=" << best_r.w1_cnt << "\n";
    }
    return 0;
}
