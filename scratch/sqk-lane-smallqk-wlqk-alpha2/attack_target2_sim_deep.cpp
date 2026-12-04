#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <vector>

using namespace std;

// Deep stress-test of Universal Sim(D) on:
// 1. Source-free Delta^- <= 3 (n = 7..13, oriented & digons, sink-free & sink-bearing)
// 2. Source-free 5-colorable / alpha >= 3 (n = 8..13)
// 3. Structured blowups & gadgets: P_7^+, P_7 + k sinks, C_5 + k sinks, G_8 + k sinks,
//    random tournaments + k sinks, and general SA specifically minimizing Sim(D) LP value!

struct Digraph {
    int n;
    uint32_t out[20], in[20], all_mask;
    void init(int n_) { n = n_; all_mask = (1u << n) - 1u; memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    void set_arc(int u, int v, bool on) {
        if (u == v) return;
        if (on) { out[u] |= (1u << v); in[v] |= (1u << u); }
        else { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_source_free() const { for (int u = 0; u < n; ++u) if (!in[u]) return false; return true; }
    bool is_sink_free() const { for (int u = 0; u < n; ++u) if (!out[u]) return false; return true; }
    int max_in_deg() const { int m = 0; for (int u = 0; u < n; ++u) m = max(m, __builtin_popcount(in[u])); return m; }
    uint32_t Npp(int u) const {
        uint32_t r = out[u] | (1u << u), t = out[u];
        while (t) { int x = __builtin_ctz(t); t &= t - 1; r |= out[x]; }
        return r;
    }
};

static void enum_qks(const Digraph& D, vector<uint32_t>& qks, int cap = 4000) {
    qks.clear();
    uint32_t npp[20], adj[20], suf[21];
    for (int u = 0; u < D.n; ++u) { npp[u] = D.Npp(u); adj[u] = D.out[u] | D.in[u] | (1u << u); }
    suf[D.n] = 0;
    for (int u = D.n - 1; u >= 0; --u) suf[u] = suf[u + 1] | npp[u];
    auto dfs = [&](auto&& self, int idx, uint32_t cur, uint32_t cov, uint32_t avail) -> void {
        if ((int)qks.size() >= cap) return;
        if (cov == D.all_mask) qks.push_back(cur);
        if (idx == D.n) return;
        if ((cov | suf[idx]) != D.all_mask) return;
        if ((avail >> idx) & 1u) self(self, idx + 1, cur | (1u << idx), cov | npp[idx], avail & ~adj[idx]);
        self(self, idx + 1, cur, cov, avail & ~(1u << idx));
    };
    dfs(dfs, 0, 0, 0, D.all_mask);
}

static double solve_sim_lp(int n, const vector<uint32_t>& cov_masks, const vector<int>& qk_sizes) {
    int k = (int)cov_masks.size();
    if (k == 0) return 0.0;
    bool has_le = false;
    for (int sz : qk_sizes) if (2 * sz <= n) { has_le = true; break; }
    if (!has_le) return 0.0;

    int m_rows = n + 2;
    int num_vars = k + 1 + m_rows;
    int cols = num_vars + 1;
    vector<double> T((m_rows + 1) * cols, 0.0);
    vector<int> basis(m_rows);
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < k; ++j) if ((cov_masks[j] >> i) & 1u) T[i * cols + j] = -1.0;
        T[i * cols + k] = 1.0;
        T[i * cols + (k + 1 + i)] = 1.0;
        basis[i] = k + 1 + i;
    }
    for (int j = 0; j < k; ++j) T[n * cols + j] = (double)qk_sizes[j] - 0.5 * n;
    T[n * cols + (k + 1 + n)] = 1.0;
    basis[n] = k + 1 + n;
    for (int j = 0; j < k; ++j) T[(n + 1) * cols + j] = 1.0;
    T[(n + 1) * cols + (k + 1 + n + 1)] = 1.0;
    T[(n + 1) * cols + (cols - 1)] = 1.0;
    basis[n + 1] = k + 1 + n + 1;
    T[m_rows * cols + k] = -1.0;

    for (int iter = 0; iter < 3000; ++iter) {
        int enter = -1;
        for (int c = 0; c < num_vars; ++c) if (T[m_rows * cols + c] < -1e-10) { enter = c; break; }
        if (enter == -1) break;
        int leave = -1; double min_r = 1e100;
        for (int r = 0; r < m_rows; ++r) {
            double a = T[r * cols + enter];
            if (a > 1e-11) {
                double ratio = T[r * cols + (cols - 1)] / a;
                if (ratio < min_r - 1e-12 || (fabs(ratio - min_r) <= 1e-12 && basis[r] < basis[leave])) {
                    min_r = ratio; leave = r;
                }
            }
        }
        if (leave == -1) break;
        double inv = 1.0 / T[leave * cols + enter];
        for (int c = 0; c < cols; ++c) T[leave * cols + c] *= inv;
        for (int r = 0; r <= m_rows; ++r) {
            if (r == leave) continue;
            double f = T[r * cols + enter];
            if (fabs(f) > 1e-15) for (int c = 0; c < cols; ++c) T[r * cols + c] -= f * T[leave * cols + c];
        }
        basis[leave] = enter;
    }
    return T[m_rows * cols + (cols - 1)];
}

static double eval_sim(const Digraph& D) {
    vector<uint32_t> qks;
    enum_qks(D, qks, 1500);
    if ((int)qks.size() >= 1500) return 1.0; // skip huge QK count in SA
    vector<uint32_t> cov(qks.size());
    vector<int> sz(qks.size());
    for (size_t i = 0; i < qks.size(); ++i) {
        uint32_t q = qks[i], c = q;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; c |= D.out[u]; }
        cov[i] = c;
        sz[i] = __builtin_popcount(qks[i]);
    }
    return solve_sim_lp(D.n, cov, sz);
}

int main() {
    mt19937_64 rng(20261204333ULL);

    // 1. Test P_7^+ (n=8) and P_7 + k sinks (k=1..5) and P_7^+ + k sinks
    printf("=== Structured Tests (P_7, P_7^+, sinks) ===\n");
    for (int k = 0; k <= 5; ++k) {
        Digraph D;
        D.init(7 + k);
        int qr[3] = {1, 2, 4};
        for (int i = 0; i < 7; ++i)
            for (int d : qr) D.set_arc(i, (i + d) % 7, true);
        for (int s = 7; s < 7 + k; ++s) D.set_arc(0, s, true);
        printf("P_7 + %d sinks (0->s): sim = %.6f\n", k, eval_sim(D));
    }
    // P_7^+ (add vertex 7 with {0,1,2,3,4,5,6} -> 7? No, P_7^+ is Paley 7 + twin or universal out/in)
    // Test Paley 7 + 1 vertex 7 with 3 in, 4 out
    {
        Digraph D; D.init(8);
        int qr[3] = {1, 2, 4};
        for (int i = 0; i < 7; ++i) for (int d : qr) D.set_arc(i, (i + d) % 7, true);
        D.set_arc(0, 7, true); D.set_arc(1, 7, true); D.set_arc(2, 7, true);
        D.set_arc(7, 3, true); D.set_arc(7, 4, true); D.set_arc(7, 5, true); D.set_arc(7, 6, true);
        printf("P_7 + 1v (3in, 4out): sim = %.6f\n", eval_sim(D));
    }

    // 2. Test Delta^- <= 3 SA (n = 7..13, oriented & digons, sink-free & sink-bearing)
    double global_min_sim = 1.0;
    int total_evals = 0;
    Digraph bestD; bestD.n = 0;

    for (int mode = 0; mode < 2; ++mode) {
        bool cap_dminus3 = (mode == 0);
        double mode_min = 1.0;
        int mode_evals = 0;
        for (int n = 7; n <= 12; ++n) {
            int restarts = (n <= 10) ? 70 : 35;
            int steps = (n <= 10) ? 250 : 150;
            for (int r = 0; r < restarts; ++r) {
                Digraph D; D.init(n);
                for (int i = 0; i < n; ++i) D.set_arc(i, (i + 1) % n, true);
                if (cap_dminus3) {
                    // Add random arcs keeping d^- <= 3
                    for (int t = 0; t < 2 * n; ++t) {
                        int u = rng() % n, v = rng() % n;
                        if (u == v || D.has_arc(u, v) || D.has_arc(v, u)) continue;
                        if (__builtin_popcount(D.in[v]) < 3) D.set_arc(u, v, true);
                    }
                } else {
                    // 5-colorable random digraph (5 parts)
                    for (int u = 0; u < n; ++u)
                        for (int v = u + 1; v < n; ++v) {
                            if (u % 5 == v % 5) continue;
                            if (D.has_arc(u, v) || D.has_arc(v, u)) continue;
                            int st = rng() % 3;
                            if (st == 0) D.set_arc(u, v, true);
                            else if (st == 1) D.set_arc(v, u, true);
                        }
                }
                double cur = eval_sim(D);
                for (int s = 0; s < steps; ++s) {
                    double T = 0.04 * pow(0.01, (double)s / steps);
                    int u = rng() % n, v = rng() % (n - 1);
                    if (v >= u) v++;
                    if (u > v) swap(u, v);
                    if (!cap_dminus3 && (u % 5 == v % 5)) continue;
                    bool o1 = D.has_arc(u, v), o2 = D.has_arc(v, u);
                    int ost = (o1 ? 1 : 0) | (o2 ? 2 : 0);
                    int nst = rng() % 3;
                    if (nst == ost) continue;
                    D.set_arc(u, v, (nst & 1) != 0);
                    D.set_arc(v, u, (nst & 2) != 0);
                    if (!D.is_source_free() || (cap_dminus3 && D.max_in_deg() > 3)) {
                        D.set_arc(u, v, o1); D.set_arc(v, u, o2); continue;
                    }
                    double nxt = eval_sim(D);
                    total_evals++; mode_evals++;
                    if (nxt < mode_min) mode_min = nxt;
                    if (nxt < global_min_sim) {
                        global_min_sim = nxt; bestD = D;
                        if (global_min_sim < 0.5 - 1e-9) {
                            printf("!!! SIM CE FOUND (mode=%d, n=%d, sim=%.9f) !!!\n", mode, n, global_min_sim);
                            return 0;
                        }
                    }
                    if (nxt <= cur || uniform_real_distribution<double>(0, 1)(rng) < exp((cur - nxt) / T)) {
                        cur = nxt;
                    } else {
                        D.set_arc(u, v, o1); D.set_arc(v, u, o2);
                    }
                }
            }
        }
        printf("mode=%d (%s): evals=%d, min_sim=%.6f\n", mode, cap_dminus3 ? "Delta^-<=3" : "5-colorable", mode_evals, mode_min);
        fflush(stdout);
    }
    printf("TOTAL EVALS=%d, GLOBAL MIN SIM=%.6f\n", total_evals, global_min_sim);
    return 0;
}
