#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    uint32_t out[24];
    uint32_t in[24];

    Digraph(int n_ = 0) : n(n_) {
        for (int i = 0; i < 24; ++i) out[i] = in[i] = 0;
    }
    inline void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    inline void rem_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    inline bool has_arc(int u, int v) const {
        return (out[u] >> v) & 1u;
    }
    inline bool is_source_free() const {
        for (int v = 0; v < n; ++v)
            if (in[v] == 0) return false;
        return true;
    }
};

struct QKFinder {
    int n;
    uint32_t all_mask;
    uint32_t reach2[24];
    uint32_t adj[24];
    uint32_t rev_reach2[24];
    vector<uint32_t> qks;

    void init(const Digraph& D) {
        n = D.n;
        all_mask = (1u << n) - 1u;
        for (int u = 0; u < n; ++u) {
            uint32_t r1 = D.out[u];
            uint32_t r2 = r1 | (1u << u);
            uint32_t tmp = r1;
            while (tmp) {
                int w = __builtin_ctz(tmp);
                r2 |= D.out[w];
                tmp &= tmp - 1;
            }
            reach2[u] = r2;
            adj[u] = (1u << u) | D.out[u] | D.in[u];
        }
        for (int v = 0; v < n; ++v) rev_reach2[v] = 0;
        for (int u = 0; u < n; ++u) {
            uint32_t r = reach2[u];
            while (r) {
                int v = __builtin_ctz(r);
                rev_reach2[v] |= (1u << u);
                r &= r - 1;
            }
        }
        qks.clear();
    }

    void dfs(uint32_t cur_q, uint32_t covered, uint32_t avail, int cap) {
        if ((int)qks.size() >= cap) return;
        if (covered == all_mask) {
            qks.push_back(cur_q);
            return;
        }
        uint32_t uncov = all_mask ^ covered;
        int best_cnt = 100;
        uint32_t best_cands = 0;
        uint32_t tmp = uncov;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            uint32_t cands = avail & rev_reach2[v];
            int cnt = __builtin_popcount(cands);
            if (cnt == 0) return;
            if (cnt < best_cnt) {
                best_cnt = cnt;
                best_cands = cands;
                if (cnt == 1) break;
            }
        }
        uint32_t cur_avail = avail;
        uint32_t c = best_cands;
        while (c) {
            int u = __builtin_ctz(c);
            c &= c - 1;
            cur_avail &= ~(1u << u);
            dfs(cur_q | (1u << u), covered | reach2[u], cur_avail & ~adj[u], cap);
            if ((int)qks.size() >= cap) return;
        }
    }

    vector<uint32_t> get_minimal_qks(const Digraph& D, int cap = 50000) {
        init(D);
        dfs(0, 0, all_mask, cap);
        if ((int)qks.size() >= cap) return {};
        sort(qks.begin(), qks.end(), [](uint32_t a, uint32_t b) {
            int pa = __builtin_popcount(a), pb = __builtin_popcount(b);
            return pa != pb ? pa < pb : a < b;
        });
        vector<uint32_t> minimal;
        for (uint32_t q : qks) {
            bool sup = false;
            for (uint32_t m : minimal) {
                if ((m & q) == m) {
                    sup = true;
                    break;
                }
            }
            if (!sup) minimal.push_back(q);
        }
        return minimal;
    }
};

struct LPResult {
    double val_fsqk;
    double nu_star;
    vector<double> f;
    vector<pair<uint32_t, double>> mu;
};

LPResult solve_fsqk_lp(int n, const vector<uint32_t>& qks) {
    int m = (int)qks.size();
    int cols = m + n + 1;
    vector<double> T((n + 1) * cols, 0.0);
    auto at = [&](int r, int c) -> double& { return T[r * cols + c]; };

    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < m; ++j)
            if ((qks[j] >> i) & 1u) at(i, j) = 1.0;
        at(i, m + i) = 1.0;
        at(i, cols - 1) = 1.0;
    }
    for (int j = 0; j < m; ++j) at(n, j) = -1.0;

    vector<int> basis(n);
    for (int i = 0; i < n; ++i) basis[i] = m + i;

    const double EPS = 1e-11;
    for (int iter = 0; iter < 50000; ++iter) {
        int enter = -1;
        if (iter < 1000) {
            double best = -EPS;
            for (int c = 0; c < m + n; ++c) {
                if (at(n, c) < best) {
                    best = at(n, c);
                    enter = c;
                }
            }
        } else {
            for (int c = 0; c < m + n; ++c) {
                if (at(n, c) < -EPS) {
                    enter = c;
                    break;
                }
            }
        }
        if (enter == -1) break;

        int leave = -1;
        double min_ratio = 1e100;
        for (int r = 0; r < n; ++r) {
            double a = at(r, enter);
            if (a > EPS) {
                double ratio = at(r, cols - 1) / a;
                if (ratio < min_ratio - 1e-12 ||
                    (fabs(ratio - min_ratio) <= 1e-12 && (leave == -1 || basis[r] < basis[leave]))) {
                    min_ratio = ratio;
                    leave = r;
                }
            }
        }
        if (leave == -1) break;

        double inv_piv = 1.0 / at(leave, enter);
        for (int c = 0; c < cols; ++c) at(leave, c) *= inv_piv;
        for (int r = 0; r <= n; ++r) {
            if (r == leave) continue;
            double factor = at(r, enter);
            if (fabs(factor) > 1e-15) {
                for (int c = 0; c < cols; ++c)
                    at(r, c) -= factor * at(leave, c);
            }
        }
        basis[leave] = enter;
    }

    LPResult res;
    res.nu_star = at(n, cols - 1);
    res.val_fsqk = (res.nu_star > 1e-12) ? (1.0 / res.nu_star) : 1.0;
    res.f.assign(n, 0.0);
    double sum_x = 0.0;
    for (int i = 0; i < n; ++i) {
        res.f[i] = max(0.0, at(n, m + i));
        sum_x += res.f[i];
    }
    if (sum_x > 1e-12)
        for (int i = 0; i < n; ++i) res.f[i] /= sum_x;
    for (int r = 0; r < n; ++r) {
        if (basis[r] < m) {
            double yv = at(r, cols - 1);
            if (yv > 1e-12) res.mu.push_back({qks[basis[r]], yv / res.nu_star});
        }
    }
    return res;
}

int count_disjoint_pairs(const vector<uint32_t>& qks) {
    int cnt = 0;
    int m = (int)qks.size();
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j)
            if ((qks[i] & qks[j]) == 0) cnt++;
    return cnt;
}

void eval_named(const string& name, const Digraph& D) {
    if (!D.is_source_free()) {
        cout << "[SKIP not source-free] " << name << "\n";
        return;
    }
    QKFinder finder;
    auto qks = finder.get_minimal_qks(D);
    auto res = solve_fsqk_lp(D.n, qks);
    int dp = count_disjoint_pairs(qks);
    cout << left << setw(34) << name
         << " n=" << setw(2) << D.n
         << " |minQ|=" << setw(4) << qks.size()
         << " disjPairs=" << setw(5) << dp
         << " val_FSQK=" << fixed << setprecision(8) << res.val_fsqk
         << (res.val_fsqk > 0.5 + 1e-7 ? "  *** VIOLATION ***" : "") << "\n";
}

Digraph make_circulant(int n, const vector<int>& jumps) {
    Digraph D(n);
    for (int i = 0; i < n; ++i)
        for (int j : jumps) D.add_arc(i, (i + j) % n);
    return D;
}

Digraph make_paley(int p) {
    Digraph D(p);
    vector<bool> qr(p, false);
    for (int x = 1; x < p; ++x) qr[(x * x) % p] = true;
    for (int u = 0; u < p; ++u)
        for (int v = 0; v < p; ++v)
            if (u != v && qr[(v - u + p) % p]) D.add_arc(u, v);
    return D;
}

Digraph attach_leaves(const Digraph& H) {
    Digraph D(2 * H.n);
    for (int u = 0; u < H.n; ++u) {
        for (int v = 0; v < H.n; ++v)
            if (H.has_arc(u, v)) D.add_arc(u, v);
        D.add_arc(u, H.n + u);
    }
    return D;
}

void test_named_gadgets() {
    cout << "=== Named Gadgets & Extremal Digraphs ===\n";
    eval_named("K2 (digon)", make_circulant(2, {1}));
    eval_named("C3", make_circulant(3, {1}));
    eval_named("C4", make_circulant(4, {1}));
    eval_named("C5", make_circulant(5, {1}));
    eval_named("C7(1,2)", make_circulant(7, {1, 2}));
    eval_named("C7(1,2)+leaves", attach_leaves(make_circulant(7, {1, 2})));
    eval_named("C9(1,4)", make_circulant(9, {1, 4}));
    eval_named("C9(1,2)", make_circulant(9, {1, 2}));
    eval_named("C9(1,4)+leaves", attach_leaves(make_circulant(9, {1, 4})));
    eval_named("Paley_7", make_paley(7));
    eval_named("Paley_7+leaves", attach_leaves(make_paley(7)));
    eval_named("Paley_11", make_paley(11));
    eval_named("C3+leaves", attach_leaves(make_circulant(3, {1})));
    eval_named("C4+leaves", attach_leaves(make_circulant(4, {1})));
    eval_named("C5+leaves", attach_leaves(make_circulant(5, {1})));
    eval_named("C5(1,2)+leaves", attach_leaves(make_circulant(5, {1, 2})));

    // Digon + paths / trees / cycles
    {
        Digraph D(6);
        D.add_arc(0, 1); D.add_arc(1, 0);
        D.add_arc(1, 2); D.add_arc(2, 3);
        D.add_arc(0, 4); D.add_arc(4, 5);
        eval_named("Digon + two P2s", D);
    }
    {
        Digraph D(7);
        D.add_arc(0, 1); D.add_arc(1, 0);
        D.add_arc(1, 2); D.add_arc(2, 3); D.add_arc(3, 4);
        D.add_arc(1, 5); D.add_arc(5, 6);
        eval_named("Digon + P3 + P2", D);
    }
    {
        // Blow-up of C3 (blocks of size 2) + sinks attached to each block
        Digraph D(12);
        for (int b = 0; b < 3; ++b) {
            int nb = (b + 1) % 3;
            for (int i = 0; i < 2; ++i)
                for (int j = 0; j < 2; ++j)
                    D.add_arc(2 * b + i, 2 * nb + j);
            for (int i = 0; i < 2; ++i)
                D.add_arc(2 * b + i, 6 + 2 * b + i);
        }
        eval_named("C3[I2] + leaves", D);
    }
    {
        // Blow-up of C4 (blocks of size 2) + sinks
        Digraph D(16);
        for (int b = 0; b < 4; ++b) {
            int nb = (b + 1) % 4;
            for (int i = 0; i < 2; ++i)
                for (int j = 0; j < 2; ++j)
                    D.add_arc(2 * b + i, 2 * nb + j);
            for (int i = 0; i < 2; ++i)
                D.add_arc(2 * b + i, 8 + 2 * b + i);
        }
        eval_named("C4[I2] + leaves", D);
    }

    // All orientations of K_{2,2,2} (12 edges => 4096 orientations)
    {
        vector<pair<int, int>> edges;
        for (int u = 0; u < 6; ++u)
            for (int v = u + 1; v < 6; ++v)
                if (u / 2 != v / 2) edges.push_back({u, v});
        int sf = 0, no_disj = 0, viol = 0;
        double max_val = 0.0;
        QKFinder finder;
        for (int mask = 0; mask < (1 << 12); ++mask) {
            Digraph D(6);
            for (int e = 0; e < 12; ++e) {
                if ((mask >> e) & 1) D.add_arc(edges[e].first, edges[e].second);
                else D.add_arc(edges[e].second, edges[e].first);
            }
            if (!D.is_source_free()) continue;
            sf++;
            auto qks = finder.get_minimal_qks(D);
            int dp = count_disjoint_pairs(qks);
            if (dp == 0) no_disj++;
            auto res = solve_fsqk_lp(6, qks);
            if (res.val_fsqk > max_val) max_val = res.val_fsqk;
            if (res.val_fsqk > 0.5 + 1e-7) viol++;
        }
        cout << "All orientations of K_{2,2,2}: sf=" << sf << " no_disj=" << no_disj
             << " viol=" << viol << " max_val=" << fixed << setprecision(8) << max_val << "\n";
    }

    // All orientations of K_{2,2,2} + private leaves (12 vertices)
    {
        vector<pair<int, int>> edges;
        for (int u = 0; u < 6; ++u)
            for (int v = u + 1; v < 6; ++v)
                if (u / 2 != v / 2) edges.push_back({u, v});
        int sf = 0, no_disj = 0, viol = 0;
        double max_val = 0.0;
        QKFinder finder;
        for (int mask = 0; mask < (1 << 12); ++mask) {
            Digraph H(6);
            for (int e = 0; e < 12; ++e) {
                if ((mask >> e) & 1) H.add_arc(edges[e].first, edges[e].second);
                else H.add_arc(edges[e].second, edges[e].first);
            }
            if (!H.is_source_free()) continue;
            sf++;
            Digraph D = attach_leaves(H);
            auto qks = finder.get_minimal_qks(D);
            int dp = count_disjoint_pairs(qks);
            if (dp == 0) no_disj++;
            auto res = solve_fsqk_lp(12, qks);
            if (res.val_fsqk > max_val) max_val = res.val_fsqk;
            if (res.val_fsqk > 0.5 + 1e-7) viol++;
        }
        cout << "All orientations of K_{2,2,2}+leaves (n=12): sf=" << sf << " no_disj=" << no_disj
             << " viol=" << viol << " max_val=" << fixed << setprecision(8) << max_val << "\n";
    }
}

// Targeted SA that seeks NO-DISJOINT-QK digraphs AND maximizes val_FSQK
void run_targeted_sa(int n, bool oriented_only, int restarts, int steps, uint64_t seed) {
    mt19937_64 rng(seed);
    QKFinder finder;
    double best_val = 0.0;
    double best_nodisj_val = 0.0;
    int found_nodisj = 0;
    int viol = 0;
    Digraph best_nodisj_D(n);
    LPResult best_nodisj_res;

    auto score = [&](const Digraph& D, double& val_out, int& dp_out, LPResult& res_out) -> double {
        auto qks = finder.get_minimal_qks(D, 800);
        if (qks.empty()) {
            val_out = 0.0; dp_out = 999999;
            return -1.0;
        }
        dp_out = count_disjoint_pairs(qks);
        res_out = solve_fsqk_lp(D.n, qks);
        val_out = res_out.val_fsqk;
        if (val_out > 0.5 + 1e-7) return 10.0 + val_out;
        double nodisj_bonus = (dp_out == 0) ? 0.25 : 0.15 / (1.0 + log2(1.0 + dp_out));
        return val_out + nodisj_bonus;
    };

    for (int r = 0; r < restarts; ++r) {
        Digraph D(n);
        for (int v = 0; v < n; ++v) {
            int u = rng() % (n - 1);
            if (u >= v) u++;
            D.add_arc(u, v);
        }
        double p = 0.1 + 0.35 * (double)(r % 4) / 3.0;
        for (int u = 0; u < n; ++u)
            for (int v = 0; v < n; ++v) {
                if (u == v) continue;
                if (oriented_only && (D.has_arc(u, v) || D.has_arc(v, u))) continue;
                if (uniform_real_distribution<double>(0.0, 1.0)(rng) < p) D.add_arc(u, v);
            }

        double cur_val = 0.0; int cur_dp = 0; LPResult cur_res;
        double cur_sc = score(D, cur_val, cur_dp, cur_res);

        for (int step = 0; step < steps; ++step) {
            double T = 0.06 * pow(0.002 / 0.06, (double)step / steps);
            int u = rng() % n;
            int v = rng() % (n - 1);
            if (v >= u) v++;
            Digraph cand = D;
            if (oriented_only) {
                int state = cand.has_arc(u, v) ? 1 : (cand.has_arc(v, u) ? 2 : 0);
                int nstate = (state + 1 + (rng() % 2)) % 3;
                cand.rem_arc(u, v); cand.rem_arc(v, u);
                if (nstate == 1) cand.add_arc(u, v);
                else if (nstate == 2) cand.add_arc(v, u);
            } else {
                if (cand.has_arc(u, v)) cand.rem_arc(u, v);
                else cand.add_arc(u, v);
            }
            if (!cand.is_source_free()) continue;

            double nval = 0.0; int ndp = 0; LPResult nres;
            double nsc = score(cand, nval, ndp, nres);
            if (nsc < 0) continue;

            if (nsc > cur_sc || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((nsc - cur_sc) / T)) {
                D = cand; cur_sc = nsc; cur_val = nval; cur_dp = ndp; cur_res = nres;
                if (cur_val > best_val) best_val = cur_val;
                if (cur_val > 0.5 + 1e-7) viol++;
                if (cur_dp == 0) {
                    found_nodisj++;
                    if (cur_val > best_nodisj_val + 1e-9) {
                        best_nodisj_val = cur_val;
                        best_nodisj_D = D;
                        best_nodisj_res = cur_res;
                    }
                }
            }
        }
    }
    cout << "Targeted SA " << (oriented_only ? "oriented" : "general ") << " n=" << setw(2) << n
         << " best_val=" << fixed << setprecision(6) << best_val
         << " no_disj_hits=" << setw(5) << found_nodisj
         << " best_nodisj_val=" << setprecision(6) << best_nodisj_val
         << " viol=" << viol << "\n";
    if (best_nodisj_val > 0.45) {
        cout << "  -> best no-disjoint-QK arcs: ";
        for (int u = 0; u < n; ++u)
            for (int v = 0; v < n; ++v)
                if (best_nodisj_D.has_arc(u, v)) cout << u << "->" << v << " ";
        cout << "\n";
    }
}

int main() {
    test_named_gadgets();
    cout << "\n=== Targeted SA (seeking no-disjoint-QK & max val_FSQK) ===\n";
    for (int n = 7; n <= 14; ++n) {
        int restarts = (n <= 10) ? 40 : 25;
        int steps = (n <= 10) ? 1000 : 600;
        run_targeted_sa(n, false, restarts, steps, 5000 + n);
        run_targeted_sa(n, true, restarts, steps, 6000 + n);
    }
    return 0;
}
