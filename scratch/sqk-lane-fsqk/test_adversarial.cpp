#include <algorithm>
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
    inline bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    inline bool is_source_free() const {
        for (int v = 0; v < n; ++v) if (in[v] == 0) return false;
        return true;
    }
};

struct QKFinder {
    int n;
    uint32_t all_mask;
    uint32_t reach2[24], adj[24], rev_reach2[24];
    vector<uint32_t> qks;

    void init(const Digraph& D) {
        n = D.n;
        all_mask = (1u << n) - 1u;
        for (int u = 0; u < n; ++u) {
            uint32_t r1 = D.out[u];
            uint32_t r2 = r1 | (1u << u);
            uint32_t tmp = r1;
            while (tmp) { int w = __builtin_ctz(tmp); r2 |= D.out[w]; tmp &= tmp - 1; }
            reach2[u] = r2;
            adj[u] = (1u << u) | D.out[u] | D.in[u];
        }
        for (int v = 0; v < n; ++v) rev_reach2[v] = 0;
        for (int u = 0; u < n; ++u) {
            uint32_t r = reach2[u];
            while (r) { int v = __builtin_ctz(r); rev_reach2[v] |= (1u << u); r &= r - 1; }
        }
        qks.clear();
    }

    void dfs(uint32_t cur_q, uint32_t covered, uint32_t avail, int cap) {
        if ((int)qks.size() >= cap) return;
        if (covered == all_mask) { qks.push_back(cur_q); return; }
        uint32_t uncov = all_mask ^ covered;
        int best_cnt = 100;
        uint32_t best_cands = 0;
        uint32_t tmp = uncov;
        while (tmp) {
            int v = __builtin_ctz(tmp); tmp &= tmp - 1;
            uint32_t cands = avail & rev_reach2[v];
            int cnt = __builtin_popcount(cands);
            if (cnt == 0) return;
            if (cnt < best_cnt) { best_cnt = cnt; best_cands = cands; if (cnt == 1) break; }
        }
        uint32_t cur_avail = avail, c = best_cands;
        while (c) {
            int u = __builtin_ctz(c); c &= c - 1;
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
            for (uint32_t m : minimal) if ((m & q) == m) { sup = true; break; }
            if (!sup) minimal.push_back(q);
        }
        return minimal;
    }
};

double solve_fsqk_val(int n, const vector<uint32_t>& qks) {
    int m = (int)qks.size();
    if (m == 0) return 1.0;
    int cols = m + n + 1;
    vector<double> T((n + 1) * cols, 0.0);
    auto at = [&](int r, int c) -> double& { return T[r * cols + c]; };
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < m; ++j) if ((qks[j] >> i) & 1u) at(i, j) = 1.0;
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
            for (int c = 0; c < m + n; ++c) if (at(n, c) < best) { best = at(n, c); enter = c; }
        } else {
            for (int c = 0; c < m + n; ++c) if (at(n, c) < -EPS) { enter = c; break; }
        }
        if (enter == -1) break;
        int leave = -1; double min_ratio = 1e100;
        for (int r = 0; r < n; ++r) {
            double a = at(r, enter);
            if (a > EPS) {
                double ratio = at(r, cols - 1) / a;
                if (ratio < min_ratio - 1e-12 ||
                    (fabs(ratio - min_ratio) <= 1e-12 && (leave == -1 || basis[r] < basis[leave]))) {
                    min_ratio = ratio; leave = r;
                }
            }
        }
        if (leave == -1) break;
        double inv_piv = 1.0 / at(leave, enter);
        for (int c = 0; c < cols; ++c) at(leave, c) *= inv_piv;
        for (int r = 0; r <= n; ++r) {
            if (r == leave) continue;
            double factor = at(r, enter);
            if (fabs(factor) > 1e-15)
                for (int c = 0; c < cols; ++c) at(r, c) -= factor * at(leave, c);
        }
        basis[leave] = enter;
    }
    double nu = at(n, cols - 1);
    return (nu > 1e-12) ? (1.0 / nu) : 1.0;
}

int count_disjoint_pairs(const vector<uint32_t>& qks) {
    int cnt = 0, m = (int)qks.size();
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j)
            if ((qks[i] & qks[j]) == 0) cnt++;
    return cnt;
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
        for (int v = 0; v < H.n; ++v) if (H.has_arc(u, v)) D.add_arc(u, v);
        D.add_arc(u, H.n + u);
    }
    return D;
}

int main() {
    QKFinder finder;
    mt19937_64 rng(424242);

    // 1. Test 2000 random source-free tournaments T on k=5..9 with attached leaves T^+
    cout << "=== Random source-free tournaments T^+ (k=5..9, n=10..18) ===\n";
    for (int k = 5; k <= 9; ++k) {
        double max_val = 0.0;
        int nodisj = 0, viol = 0, tested = 0;
        for (int t = 0; t < 500; ++t) {
            Digraph T(k);
            for (int u = 0; u < k; ++u)
                for (int v = u + 1; v < k; ++v)
                    if (rng() & 1) T.add_arc(u, v); else T.add_arc(v, u);
            if (!T.is_source_free()) continue;
            tested++;
            Digraph D = attach_leaves(T);
            auto qks = finder.get_minimal_qks(D);
            int dp = count_disjoint_pairs(qks);
            if (dp == 0) nodisj++;
            double val = solve_fsqk_val(2 * k, qks);
            if (val > max_val) max_val = val;
            if (val > 0.5 + 1e-7) viol++;
        }
        cout << "  k=" << k << " (n=" << 2*k << "): tested=" << tested
             << " no_disj=" << nodisj << " max_val=" << fixed << setprecision(8) << max_val
             << " viol=" << viol << "\n";
    }

    // 2. SA directly on H^+ (maximizing val_FSQK(H^+) over source-free H on k=5..8, n=10..16)
    cout << "\n=== SA on H^+ (k=5..8, n=10..16) ===\n";
    for (int k = 5; k <= 8; ++k) {
        double global_best = 0.0;
        int nodisj_hits = 0, viol = 0;
        double best_nodisj = 0.0;
        for (int r = 0; r < 40; ++r) {
            Digraph H(k);
            for (int v = 0; v < k; ++v) {
                int u = rng() % (k - 1); if (u >= v) u++;
                H.add_arc(u, v);
            }
            for (int u = 0; u < k; ++u)
                for (int v = 0; v < k; ++v)
                    if (u != v && (rng() % 3 == 0)) H.add_arc(u, v);
            auto qks = finder.get_minimal_qks(attach_leaves(H), 1000);
            double cur_val = qks.empty() ? 0.0 : solve_fsqk_val(2 * k, qks);
            for (int step = 0; step < 500; ++step) {
                double T = 0.05 * pow(0.002 / 0.05, (double)step / 500.0);
                int u = rng() % k, v = rng() % (k - 1); if (v >= u) v++;
                Digraph cand = H;
                if (cand.has_arc(u, v)) cand.rem_arc(u, v); else cand.add_arc(u, v);
                if (!cand.is_source_free()) continue;
                auto cqks = finder.get_minimal_qks(attach_leaves(cand), 1000);
                if (cqks.empty()) continue;
                int dp = count_disjoint_pairs(cqks);
                double nval = solve_fsqk_val(2 * k, cqks);
                double csc = cur_val;
                double nsc = nval + (dp == 0 ? 0.05 : 0.0);
                if (nsc > csc || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((nsc - csc) / T)) {
                    H = cand; cur_val = nval;
                    if (nval > global_best) global_best = nval;
                    if (nval > 0.5 + 1e-7) viol++;
                    if (dp == 0) {
                        nodisj_hits++;
                        if (nval > best_nodisj) best_nodisj = nval;
                    }
                }
            }
        }
        cout << "  H^+ k=" << k << " (n=" << 2*k << "): best_val=" << fixed << setprecision(8) << global_best
             << " no_disj_hits=" << nodisj_hits << " best_nodisj=" << best_nodisj << " viol=" << viol << "\n";
    }

    // 3. SA mutating from Paley_7 + leaves (n=14) keeping disjPairs==0 or maximizing val_FSQK
    cout << "\n=== SA mutating from Paley_7 + leaves (n=14) ===\n";
    {
        Digraph base = attach_leaves(make_paley(7));
        double best_val = 0.0, best_nodisj = 0.0;
        int nodisj_hits = 0, viol = 0;
        for (int r = 0; r < 40; ++r) {
            Digraph D = base;
            auto qks = finder.get_minimal_qks(D, 1000);
            double cur_val = solve_fsqk_val(14, qks);
            int cur_dp = count_disjoint_pairs(qks);
            for (int step = 0; step < 500; ++step) {
                double T = 0.04 * pow(0.001 / 0.04, (double)step / 500.0);
                int u = rng() % 14, v = rng() % 13; if (v >= u) v++;
                Digraph cand = D;
                if (cand.has_arc(u, v)) cand.rem_arc(u, v); else cand.add_arc(u, v);
                if (!cand.is_source_free()) continue;
                auto cqks = finder.get_minimal_qks(cand, 1000);
                if (cqks.empty()) continue;
                int ndp = count_disjoint_pairs(cqks);
                double nval = solve_fsqk_val(14, cqks);
                double csc = cur_val + (cur_dp == 0 ? 0.1 : 0.0);
                double nsc = nval + (ndp == 0 ? 0.1 : 0.0);
                if (nsc > csc || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((nsc - csc) / T)) {
                    D = cand; cur_val = nval; cur_dp = ndp;
                    if (nval > best_val) best_val = nval;
                    if (nval > 0.5 + 1e-7) viol++;
                    if (ndp == 0) {
                        nodisj_hits++;
                        if (nval > best_nodisj) best_nodisj = nval;
                    }
                }
            }
        }
        cout << "  Paley_7+leaves SA: best_val=" << fixed << setprecision(8) << best_val
             << " no_disj_hits=" << nodisj_hits << " best_nodisj=" << best_nodisj << " viol=" << viol << "\n";
    }

    return 0;
}
