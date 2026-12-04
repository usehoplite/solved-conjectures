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
    uint32_t out[20];
    uint32_t in[20];

    Digraph(int n_ = 0) : n(n_) {
        for (int i = 0; i < 20; ++i) out[i] = in[i] = 0;
    }
    inline void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    inline void del_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    inline bool has_arc(int u, int v) const {
        return (out[u] >> v) & 1u;
    }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    int alpha() const {
        uint32_t adj[20];
        for (int i = 0; i < n; ++i) adj[i] = out[i] | in[i] | (1u << i);
        int best = 0;
        uint32_t all = (1u << n) - 1u;
        auto dfs = [&](auto&& self, uint32_t avail, int sz) -> void {
            if (sz > best) best = sz;
            if (sz + __builtin_popcount(avail) <= best) return;
            while (avail) {
                int v = __builtin_ctz(avail);
                avail &= avail - 1;
                self(self, avail & ~adj[v], sz + 1);
            }
        };
        dfs(dfs, all, 0);
        return best;
    }
    bool alpha_le(int k) const {
        uint32_t adj[20];
        for (int i = 0; i < n; ++i) adj[i] = out[i] | in[i] | (1u << i);
        uint32_t all = (1u << n) - 1u;
        auto dfs = [&](auto&& self, uint32_t avail, int sz) -> bool {
            if (sz > k) return false;
            if (sz + __builtin_popcount(avail) <= k) return true;
            while (avail) {
                int v = __builtin_ctz(avail);
                avail &= avail - 1;
                if (!self(self, avail & ~adj[v], sz + 1)) return false;
            }
            return true;
        };
        return dfs(dfs, all, 0);
    }
};

struct QKInfo {
    vector<uint32_t> qks;
    int disj_pairs = 0;
    double gamma_est = 0.0;
};

QKInfo analyze_qks(const Digraph& D, bool compute_gamma = false) {
    QKInfo info;
    int n = D.n;
    uint32_t all = (1u << n) - 1u;
    uint32_t reach2[20], adj[20];
    for (int i = 0; i < n; ++i) {
        adj[i] = D.out[i] | D.in[i] | (1u << i);
        uint32_t r = (1u << i) | D.out[i];
        uint32_t m = D.out[i];
        while (m) {
            int x = __builtin_ctz(m);
            m &= m - 1;
            r |= D.out[x];
        }
        reach2[i] = r;
    }

    auto dfs = [&](auto&& self, uint32_t avail, uint32_t cur, uint32_t cov) -> void {
        if (cov == all) {
            info.qks.push_back(cur);
            if (info.qks.size() > 4000) return;
        }
        while (avail) {
            int v = __builtin_ctz(avail);
            avail &= avail - 1;
            self(self, avail & ~adj[v], cur | (1u << v), cov | reach2[v]);
            if (info.qks.size() > 4000) return;
        }
    };
    dfs(dfs, all, 0, 0);

    int m = info.qks.size();
    for (int i = 0; i < m; ++i) {
        for (int j = i + 1; j < m; ++j) {
            if ((info.qks[i] & info.qks[j]) == 0) info.disj_pairs++;
        }
    }

    if (compute_gamma && m > 0) {
        vector<double> w(n, 1.0 / n);
        double best_lb = 0.0;
        for (int it = 0; it < 80; ++it) {
            int best_q = 0;
            double min_val = 1e9;
            for (int q = 0; q < m; ++q) {
                double s = 0.0;
                uint32_t mask = info.qks[q];
                while (mask) { int v = __builtin_ctz(mask); mask &= mask - 1; s += w[v]; }
                if (s < min_val) { min_val = s; best_q = q; }
            }
            if (min_val > best_lb) best_lb = min_val;
            double step = 0.35 / sqrt(1.0 + 0.1 * it);
            uint32_t mask = info.qks[best_q];
            double mx = -1e18;
            for (int v = 0; v < n; ++v) {
                double z = log(max(w[v], 1e-12)) + (((mask >> v) & 1u) ? step : 0.0);
                if (z > mx) mx = z;
                w[v] = z;
            }
            double sum = 0.0;
            for (int v = 0; v < n; ++v) { w[v] = exp(w[v] - mx); sum += w[v]; }
            for (int v = 0; v < n; ++v) w[v] /= sum;
        }
        info.gamma_est = best_lb;
    }
    return info;
}

Digraph random_sf_bounded_alpha(int n, int max_a, bool oriented, bool allow_sinks, mt19937& rng) {
    Digraph D(n);
    for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
    int guard = 0;
    while (!D.alpha_le(max_a) && guard < 2000) {
        guard++;
        int u = rng() % n, v = rng() % (n - 1);
        if (v >= u) v++;
        if (oriented && D.has_arc(v, u)) continue;
        D.add_arc(u, v);
    }
    if (allow_sinks) {
        int nsinks = 1 + (rng() % max(1, min(3, n / 3)));
        for (int s = 0; s < nsinks; ++s) {
            int z = n - 1 - s;
            Digraph tmp = D;
            for (int v = 0; v < n; ++v) tmp.del_arc(z, v);
            if (tmp.is_source_free() && tmp.alpha_le(max_a)) D = tmp;
        }
    }
    return D;
}

int main() {
    auto t0 = chrono::steady_clock::now();
    mt19937 rng(202612041);

    cout << "=== Part A: Searching for 2-OKP-free (0 disjoint QK pairs) with alpha(D) <= 3..5 ===\n";
    struct Cfg { int n; int max_a; bool oriented; bool sinks; string name; };
    vector<Cfg> cfgs = {
        {6, 3, true,  false, "a3_ori_n6"},
        {7, 3, true,  false, "a3_ori_n7"},
        {8, 3, true,  false, "a3_ori_n8"},
        {9, 3, true,  false, "a3_ori_n9"},
        {10, 3, true, false, "a3_ori_n10"},
        {11, 3, true, false, "a3_ori_n11"},
        {12, 3, true, false, "a3_ori_n12"},
        {8, 3, true,  true,  "a3_ori_sinks_n8"},
        {10, 3, true, true,  "a3_ori_sinks_n10"},
        {12, 3, true, true,  "a3_ori_sinks_n12"},
        {10, 3, false, true, "a3_dig_sinks_n10"},
        {12, 4, true, true,  "a4_ori_sinks_n12"},
        {13, 4, true, true,  "a4_ori_sinks_n13"},
        {14, 5, true, true,  "a5_ori_sinks_n14"},
    };

    for (auto& c : cfgs) {
        int best_disj = 1e9;
        int best_qks = 0;
        double max_gamma = 0.0;
        Digraph best_D(c.n);
        int zero_hits = 0;

        int restarts = (c.n <= 10) ? 18 : 10;
        int steps = (c.n <= 10) ? 280 : 160;

        for (int r = 0; r < restarts; ++r) {
            Digraph D = random_sf_bounded_alpha(c.n, c.max_a, c.oriented, c.sinks, rng);
            if (!D.is_source_free() || !D.alpha_le(c.max_a)) continue;
            QKInfo cur = analyze_qks(D, false);
            double cur_sc = cur.disj_pairs + 0.02 * cur.qks.size();

            for (int st = 0; st < steps; ++st) {
                Digraph cand = D;
                int u = rng() % c.n, v = rng() % (c.n - 1);
                if (v >= u) v++;
                int op = rng() % 3;
                if (op == 0) {
                    if (cand.has_arc(u, v)) cand.del_arc(u, v);
                    else {
                        if (c.oriented && cand.has_arc(v, u)) cand.del_arc(v, u);
                        cand.add_arc(u, v);
                    }
                } else if (op == 1) {
                    if (cand.has_arc(u, v) && !cand.has_arc(v, u)) {
                        cand.del_arc(u, v); cand.add_arc(v, u);
                    } else if (cand.has_arc(v, u) && !cand.has_arc(u, v)) {
                        cand.del_arc(v, u); cand.add_arc(u, v);
                    } else {
                        cand.del_arc(u, v); cand.del_arc(v, u);
                    }
                } else {
                    if (c.sinks) {
                        for (int x = 0; x < c.n; ++x) cand.del_arc(u, x);
                    } else {
                        cand.add_arc(u, v);
                    }
                }
                if (!cand.is_source_free() || !cand.alpha_le(c.max_a)) continue;
                QKInfo qi = analyze_qks(cand, false);
                if (qi.disj_pairs == 0) {
                    zero_hits++;
                    QKInfo full = analyze_qks(cand, true);
                    if (full.gamma_est > max_gamma) max_gamma = full.gamma_est;
                }
                if (qi.disj_pairs < best_disj || (qi.disj_pairs == best_disj && (int)qi.qks.size() < best_qks)) {
                    best_disj = qi.disj_pairs;
                    best_qks = qi.qks.size();
                    best_D = cand;
                }
                double cand_sc = qi.disj_pairs + 0.02 * qi.qks.size();
                double temp = 1.5 * (1.0 - (double)st / steps) + 0.05;
                if (cand_sc < cur_sc || exp((cur_sc - cand_sc) / temp) > (double)(rng() % 10000) / 10000.0) {
                    D = cand;
                    cur = qi;
                    cur_sc = cand_sc;
                }
            }
        }
        if (best_disj == 0) {
            QKInfo full = analyze_qks(best_D, true);
            max_gamma = max(max_gamma, full.gamma_est);
        }
        cout << setw(18) << left << c.name << right
             << " | min_disj=" << setw(3) << best_disj
             << " | qks=" << setw(3) << best_qks
             << " | zero_hits=" << setw(4) << zero_hits
             << " | alpha=" << best_D.alpha()
             << " | max_gamma_0disj=" << fixed << setprecision(5) << max_gamma << "\n";
        if (best_disj == 0 && c.max_a <= 5) {
            cout << "  FOUND 0-DISJ WITNESS (" << c.name << ") n=" << best_D.n << " alpha=" << best_D.alpha() << " ARCS:";
            for (int u = 0; u < best_D.n; ++u)
                for (int v = 0; v < best_D.n; ++v)
                    if (best_D.has_arc(u, v)) cout << " (" << u << "," << v << ")";
            cout << "\n";
        }
    }

    auto t1 = chrono::steady_clock::now();
    cout << "Elapsed: " << fixed << setprecision(2) << chrono::duration<double>(t1 - t0).count() << "s\n";
    return 0;
}
