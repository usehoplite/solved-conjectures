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
    Digraph(int n_ = 0) : n(n_) { for (int i = 0; i < 20; ++i) out[i] = in[i] = 0; }
    inline void add_arc(int u, int v) { if (u == v) return; out[u] |= (1u << v); in[v] |= (1u << u); }
    inline void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    inline bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    int max_out_deg() const {
        int mx = 0; for (int i = 0; i < n; ++i) mx = max(mx, __builtin_popcount(out[i])); return mx;
    }
    int max_in_deg() const {
        int mx = 0; for (int i = 0; i < n; ++i) mx = max(mx, __builtin_popcount(in[i])); return mx;
    }
    bool alpha_le(int k) const {
        uint32_t adj[20];
        for (int i = 0; i < n; ++i) adj[i] = out[i] | in[i] | (1u << i);
        uint32_t all = (1u << n) - 1u;
        auto dfs = [&](auto&& self, uint32_t avail, int sz) -> bool {
            if (sz > k) return false;
            if (sz + __builtin_popcount(avail) <= k) return true;
            while (avail) {
                int v = __builtin_ctz(avail); avail &= avail - 1;
                if (!self(self, avail & ~adj[v], sz + 1)) return false;
            }
            return true;
        };
        return dfs(dfs, all, 0);
    }
    int alpha() const {
        uint32_t adj[20];
        for (int i = 0; i < n; ++i) adj[i] = out[i] | in[i] | (1u << i);
        int best = 0; uint32_t all = (1u << n) - 1u;
        auto dfs = [&](auto&& self, uint32_t avail, int sz) -> void {
            if (sz > best) best = sz;
            if (sz + __builtin_popcount(avail) <= best) return;
            while (avail) { int v = __builtin_ctz(avail); avail &= avail - 1; self(self, avail & ~adj[v], sz + 1); }
        };
        dfs(dfs, all, 0);
        return best;
    }
};

struct QKInfo {
    vector<uint32_t> qks;
    int disj_pairs = 0;
    double gamma_lb = 0.0;
};

QKInfo analyze(const Digraph& D, bool calc_gamma) {
    QKInfo info;
    int n = D.n;
    uint32_t all = (1u << n) - 1u;
    uint32_t reach2[20], adj[20];
    for (int i = 0; i < n; ++i) {
        adj[i] = D.out[i] | D.in[i] | (1u << i);
        uint32_t r = (1u << i) | D.out[i];
        uint32_t m = D.out[i];
        while (m) { int x = __builtin_ctz(m); m &= m - 1; r |= D.out[x]; }
        reach2[i] = r;
    }
    auto dfs = [&](auto&& self, uint32_t avail, uint32_t cur, uint32_t cov) -> void {
        if (cov == all) {
            info.qks.push_back(cur);
            if (info.qks.size() > 3000) return;
        }
        while (avail) {
            int v = __builtin_ctz(avail); avail &= avail - 1;
            self(self, avail & ~adj[v], cur | (1u << v), cov | reach2[v]);
            if (info.qks.size() > 3000) return;
        }
    };
    dfs(dfs, all, 0, 0);
    int m = info.qks.size();
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j)
            if ((info.qks[i] & info.qks[j]) == 0) info.disj_pairs++;

    if (calc_gamma && m > 0) {
        vector<double> w(n, 1.0 / n);
        double best_lb = 0.0;
        for (int it = 0; it < 100; ++it) {
            int best_q = 0; double min_val = 1e9;
            for (int q = 0; q < m; ++q) {
                double s = 0.0; uint32_t mask = info.qks[q];
                while (mask) { int v = __builtin_ctz(mask); mask &= mask - 1; s += w[v]; }
                if (s < min_val) { min_val = s; best_q = q; }
            }
            if (min_val > best_lb) best_lb = min_val;
            double step = 0.35 / sqrt(1.0 + 0.08 * it);
            uint32_t mask = info.qks[best_q];
            double mx = -1e18;
            for (int v = 0; v < n; ++v) {
                double z = log(max(w[v], 1e-12)) + (((mask >> v) & 1u) ? step : 0.0);
                if (z > mx) mx = z; w[v] = z;
            }
            double sum = 0.0;
            for (int v = 0; v < n; ++v) { w[v] = exp(w[v] - mx); sum += w[v]; }
            for (int v = 0; v < n; ++v) w[v] /= sum;
        }
        info.gamma_lb = best_lb;
    }
    return info;
}

Digraph make_p7_plus() {
    Digraph D(14);
    int qr[3] = {1, 2, 4};
    for (int i = 0; i < 7; ++i) {
        for (int d : qr) D.add_arc(i, (i + d) % 7);
        D.add_arc(i, i + 7);
    }
    return D;
}

int main() {
    auto t0 = chrono::steady_clock::now();
    mt19937 rng(202612043);

    // 1. Check P7+ and test shrinking its alpha by adding arcs while staying 2-OKP-free
    Digraph P7p = make_p7_plus();
    QKInfo p7i = analyze(P7p, true);
    cout << "P7^+ baseline: n=14 alpha=" << P7p.alpha() << " qks=" << p7i.qks.size()
         << " disj=" << p7i.disj_pairs << " gamma_lb=" << fixed << setprecision(5) << p7i.gamma_lb << "\n";

    // Try greedy/SA starting from P7+ to minimize alpha while keeping disj_pairs == 0 and source-free!
    int best_min_alpha = P7p.alpha();
    Digraph best_alpha_D = P7p;
    for (int r = 0; r < 60; ++r) {
        Digraph D = P7p;
        int cur_a = D.alpha();
        for (int st = 0; st < 250; ++st) {
            Digraph cand = D;
            int u = rng() % 14, v = rng() % 13; if (v >= u) v++;
            if (cand.has_arc(u, v)) cand.del_arc(u, v);
            else cand.add_arc(u, v);
            if (!cand.is_source_free()) continue;
            QKInfo qi = analyze(cand, false);
            if (qi.disj_pairs != 0) continue;
            int ca = cand.alpha();
            if (ca <= cur_a || (rng() % 20 == 0)) {
                D = cand; cur_a = ca;
                if (ca < best_min_alpha) { best_min_alpha = ca; best_alpha_D = cand; }
            }
        }
    }
    cout << "Min alpha from P7^+ mutations (0-disj, n=14): alpha=" << best_min_alpha
         << " qks=" << analyze(best_alpha_D, false).qks.size() << "\n";

    // 2. Deep search for 0-disj on alpha<=3 (n=6..14), plus Delta^+<=3 and Delta^-<=2 WSQK & 0-disj
    struct Task { string name; int n; int max_a; int max_out; int max_in; bool ori; bool sinks; };
    vector<Task> tasks = {
        {"a3_n7_sinks",  7, 3, 20, 20, true,  true},
        {"a3_n8_sinks",  8, 3, 20, 20, true,  true},
        {"a3_n9_sinks",  9, 3, 20, 20, true,  true},
        {"a3_n10_sinks", 10, 3, 20, 20, true, true},
        {"a3_n11_sinks", 11, 3, 20, 20, true, true},
        {"a3_n12_dig",   12, 3, 20, 20, false, true},
        {"dout3_n10",    10, 20, 3, 20, true, true},
        {"dout3_n12",    12, 20, 3, 20, true, true},
        {"dout3_n14",    14, 20, 3, 20, true, true},
        {"din2_n10",     10, 20, 20, 2, true, true},
        {"din2_n12",     12, 20, 20, 2, true, true},
        {"din2_n14",     14, 20, 20, 2, true, true},
    };

    for (auto& t : tasks) {
        int best_disj = 1e9, zero_hits = 0;
        double max_gamma = 0.0;
        Digraph bD(t.n);
        int restarts = (t.n <= 10) ? 25 : 14;
        int steps = (t.n <= 10) ? 300 : 180;

        for (int r = 0; r < restarts; ++r) {
            Digraph D(t.n);
            for (int i = 0; i < t.n; ++i) D.add_arc(i, (i + 1) % t.n);
            for (int g = 0; g < 1500 && !D.alpha_le(t.max_a); ++g) {
                int u = rng() % t.n, v = rng() % (t.n - 1); if (v >= u) v++;
                if (t.ori && D.has_arc(v, u)) continue;
                if (__builtin_popcount(D.out[u]) >= t.max_out) continue;
                if (__builtin_popcount(D.in[v]) >= t.max_in) continue;
                D.add_arc(u, v);
            }
            if (!D.is_source_free() || !D.alpha_le(t.max_a)) continue;
            QKInfo cur = analyze(D, false);
            double cur_sc = cur.disj_pairs + 0.01 * cur.qks.size();

            for (int st = 0; st < steps; ++st) {
                Digraph cand = D;
                int u = rng() % t.n, v = rng() % (t.n - 1); if (v >= u) v++;
                if (cand.has_arc(u, v)) cand.del_arc(u, v);
                else {
                    if (t.ori && cand.has_arc(v, u)) cand.del_arc(v, u);
                    cand.add_arc(u, v);
                }
                if (!cand.is_source_free() || cand.max_out_deg() > t.max_out || cand.max_in_deg() > t.max_in) continue;
                if (t.max_a < t.n && !cand.alpha_le(t.max_a)) continue;

                QKInfo qi = analyze(cand, false);
                if (qi.disj_pairs == 0) {
                    zero_hits++;
                    QKInfo full = analyze(cand, true);
                    if (full.gamma_lb > max_gamma) max_gamma = full.gamma_lb;
                }
                if (qi.disj_pairs < best_disj) { best_disj = qi.disj_pairs; bD = cand; }
                double cand_sc = qi.disj_pairs + 0.01 * qi.qks.size();
                double temp = 1.2 * (1.0 - (double)st / steps) + 0.03;
                if (cand_sc < cur_sc || exp((cur_sc - cand_sc) / temp) > (double)(rng() % 10000) / 10000.0) {
                    D = cand; cur = qi; cur_sc = cand_sc;
                }
            }
        }
        // Also check max_gamma on best_D
        if (best_disj == 0) {
            QKInfo full = analyze(bD, true);
            max_gamma = max(max_gamma, full.gamma_lb);
        }
        cout << setw(14) << left << t.name << right
             << " | min_disj=" << setw(3) << best_disj
             << " | zero_hits=" << setw(4) << zero_hits
             << " | alpha=" << setw(2) << bD.alpha()
             << " | d+max=" << bD.max_out_deg()
             << " | d-max=" << bD.max_in_deg()
             << " | max_gamma_0d=" << fixed << setprecision(5) << max_gamma << "\n";
    }
    auto t1 = chrono::steady_clock::now();
    cout << "Elapsed: " << fixed << setprecision(2) << chrono::duration<double>(t1 - t0).count() << "s\n";
    return 0;
}
