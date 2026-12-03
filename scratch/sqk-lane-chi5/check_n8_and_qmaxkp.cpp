#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <limits>
#include <numeric>
#include <random>
#include <vector>

using namespace std;

struct Digraph {
    int n = 0;
    vector<uint32_t> out, in;
    vector<int> color;
    Digraph() = default;
    Digraph(int n_) : n(n_), out(n_, 0), in(n_, 0), color(n_, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1U << v); in[v] |= (1U << u); } }
    void del_arc(int u, int v) { out[u] &= ~(1U << v); in[v] &= ~(1U << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1U; }
    uint32_t out_set(uint32_t S) const {
        uint32_t r = 0, t = S;
        while (t) { int u = __builtin_ctz(t); t &= t - 1; r |= out[u]; }
        return r;
    }
    uint32_t closed_out(uint32_t S) const { return S | out_set(S); }
};

bool has_1kernel_rec(const Digraph& D, uint32_t W, uint32_t can_pick) {
    while (W) {
        bool changed = false;
        uint32_t t = W;
        while (t) {
            int u = __builtin_ctz(t); t &= t - 1;
            uint32_t doms = (D.in[u] | (1U << u)) & can_pick;
            if (doms == 0) return false;
            if ((doms & (doms - 1)) == 0) {
                int v = __builtin_ctz(doms);
                W &= ~D.closed_out(1U << v);
                can_pick &= ~(D.closed_out(1U << v) | D.in[v]);
                changed = true; break;
            }
        }
        if (!changed) break;
    }
    if (W == 0) return true;
    int best_v = -1, best_deg = -1;
    uint32_t t = can_pick;
    while (t) {
        int v = __builtin_ctz(t); t &= t - 1;
        int d = __builtin_popcount(D.closed_out(1U << v) & W);
        if (d > best_deg) { best_deg = d; best_v = v; }
    }
    if (best_v == -1) return false;
    if (has_1kernel_rec(D, W & ~D.closed_out(1U << best_v),
                        can_pick & ~(D.closed_out(1U << best_v) | D.in[best_v])))
        return true;
    return has_1kernel_rec(D, W, can_pick & ~(1U << best_v));
}

void enum_1kernels_rec(const Digraph& D, uint32_t W, uint32_t can_pick, uint32_t K,
                       vector<uint32_t>& out_k, int cap) {
    if ((int)out_k.size() >= cap) return;
    while (W) {
        bool changed = false;
        uint32_t t = W;
        while (t) {
            int u = __builtin_ctz(t); t &= t - 1;
            uint32_t doms = (D.in[u] | (1U << u)) & can_pick;
            if (doms == 0) return;
            if ((doms & (doms - 1)) == 0) {
                int v = __builtin_ctz(doms);
                K |= (1U << v);
                W &= ~D.closed_out(1U << v);
                can_pick &= ~(D.closed_out(1U << v) | D.in[v]);
                changed = true; break;
            }
        }
        if (!changed) break;
    }
    if (W == 0) { out_k.push_back(K); return; }
    int best_v = -1, best_deg = -1;
    uint32_t t = can_pick;
    while (t) {
        int v = __builtin_ctz(t); t &= t - 1;
        int d = __builtin_popcount(D.closed_out(1U << v) & W);
        if (d > best_deg) { best_deg = d; best_v = v; }
    }
    if (best_v == -1) return;
    enum_1kernels_rec(D, W & ~D.closed_out(1U << best_v),
                      can_pick & ~(D.closed_out(1U << best_v) | D.in[best_v]),
                      K | (1U << best_v), out_k, cap);
    enum_1kernels_rec(D, W, can_pick & ~(1U << best_v), K, out_k, cap);
}

vector<uint32_t> get_maximal_kp_sets(const Digraph& D) {
    int N = 1 << D.n;
    vector<uint8_t> is_kp(N, 0);
    is_kp[0] = 1;
    for (int mask = 1; mask < N; ++mask) {
        bool sub_ok = true;
        int t = mask;
        while (t) {
            int bit = t & -t; t ^= bit;
            if (!is_kp[mask ^ bit]) { sub_ok = false; break; }
        }
        if (!sub_ok) continue;
        if (__builtin_popcount(mask) <= 2 || has_1kernel_rec(D, (uint32_t)mask, (uint32_t)mask))
            is_kp[mask] = 1;
    }
    vector<uint32_t> max_kp;
    for (int mask = 1; mask < N; ++mask) {
        if (!is_kp[mask]) continue;
        bool is_max = true;
        int comp = (N - 1) ^ mask;
        while (comp) {
            int bit = comp & -comp; comp ^= bit;
            if (is_kp[mask | bit]) { is_max = false; break; }
        }
        if (is_max) max_kp.push_back((uint32_t)mask);
    }
    return max_kp;
}

double solve_minimax(const vector<uint32_t>& rows_in, int n) {
    if (rows_in.empty()) return 0.0;
    vector<uint32_t> rows = rows_in;
    sort(rows.begin(), rows.end());
    rows.erase(unique(rows.begin(), rows.end()), rows.end());
    vector<uint32_t> filt;
    for (size_t i = 0; i < rows.size(); ++i) {
        bool dom = false;
        for (size_t j = 0; j < rows.size(); ++j)
            if (i != j && (rows[i] & rows[j]) == rows[i]) { dom = true; break; }
        if (!dom) filt.push_back(rows[i]);
    }
    rows.swap(filt);
    uint32_t uni = 0;
    for (uint32_t r : rows) uni |= r;
    for (int j = 0; j < n; ++j) if (!((uni >> j) & 1U)) return 0.0;

    int m = (int)rows.size(), cols = n + m;
    vector<vector<double>> T(m + 1, vector<double>(cols + 1, 0.0));
    vector<int> basis(m);
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < n; ++j) if ((rows[i] >> j) & 1U) T[i][j] = 1.0;
        T[i][n + i] = 1.0; T[i][cols] = 1.0; basis[i] = n + i;
    }
    for (int j = 0; j < n; ++j) T[m][j] = -1.0;
    const double EPS = 1e-11;
    int stall = 0; double last_obj = 0.0;
    for (int iter = 0; iter < 30000; ++iter) {
        int enter = -1;
        if (stall > 50) {
            for (int j = 0; j < cols; ++j) if (T[m][j] < -EPS) { enter = j; break; }
        } else {
            double best = -EPS;
            for (int j = 0; j < cols; ++j) if (T[m][j] < best) { best = T[m][j]; enter = j; }
        }
        if (enter == -1) break;
        int leave = -1; double min_r = numeric_limits<double>::infinity();
        for (int i = 0; i < m; ++i) {
            if (T[i][enter] > EPS) {
                double r = T[i][cols] / T[i][enter];
                if (r < min_r - 1e-13 || (fabs(r - min_r) <= 1e-13 && leave != -1 && basis[i] < basis[leave])) {
                    min_r = r; leave = i;
                }
            }
        }
        if (leave == -1) return 0.0;
        double piv = T[leave][enter];
        for (int j = 0; j <= cols; ++j) T[leave][j] /= piv;
        for (int i = 0; i <= m; ++i) {
            if (i == leave) continue;
            double f = T[i][enter];
            if (fabs(f) > 1e-15)
                for (int j = 0; j <= cols; ++j) T[i][j] -= f * T[leave][j];
        }
        basis[leave] = enter;
        if (fabs(T[m][cols] - last_obj) < 1e-12) stall++;
        else { stall = 0; last_obj = T[m][cols]; }
    }
    return 1.0 / T[m][cols];
}

int main() {
    mt19937_64 rng(12345);
    cout << fixed << setprecision(6);

    // 1. Check n=8 complete 5-partite (parts 2,2,2,1,1 and 3,2,1,1,1 and 4,1,1,1,1) for KP-Exp_0
    //    Note: for (3,2,1,1,1) and (4,1,1,1,1), a single pair has size >= 5, wait: with non-uniform f,
    //    putting 0 weight on extra vertices in part 0 reduces to n=7, which has NO 5-colorable KP-Exp_0!
    //    So the ONLY possible n=8 5-colorable KP-Exp_0 must be K_{2,2,2,1,1} (or a subdigraph, which only has MORE KP sets!).
    {
        double best = 1.0;
        for (int r = 0; r < 20; ++r) {
            Digraph D(8);
            int cols8[8] = {0,0,1,1,2,2,3,4};
            for (int i = 0; i < 8; ++i) D.color[i] = cols8[i];
            for (int u = 0; u < 8; ++u)
                for (int v = u + 1; v < 8; ++v)
                    if (D.color[u] != D.color[v]) {
                        if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                    }
            double cur = solve_minimax(get_maximal_kp_sets(D), 8);
            best = min(best, cur);
            for (int step = 0; step < 500; ++step) {
                int u = rng() % 8, v = rng() % 8;
                if (u == v || D.color[u] == D.color[v]) continue;
                bool uv = D.has_arc(u, v);
                if (uv) { D.del_arc(u, v); D.add_arc(v, u); }
                else { D.del_arc(v, u); D.add_arc(u, v); }
                double nxt = solve_minimax(get_maximal_kp_sets(D), 8);
                if (nxt <= cur || (double)(rng() % 10000) / 10000.0 < exp((cur - nxt) / 0.01)) {
                    cur = nxt; best = min(best, cur);
                } else {
                    if (uv) { D.del_arc(v, u); D.add_arc(u, v); }
                    else { D.del_arc(u, v); D.add_arc(v, u); }
                }
            }
        }
        cout << "[SA n=8 K_{2,2,2,1,1} KP-Exp_0] best val(maxKP-subset) = " << best << "\n";
    }

    // 2. SA minimizing val(Q_maxKP) on oriented 5-colorable digraphs (n = 8, 9, 10)
    for (int n : {8, 9, 10}) {
        double best = 1.0;
        for (int r = 0; r < 8; ++r) {
            Digraph D(n);
            for (int i = 0; i < n; ++i) D.color[i] = i % 5;
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v)
                    if (D.color[u] != D.color[v] && (rng() % 100) < 60) {
                        if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                    }
            auto eval = [&](const Digraph& G) {
                auto mkp = get_maximal_kp_sets(G);
                vector<uint32_t> covs;
                for (uint32_t M : mkp) {
                    vector<uint32_t> ks;
                    enum_1kernels_rec(G, M, M, 0, ks, 16);
                    for (uint32_t K : ks) covs.push_back(G.closed_out(K));
                }
                return solve_minimax(covs, G.n);
            };
            double cur = eval(D);
            best = min(best, cur);
            for (int step = 0; step < 300; ++step) {
                int u = rng() % n, v = rng() % n;
                if (u == v || D.color[u] == D.color[v]) continue;
                bool uv = D.has_arc(u, v), vu = D.has_arc(v, u);
                int old_s = uv ? 1 : (vu ? 2 : 0);
                int new_s = (old_s + 1 + (rng() % 2)) % 3;
                D.del_arc(u, v); D.del_arc(v, u);
                if (new_s == 1) D.add_arc(u, v); else if (new_s == 2) D.add_arc(v, u);
                double nxt = eval(D);
                if (nxt <= cur || (double)(rng() % 10000) / 10000.0 < exp((cur - nxt) / 0.02)) {
                    cur = nxt; best = min(best, cur);
                } else {
                    D.del_arc(u, v); D.del_arc(v, u);
                    if (old_s == 1) D.add_arc(u, v); else if (old_s == 2) D.add_arc(v, u);
                }
            }
        }
        cout << "[SA n=" << n << " oriented chi<=5 Q_maxKP] best val = " << best << "\n";
    }

    return 0;
}
