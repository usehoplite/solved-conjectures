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
    vector<uint32_t> out;
    vector<uint32_t> in;
    vector<int> color;

    Digraph() = default;
    Digraph(int n_) : n(n_), out(n_, 0), in(n_, 0), color(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1U << v);
        in[v] |= (1U << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1U << v);
        in[v] &= ~(1U << u);
    }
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
            int u = __builtin_ctz(t);
            t &= t - 1;
            uint32_t doms = (D.in[u] | (1U << u)) & can_pick;
            if (doms == 0) return false;
            if ((doms & (doms - 1)) == 0) {
                int v = __builtin_ctz(doms);
                W &= ~D.closed_out(1U << v);
                can_pick &= ~(D.closed_out(1U << v) | D.in[v]);
                changed = true;
                break;
            }
        }
        if (!changed) break;
    }
    if (W == 0) return true;
    int best_v = -1, best_deg = -1;
    uint32_t t = can_pick;
    while (t) {
        int v = __builtin_ctz(t);
        t &= t - 1;
        int d = __builtin_popcount(D.closed_out(1U << v) & W);
        if (d > best_deg) { best_deg = d; best_v = v; }
    }
    if (best_v == -1) return false;
    if (has_1kernel_rec(D, W & ~D.closed_out(1U << best_v),
                        can_pick & ~(D.closed_out(1U << best_v) | D.in[best_v])))
        return true;
    return has_1kernel_rec(D, W, can_pick & ~(1U << best_v));
}

vector<uint32_t> get_maximal_kp_sets(const Digraph& D) {
    int N = 1 << D.n;
    vector<uint8_t> is_kp(N, 0);
    is_kp[0] = 1;
    for (int mask = 1; mask < N; ++mask) {
        bool sub_ok = true;
        int t = mask;
        while (t) {
            int bit = t & -t;
            t ^= bit;
            if (!is_kp[mask ^ bit]) { sub_ok = false; break; }
        }
        if (!sub_ok) continue;
        if (__builtin_popcount(mask) <= 2) {
            is_kp[mask] = 1;
            continue;
        }
        if (has_1kernel_rec(D, (uint32_t)mask, (uint32_t)mask)) {
            is_kp[mask] = 1;
        }
    }
    vector<uint32_t> max_kp;
    for (int mask = 1; mask < N; ++mask) {
        if (!is_kp[mask]) continue;
        bool is_max = true;
        int comp = (N - 1) ^ mask;
        while (comp) {
            int bit = comp & -comp;
            comp ^= bit;
            if (is_kp[mask | bit]) { is_max = false; break; }
        }
        if (is_max) max_kp.push_back((uint32_t)mask);
    }
    return max_kp;
}

double solve_minimax(const vector<uint32_t>& rows, int n) {
    if (rows.empty()) return 0.0;
    uint32_t uni = 0;
    for (uint32_t r : rows) uni |= r;
    for (int j = 0; j < n; ++j) if (!((uni >> j) & 1U)) return 0.0;

    int m = (int)rows.size();
    int cols = n + m;
    vector<vector<double>> T(m + 1, vector<double>(cols + 1, 0.0));
    vector<int> basis(m);
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < n; ++j) if ((rows[i] >> j) & 1U) T[i][j] = 1.0;
        T[i][n + i] = 1.0;
        T[i][cols] = 1.0;
        basis[i] = n + i;
    }
    for (int j = 0; j < n; ++j) T[m][j] = -1.0;

    const double EPS = 1e-11;
    int stall = 0;
    double last_obj = 0.0;
    for (int iter = 0; iter < 30000; ++iter) {
        int enter = -1;
        if (stall > 50) {
            for (int j = 0; j < cols; ++j) if (T[m][j] < -EPS) { enter = j; break; }
        } else {
            double best = -EPS;
            for (int j = 0; j < cols; ++j) if (T[m][j] < best) { best = T[m][j]; enter = j; }
        }
        if (enter == -1) break;
        int leave = -1;
        double min_r = numeric_limits<double>::infinity();
        for (int i = 0; i < m; ++i) {
            if (T[i][enter] > EPS) {
                double r = T[i][cols] / T[i][enter];
                if (r < min_r - 1e-13 ||
                    (fabs(r - min_r) <= 1e-13 && leave != -1 && basis[i] < basis[leave])) {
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
    mt19937_64 rng(42);
    cout << fixed << setprecision(6);

    for (int n : {10, 11, 12, 13, 14, 15}) {
        double best_val = 1.0;
        int best_max_sz = n;
        Digraph best_D;
        int trials = (n <= 12) ? 200 : (n <= 14 ? 40 : 15);
        for (int t = 0; t < trials; ++t) {
            Digraph D(n);
            for (int i = 0; i < n; ++i) D.color[i] = i % 5;
            for (int u = 0; u < n; ++u) {
                for (int v = u + 1; v < n; ++v) {
                    if (D.color[u] == D.color[v]) continue;
                    if (rng() & 1) D.add_arc(u, v);
                    else D.add_arc(v, u);
                }
            }
            auto mkp = get_maximal_kp_sets(D);
            int max_sz = 0;
            for (uint32_t m : mkp) max_sz = max(max_sz, __builtin_popcount(m));
            double unif_val = (double)max_sz / n;
            double val = unif_val;
            if (mkp.size() <= 300) {
                val = solve_minimax(mkp, n);
            }
            if (val < best_val) {
                best_val = val;
                best_max_sz = max_sz;
                best_D = D;
            }
        }
        cout << "K_5-partite n=" << n << " (" << trials << " trials): best val(maxKP)=" << best_val
             << " (uniform max_kp_sz=" << best_max_sz << "/" << n << " = " << (double)best_max_sz / n << ")\n";
        if (best_val < 0.5 - 1e-9) {
            cout << "  FOUND 5-colorable KP-Exp_0 digraph at n=" << n << "! val=" << best_val << "\n";
            cout << "  Arcs: ";
            for (int u = 0; u < n; ++u)
                for (int v = 0; v < n; ++v)
                    if (best_D.has_arc(u, v)) cout << "(" << u << "," << v << ") ";
            cout << "\n";
            break;
        }
    }

    for (int n : {10, 11, 12}) {
        double global_best = 1.0;
        Digraph best_D;
        for (int r = 0; r < 5; ++r) {
            Digraph D(n);
            for (int i = 0; i < n; ++i) D.color[i] = i % 5;
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v)
                    if (D.color[u] != D.color[v]) {
                        if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                    }
            auto mkp = get_maximal_kp_sets(D);
            double cur = (mkp.size() <= 400) ? solve_minimax(mkp, n) : 1.0;
            if (cur < global_best) { global_best = cur; best_D = D; }
            for (int step = 0; step < 300; ++step) {
                int u = rng() % n, v = rng() % n;
                if (u == v || D.color[u] == D.color[v]) continue;
                bool uv = D.has_arc(u, v);
                if (uv) { D.del_arc(u, v); D.add_arc(v, u); }
                else { D.del_arc(v, u); D.add_arc(u, v); }
                auto mkp2 = get_maximal_kp_sets(D);
                double nxt = (mkp2.size() <= 400) ? solve_minimax(mkp2, n) : 1.0;
                if (nxt <= cur || (double)(rng() % 10000) / 10000.0 < exp((cur - nxt) / 0.02)) {
                    cur = nxt;
                    if (cur < global_best) { global_best = cur; best_D = D; }
                } else {
                    if (uv) { D.del_arc(v, u); D.add_arc(u, v); }
                    else { D.del_arc(u, v); D.add_arc(v, u); }
                }
            }
        }
        cout << "[SA complete 5-partite n=" << n << "] best val(maxKP)=" << global_best << "\n";
        if (global_best < 0.5 - 1e-9) {
            cout << "  FOUND at n=" << n << "! Arcs: ";
            for (int u = 0; u < n; ++u)
                for (int v = 0; v < n; ++v)
                    if (best_D.has_arc(u, v)) cout << "(" << u << "," << v << ") ";
            cout << "\n";
            break;
        }
    }

    return 0;
}
