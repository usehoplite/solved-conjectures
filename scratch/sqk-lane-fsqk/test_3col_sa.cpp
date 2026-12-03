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
    uint32_t out[24], in[24];
    Digraph(int n_ = 0) : n(n_) {
        for (int i = 0; i < 24; ++i) out[i] = in[i] = 0;
    }
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    void rem_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_source_free() const {
        for (int v = 0; v < n; ++v) if (in[v] == 0) return false;
        return true;
    }
};

vector<uint32_t> get_kernels(const Digraph& D, uint32_t mask, int cap = 300) {
    int n = D.n;
    vector<uint32_t> res;
    uint32_t adj[24];
    for (int u = 0; u < n; ++u) adj[u] = (1u << u) | D.out[u] | D.in[u];
    auto dfs = [&](auto&& self, uint32_t cur, uint32_t cov, uint32_t avail) -> void {
        if ((int)res.size() >= cap) return;
        if ((cov & mask) == mask) { res.push_back(cur); return; }
        uint32_t uncov = mask & ~cov;
        int v = __builtin_ctz(uncov);
        uint32_t cands = avail & ((1u << v) | D.in[v]);
        uint32_t cur_avail = avail;
        while (cands) {
            int u = __builtin_ctz(cands); cands &= cands - 1;
            cur_avail &= ~(1u << u);
            self(self, cur | (1u << u), cov | (1u << u) | D.out[u], cur_avail & ~adj[u]);
            if ((int)res.size() >= cap) return;
        }
    };
    dfs(dfs, 0, 0, mask);
    return res;
}

double solve_lp_val(int n, const vector<uint32_t>& sets) {
    int m = (int)sets.size();
    if (m == 0) return 1.0;
    int cols = m + n + 1;
    vector<double> T((n + 1) * cols, 0.0);
    auto at = [&](int r, int c) -> double& { return T[r * cols + c]; };
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < m; ++j) if ((sets[j] >> i) & 1u) at(i, j) = 1.0;
        at(i, m + i) = 1.0;
        at(i, cols - 1) = 1.0;
    }
    for (int j = 0; j < m; ++j) at(n, j) = -1.0;
    vector<int> basis(n);
    for (int i = 0; i < n; ++i) basis[i] = m + i;
    const double EPS = 1e-11;
    for (int iter = 0; iter < 50000; ++iter) {
        int enter = -1;
        for (int c = 0; c < m + n; ++c) if (at(n, c) < -EPS) { enter = c; break; }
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

vector<uint32_t> build_F3(const Digraph& D, const uint32_t cmask[3]) {
    int n = D.n;
    uint32_t all = (1u << n) - 1u;
    vector<uint32_t> fam;
    for (int c = 0; c < 3; ++c) {
        for (uint32_t k : get_kernels(D, all ^ cmask[c], 200)) fam.push_back(k);
        uint32_t np_c = cmask[c];
        for (int u = 0; u < n; ++u) if ((cmask[c] >> u) & 1u) np_c |= D.out[u];
        uint32_t rem = all & ~np_c;
        for (uint32_t k : get_kernels(D, rem, 200)) {
            uint32_t np_k = 0;
            for (int u = 0; u < n; ++u) if ((k >> u) & 1u) np_k |= D.out[u];
            fam.push_back(k | (cmask[c] & ~np_k));
        }
    }
    sort(fam.begin(), fam.end());
    fam.erase(unique(fam.begin(), fam.end()), fam.end());
    return fam;
}

int count_disj(const vector<uint32_t>& fam) {
    int cnt = 0;
    for (size_t i = 0; i < fam.size(); ++i)
        for (size_t j = i + 1; j < fam.size(); ++j)
            if ((fam[i] & fam[j]) == 0) cnt++;
    return cnt;
}

int main() {
    mt19937_64 rng(314159);
    for (int n : {6, 9, 12}) {
        uint32_t cmask[3] = {0, 0, 0};
        for (int i = 0; i < n; ++i) cmask[i % 3] |= (1u << i);
        int no_disj = 0, viol = 0;
        double best_val = 0.0;
        Digraph best_D(n);
        for (int r = 0; r < 30; ++r) {
            Digraph D(n);
            for (int v = 0; v < n; ++v) {
                int u;
                do { u = rng() % n; } while (u % 3 == v % 3);
                D.add_arc(u, v);
            }
            for (int u = 0; u < n; ++u)
                for (int v = 0; v < n; ++v)
                    if (u % 3 != v % 3 && (rng() % 3 == 0)) D.add_arc(u, v);
            auto fam = build_F3(D, cmask);
            int cur_dp = count_disj(fam);
            double cur_val = (cur_dp == 0) ? solve_lp_val(n, fam) : 0.5;
            double cur_sc = (cur_dp == 0) ? (2.0 + cur_val) : (1.0 / (1.0 + cur_dp));
            for (int step = 0; step < 400; ++step) {
                double T = 0.05 * pow(0.002 / 0.05, (double)step / 400.0);
                int u = rng() % n, v;
                do { v = rng() % n; } while (u % 3 == v % 3);
                Digraph cand = D;
                if (cand.has_arc(u, v)) cand.rem_arc(u, v); else cand.add_arc(u, v);
                if (!cand.is_source_free()) continue;
                auto cfam = build_F3(cand, cmask);
                int ndp = count_disj(cfam);
                double nval = (ndp == 0) ? solve_lp_val(n, cfam) : 0.5;
                double nsc = (ndp == 0) ? (2.0 + nval) : (1.0 / (1.0 + ndp));
                if (nsc > cur_sc || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((nsc - cur_sc) / T)) {
                    D = cand; cur_sc = nsc; cur_dp = ndp; cur_val = nval;
                    if (ndp == 0) {
                        no_disj++;
                        if (nval > 0.5 + 1e-7) viol++;
                        if (nval > best_val + 1e-9) { best_val = nval; best_D = D; }
                    }
                }
            }
        }
        cout << "SA 3-col F_3 n=" << n << ": no_disj_hits=" << no_disj
             << " viol(>0.5)=" << viol << " best_nodisj_val=" << fixed << setprecision(6) << best_val << "\n";
        if (no_disj > 0) {
            cout << "  example no-disj F_3 arcs (col=i%3): ";
            for (int u = 0; u < n; ++u) for (int v = 0; v < n; ++v) if (best_D.has_arc(u, v)) cout << u << "->" << v << " ";
            cout << "\n";
        }
    }
    return 0;
}
