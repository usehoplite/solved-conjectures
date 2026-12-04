#include <iostream>
#include <vector>
#include <algorithm>
#include <random>
#include <cmath>
#include <iomanip>
#include <cassert>

using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    void rem_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
};

void enum_small_qks(const Digraph& D, vector<uint64_t>& sqks) {
    sqks.clear();
    int n = D.n, lim = n / 2;
    uint64_t full = (1ULL << n) - 1;
    vector<uint64_t> adj(n, 0), reach2(n, 0);
    for (int u = 0; u < n; ++u) {
        adj[u] = D.out[u] | D.in[u] | (1ULL << u);
        uint64_t r1 = D.out[u] | (1ULL << u), r2 = r1;
        for (int v = 0; v < n; ++v) if ((r1 >> v) & 1ULL) r2 |= D.out[v];
        reach2[u] = r2;
    }
    auto dfs = [&](auto&& self, int start, int sz, uint64_t Q, uint64_t forb, uint64_t cov2) -> void {
        if (cov2 == full) sqks.push_back(Q);
        if (sz == lim) return;
        uint64_t uncov = full & ~cov2;
        if (uncov) {
            uint64_t rem = (~forb) & full & ~((1ULL << start) - 1);
            uint64_t can = 0;
            for (int u = start; u < n; ++u) if ((rem >> u) & 1ULL) can |= reach2[u];
            if ((uncov & can) != uncov) return;
        }
        for (int u = start; u < n; ++u) {
            if ((forb >> u) & 1ULL) continue;
            self(self, u + 1, sz + 1, Q | (1ULL << u), forb | adj[u], cov2 | reach2[u]);
        }
    };
    dfs(dfs, 0, 0, 0, 0, 0);
}

double solve_wlqk(const Digraph& D, const vector<uint64_t>& qks) {
    int n = D.n, m = n, K = (int)qks.size();
    if (K == 0) return -1.0;
    const double EPS = 1e-11;
    vector<vector<double>> T(m + 1, vector<double>(K + m + 1, 0.0));
    for (int j = 0; j < K; ++j) {
        uint64_t Q = qks[j], cov1 = Q;
        for (int u = 0; u < n; ++u) if ((Q >> u) & 1ULL) cov1 |= D.out[u];
        for (int v = 0; v < n; ++v) T[v][j] = -((((cov1 >> v) & 1ULL) ? 1.0 : 0.0) + 1.0);
    }
    for (int i = 0; i < m; ++i) { T[i][K + i] = 1.0; T[i][K + m] = -1.0; }
    for (int j = 0; j < K; ++j) T[m][j] = 1.0;
    int cols = K + m;
    for (int iter = 0; iter < 5000; ++iter) {
        int leave = -1; double min_rhs = -EPS;
        for (int i = 0; i < m; ++i) if (T[i][cols] < min_rhs) { min_rhs = T[i][cols]; leave = i; }
        if (leave == -1) break;
        int enter = -1; double best_ratio = 1e300;
        for (int j = 0; j < cols; ++j) {
            if (T[leave][j] < -EPS) {
                double ratio = T[m][j] / (-T[leave][j]);
                if (ratio < best_ratio - 1e-13) { best_ratio = ratio; enter = j; }
            }
        }
        if (enter == -1) return -1.0;
        double piv = T[leave][enter];
        for (int j = 0; j <= cols; ++j) T[leave][j] /= piv;
        for (int i = 0; i <= m; ++i) {
            if (i == leave) continue;
            double f = T[i][enter];
            if (fabs(f) < 1e-15) continue;
            for (int j = 0; j <= cols; ++j) T[i][j] -= f * T[leave][j];
        }
    }
    return 1.0 / (-T[m][cols]) - 1.0;
}

int main() {
    mt19937 rng(20261204);
    double global_min = 1e9;
    int evals = 0;
    for (int n : {7, 8, 9, 10, 11, 12}) {
        double min_n = 1e9;
        for (int rep = 0; rep < 15; ++rep) {
            Digraph D(n);
            for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
            for (int e = 0; e < 3 * n; ++e) {
                int u = rng() % n, v = rng() % n;
                if (u == v || D.has_arc(u, v) || D.has_arc(v, u) || __builtin_popcountll(D.in[v]) >= 3) continue;
                D.add_arc(u, v);
            }
            vector<uint64_t> sqks;
            enum_small_qks(D, sqks);
            double cur = solve_wlqk(D, sqks);
            evals++;
            min_n = min(min_n, cur);
            double temp = 0.05;
            for (int st = 0; st < 250; ++st) {
                temp *= 0.99;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                Digraph cand = D; bool ch = false;
                if (cand.has_arc(u, v) && __builtin_popcountll(cand.out[u]) > 1 && __builtin_popcountll(cand.in[v]) > 1) {
                    cand.rem_arc(u, v); ch = true;
                } else if (!cand.has_arc(u, v) && !cand.has_arc(v, u) && __builtin_popcountll(cand.in[v]) < 3) {
                    cand.add_arc(u, v); ch = true;
                }
                if (!ch) continue;
                enum_small_qks(cand, sqks);
                double nxt = solve_wlqk(cand, sqks);
                evals++;
                if (nxt <= cur || exp(-(nxt - cur) / max(temp, 1e-4)) > (double)rng() / rng.max()) {
                    D = cand; cur = nxt;
                    min_n = min(min_n, cur);
                }
            }
        }
        cout << "n=" << n << ": min Small-QK WLQK = " << fixed << setprecision(6) << min_n << "\n";
        global_min = min(global_min, min_n);
    }
    cout << "Total evals=" << evals << ", global min Small-QK WLQK = " << global_min << "\n";
    return 0;
}
