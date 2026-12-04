#include <iostream>
#include <vector>
#include <algorithm>
#include <random>
#include <cmath>
#include <iomanip>
#include <numeric>
#include <cassert>

using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out_mask, in_mask;
    Digraph(int n_ = 0) : n(n_), out_mask(n_, 0), in_mask(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out_mask[u] |= (1ULL << v);
        in_mask[v] |= (1ULL << u);
    }
    void rem_arc(int u, int v) {
        out_mask[u] &= ~(1ULL << v);
        in_mask[v] &= ~(1ULL << u);
    }
};

void enum_qks(const Digraph& D, vector<uint64_t>& qks) {
    qks.clear();
    int n = D.n;
    uint64_t full = (1ULL << n) - 1;
    vector<uint64_t> adj_mask(n, 0), reach2(n, 0);
    for (int u = 0; u < n; ++u) {
        adj_mask[u] = D.out_mask[u] | D.in_mask[u] | (1ULL << u);
        uint64_t r1 = D.out_mask[u] | (1ULL << u);
        uint64_t r2 = r1;
        for (int v = 0; v < n; ++v) if ((r1 >> v) & 1) r2 |= D.out_mask[v];
        reach2[u] = r2;
    }
    auto dfs = [&](auto&& self, int start, uint64_t Q, uint64_t forb, uint64_t cov2) -> void {
        if (cov2 == full) qks.push_back(Q);
        uint64_t uncov = full & ~cov2;
        if (uncov) {
            uint64_t rem = (~forb) & full & ~((1ULL << start) - 1);
            uint64_t can = 0;
            for (int u = start; u < n; ++u) if ((rem >> u) & 1) can |= reach2[u];
            if ((uncov & can) != uncov) return;
        }
        for (int u = start; u < n; ++u) {
            if ((forb >> u) & 1) continue;
            self(self, u + 1, Q | (1ULL << u), forb | adj_mask[u], cov2 | reach2[u]);
        }
    };
    dfs(dfs, 0, 0, 0, 0);
}

// Solve WLQK (max min_v Pr[v in N^+[Q]]) over a given subset of QKs!
// Returns min_v Pr[v in N^+[Q]] (>= 0.5 means WLQK>=1/2 holds on this subset!)
double solve_wlqk(const Digraph& D, const vector<uint64_t>& qks) {
    int n = D.n, m = n, K = (int)qks.size();
    if (K == 0) return -1.0;
    const double EPS = 1e-11;
    vector<vector<double>> T(m + 1, vector<double>(K + m + 1, 0.0));
    for (int j = 0; j < K; ++j) {
        uint64_t Q = qks[j];
        uint64_t cov1 = Q;
        for (int u = 0; u < n; ++u) if ((Q >> u) & 1) cov1 |= D.out_mask[u];
        for (int v = 0; v < n; ++v) T[v][j] = -((((cov1 >> v) & 1) ? 1.0 : 0.0) + 1.0);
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
        assert(enter != -1);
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
    // 1. Check P7 -> C3 (n=10)
    {
        Digraph D(10);
        for (int u = 0; u < 7; ++u) for (int d : {1, 2, 4}) D.add_arc(u, (u + d) % 7);
        D.add_arc(7, 8); D.add_arc(8, 9); D.add_arc(9, 7);
        D.add_arc(0, 7); D.add_arc(1, 7); D.add_arc(2, 8); D.add_arc(3, 8); D.add_arc(4, 9); D.add_arc(5, 9);
        vector<uint64_t> qks, sqks;
        enum_qks(D, qks);
        for (auto Q : qks) if (__builtin_popcountll(Q) <= 5) sqks.push_back(Q);
        cout << "P7 -> C3 (n=10): |all QKs|=" << qks.size() << ", |small QKs|=" << sqks.size()
             << ", WLQK(small)=" << fixed << setprecision(6) << solve_wlqk(D, sqks) << "\n";
    }
    // 2. Check C_9(1, 4, 6)
    {
        Digraph D(9);
        for (int u = 0; u < 9; ++u) for (int d : {1, 4, 6}) D.add_arc(u, (u + d) % 9);
        vector<uint64_t> qks, sqks;
        enum_qks(D, qks);
        for (auto Q : qks) if (__builtin_popcountll(Q) <= 4) sqks.push_back(Q);
        cout << "C_9(1,4,6) (n=9): |all QKs|=" << qks.size() << ", |small QKs|=" << sqks.size()
             << ", WLQK(small)=" << solve_wlqk(D, sqks) << "\n";
    }
    // 3. Test WLQK(small QKs, |Q| <= floor(n/2)) on 500 random oriented sink-free Delta^-<=3 (n=7..14) + SA!
    mt19937 rng(314159);
    int tested = 0, fail_small = 0;
    double min_wlqk_small = 1e9;
    for (int tr = 0; tr < 400; ++tr) {
        int n = 7 + (tr % 8);
        Digraph D(n);
        for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
        for (int e = 0; e < 3 * n; ++e) {
            int u = rng() % n, v = rng() % n;
            if (u == v || (((D.out_mask[u] | D.in_mask[u]) >> v) & 1) || __builtin_popcountll(D.in_mask[v]) >= 3) continue;
            D.add_arc(u, v);
        }
        vector<uint64_t> qks, sqks;
        enum_qks(D, qks);
        for (auto Q : qks) if (__builtin_popcountll(Q) <= n / 2) sqks.push_back(Q);
        double w = solve_wlqk(D, sqks);
        tested++;
        if (w < min_wlqk_small) min_wlqk_small = w;
        if (w < 0.5 - 1e-7) fail_small++;
    }
    cout << "400 random ori sf sink-free Delta^-<=3 (n=7..14): WLQK(|Q|<=floor(n/2)) fail=" << fail_small
         << ", min=" << min_wlqk_small << "\n";
    return 0;
}
