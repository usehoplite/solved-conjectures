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
};

bool is_acyclic(const Digraph& D, uint64_t mask) {
    uint64_t rem = mask;
    while (rem) {
        uint64_t prog = 0, t = rem;
        while (t) {
            int u = __builtin_ctzll(t); t &= t - 1;
            if ((D.in_mask[u] & rem) == 0) prog |= (1ULL << u);
        }
        if (!prog) return false;
        rem &= ~prog;
    }
    return true;
}

bool find_3acyclic(const Digraph& D, vector<uint64_t>& A) {
    A.assign(3, 0);
    auto dfs = [&](auto&& self, int v) -> bool {
        if (v == D.n) return true;
        for (int c = 0; c < 3; ++c) {
            if (is_acyclic(D, A[c] | (1ULL << v))) {
                A[c] |= (1ULL << v);
                if (self(self, v + 1)) return true;
                A[c] &= ~(1ULL << v);
            }
        }
        return false;
    };
    return dfs(dfs, 0);
}

vector<int> topo_order(const Digraph& D, uint64_t mask) {
    vector<int> ord;
    uint64_t rem = mask;
    while (rem) {
        uint64_t t = rem;
        while (t) {
            int u = __builtin_ctzll(t); t &= t - 1;
            if ((D.in_mask[u] & rem) == 0) {
                ord.push_back(u);
                rem &= ~(1ULL << u);
            }
        }
    }
    return ord;
}

uint64_t cl_qk(const Digraph& D, const vector<int>& perm) {
    int n = D.n;
    uint64_t alive = (1ULL << n) - 1;
    vector<int> pivots;
    for (int v : perm) {
        if (!((alive >> v) & 1ULL)) continue;
        pivots.push_back(v);
        alive &= ~((1ULL << v) | D.out_mask[v]);
    }
    uint64_t Q = 0, cov1 = 0;
    for (int i = (int)pivots.size() - 1; i >= 0; --i) {
        int v = pivots[i];
        if (!((cov1 >> v) & 1ULL)) {
            Q |= (1ULL << v);
            cov1 |= (1ULL << v) | D.out_mask[v];
        }
    }
    return Q;
}

double solve_sim_tstar(const Digraph& D, const vector<uint64_t>& qks) {
    int n = D.n, m = n + 1, K = (int)qks.size();
    if (K == 0) return 1e9;
    const double EPS = 1e-11;
    vector<vector<double>> T(m + 1, vector<double>(K + m + 1, 0.0));
    for (int j = 0; j < K; ++j) {
        uint64_t Q = qks[j];
        int sz = __builtin_popcountll(Q);
        uint64_t cov1 = Q;
        for (int u = 0; u < n; ++u) if ((Q >> u) & 1) cov1 |= D.out_mask[u];
        T[0][j] = -(0.5 - (double)sz / n + 2.0);
        for (int v = 0; v < n; ++v) T[v + 1][j] = -((((cov1 >> v) & 1) ? 0.5 : -0.5) + 2.0);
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
    return 2.0 - 1.0 / (-T[m][cols]);
}

double test_6perm(const Digraph& D) {
    vector<uint64_t> A;
    assert(find_3acyclic(D, A));
    vector<vector<int>> ords(3);
    for (int c = 0; c < 3; ++c) ords[c] = topo_order(D, A[c]);
    vector<int> p = {0, 1, 2};
    vector<uint64_t> qks;
    do {
        vector<int> perm;
        for (int c : p) perm.insert(perm.end(), ords[c].begin(), ords[c].end());
        qks.push_back(cl_qk(D, perm));
    } while (next_permutation(p.begin(), p.end()));
    sort(qks.begin(), qks.end());
    qks.erase(unique(qks.begin(), qks.end()), qks.end());
    return solve_sim_tstar(D, qks);
}

int main() {
    auto run_one = [&](const string& name, const Digraph& D) {
        cout << name << ": 6perm t* = " << fixed << setprecision(6) << test_6perm(D) << "\n";
    };
    {
        Digraph D(7);
        for (int u = 0; u < 7; ++u) for (int d : {1, 2, 4}) D.add_arc(u, (u + d) % 7);
        run_one("Paley_7", D);
    }
    {
        Digraph D(9);
        for (int u = 0; u < 9; ++u) for (int d : {1, 4, 6}) D.add_arc(u, (u + d) % 9);
        run_one("C_9(1,4,6)", D);
    }
    {
        Digraph D(10);
        for (int u = 0; u < 7; ++u) for (int d : {1, 2, 4}) D.add_arc(u, (u + d) % 7);
        D.add_arc(7, 8); D.add_arc(8, 9); D.add_arc(9, 7);
        D.add_arc(0, 7); D.add_arc(1, 7); D.add_arc(2, 8); D.add_arc(3, 8); D.add_arc(4, 9); D.add_arc(5, 9);
        run_one("P7 -> C3", D);
    }
    mt19937 rng(42);
    int fails = 0, tot = 0;
    double worst = -1e9;
    for (int tr = 0; tr < 300; ++tr) {
        int n = 7 + (tr % 8);
        Digraph D(n);
        for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
        for (int e = 0; e < 3 * n; ++e) {
            int u = rng() % n, v = rng() % n;
            if (u == v || (((D.out_mask[u] | D.in_mask[u]) >> v) & 1) || __builtin_popcountll(D.in_mask[v]) >= 3) continue;
            D.add_arc(u, v);
        }
        double ts = test_6perm(D);
        tot++;
        worst = max(worst, ts);
        if (ts > 1e-7) fails++;
    }
    cout << "300 random ori sf sink-free Delta^-<=3: 6perm fails=" << fails << "/" << tot << ", worst_t*=" << worst << "\n";
    return 0;
}
