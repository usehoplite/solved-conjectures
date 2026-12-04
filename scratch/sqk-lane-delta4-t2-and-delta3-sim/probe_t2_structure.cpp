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

bool has_2disj_cov(const Digraph& D, const vector<uint64_t>& qks) {
    int n = D.n;
    uint64_t full = (1ULL << n) - 1;
    vector<uint64_t> cov1(qks.size());
    for (size_t i = 0; i < qks.size(); ++i) {
        uint64_t c = qks[i];
        for (int u = 0; u < n; ++u) if ((qks[i] >> u) & 1) c |= D.out_mask[u];
        cov1[i] = c;
    }
    for (size_t i = 0; i < qks.size(); ++i)
        for (size_t j = i + 1; j < qks.size(); ++j)
            if ((qks[i] & qks[j]) == 0 && (cov1[i] | cov1[j]) == full) return true;
    return false;
}

// Check 2-OKP? No, check if every oriented sink-free 3-in-regular circulant has 2-disj-N+cov!
// Also check: what is the MAXIMUM t* of Sim(D) across ALL oriented circulants of degree <= 3 (n=7..16)?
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
    vector<int> basis(m);
    iota(basis.begin(), basis.end(), K);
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
        basis[leave] = enter;
    }
    return 2.0 - 1.0 / (-T[m][cols]);
}

int main() {
    cout << "=== 1. All oriented 3-regular circulants (n=7..15) ===\n";
    int circ_tested = 0, circ_2disj_fail = 0, circ_sim_fail = 0;
    double worst_circ_t = -1e9;
    for (int n = 7; n <= 15; ++n) {
        int half = (n - 1) / 2;
        // Choose 3 distinct distances from {1..n-1} with no d and n-d both chosen
        vector<int> cands;
        for (int d = 1; d < n; ++d) if (2 * d != n) cands.push_back(d);
        int C = (int)cands.size();
        for (int a = 0; a < C; ++a) {
            for (int b = a + 1; b < C; ++b) {
                if (cands[a] + cands[b] == n) continue;
                for (int c = b + 1; c < C; ++c) {
                    if (cands[a] + cands[c] == n || cands[b] + cands[c] == n) continue;
                    // Symmetry break: first distance <= half
                    if (cands[a] > half) continue;
                    Digraph D(n);
                    for (int u = 0; u < n; ++u) {
                        D.add_arc(u, (u + cands[a]) % n);
                        D.add_arc(u, (u + cands[b]) % n);
                        D.add_arc(u, (u + cands[c]) % n);
                    }
                    vector<uint64_t> qks;
                    enum_qks(D, qks);
                    bool h2 = has_2disj_cov(D, qks);
                    double ts = solve_sim_tstar(D, qks);
                    circ_tested++;
                    if (!h2) {
                        circ_2disj_fail++;
                        cout << "  NO 2-disj-N+cov: C_" << n << "(" << cands[a] << "," << cands[b] << "," << cands[c]
                             << "), |QKs|=" << qks.size() << ", t*=" << fixed << setprecision(6) << ts << "\n";
                    }
                    if (ts > worst_circ_t) worst_circ_t = ts;
                    if (ts > 1e-7) circ_sim_fail++;
                }
            }
        }
    }
    cout << "Circulants tested=" << circ_tested << ", 2disj_fail=" << circ_2disj_fail
         << ", sim_fail=" << circ_sim_fail << ", worst_t*=" << worst_circ_t << "\n";

    cout << "\n=== 2. Random 3-in-regular oriented sink-free (n=8..13) ===\n";
    mt19937 rng(2026);
    int reg_tested = 0, reg_2disj_fail = 0, reg_sim_fail = 0;
    double worst_reg_t = -1e9;
    for (int tr = 0; tr < 300; ++tr) {
        int n = 8 + (tr % 6);
        // Build random 3-in-regular oriented sink-free
        Digraph D(n);
        bool ok = false;
        for (int att = 0; att < 100; ++att) {
            D = Digraph(n);
            vector<int> indeg(n, 0);
            for (int v = 0; v < n; ++v) {
                vector<int> pool;
                for (int u = 0; u < n; ++u)
                    if (u != v && !((D.out_mask[v] >> u) & 1)) pool.push_back(u);
                shuffle(pool.begin(), pool.end(), rng);
                if ((int)pool.size() < 3) break;
                for (int k = 0; k < 3; ++k) { D.add_arc(pool[k], v); indeg[v]++; }
            }
            bool good = true;
            for (int v = 0; v < n; ++v)
                if (__builtin_popcountll(D.in_mask[v]) != 3 || D.out_mask[v] == 0) good = false;
            if (good) { ok = true; break; }
        }
        if (!ok) continue;
        vector<uint64_t> qks;
        enum_qks(D, qks);
        bool h2 = has_2disj_cov(D, qks);
        double ts = solve_sim_tstar(D, qks);
        reg_tested++;
        if (!h2) reg_2disj_fail++;
        if (ts > worst_reg_t) worst_reg_t = ts;
        if (ts > 1e-7) reg_sim_fail++;
    }
    cout << "Random 3-in-reg tested=" << reg_tested << ", 2disj_fail=" << reg_2disj_fail
         << ", sim_fail=" << reg_sim_fail << ", worst_t*=" << worst_reg_t << "\n";
    return 0;
}
