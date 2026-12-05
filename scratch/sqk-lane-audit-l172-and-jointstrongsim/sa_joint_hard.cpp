#include <bits/stdc++.h>
using namespace std;

struct QK { uint32_t q, cov1; };
int N;
uint32_t adj[16], undir[16];
vector<QK> qks;

void dfs_qk(int v, uint32_t mask, uint32_t forbid, uint32_t cov1) {
    if (v == N) {
        if (!mask) return;
        uint32_t cov2 = cov1, m = cov1;
        while (m) { int w = __builtin_ctz(m); m &= m - 1; cov2 |= adj[w]; }
        if (cov2 == ((1u << N) - 1u)) qks.push_back({mask, cov1});
        return;
    }
    dfs_qk(v + 1, mask, forbid, cov1);
    if (!((forbid >> v) & 1u))
        dfs_qk(v + 1, mask | (1u << v), forbid | undir[v] | (1u << v), cov1 | (1u << v) | adj[v]);
}

void compute_qks() {
    qks.clear();
    for (int i = 0; i < N; ++i) undir[i] = 0;
    for (int u = 0; u < N; ++u)
        for (int v = 0; v < N; ++v)
            if ((adj[u] >> v) & 1u) { undir[u] |= (1u << v); undir[v] |= (1u << u); }
    dfs_qk(0, 0, 0, 0);
}

bool is_source_free() {
    uint32_t in_has = 0;
    for (int u = 0; u < N; ++u) in_has |= adj[u];
    return in_has == ((1u << N) - 1u);
}

double solve_simplex() {
    int m = (int)qks.size(), k = 2 * N;
    if (m == 0) return -1.0;
    if (m > 3000) return 0.5;
    int nv = m + 1 + k, rows = k + 2;
    vector<double> tab(rows * (nv + 1), 0.0);
    auto at = [&](int r, int c) -> double& { return tab[r * (nv + 1) + c]; };
    vector<int> basis(k + 1);
    for (int j = 0; j < m; ++j) at(0, j) = 1.0;
    at(0, nv) = 1.0; basis[0] = 0;
    auto Cij = [&](int i, int j) -> double {
        if (i < N) return 0.5 - ((qks[j].q >> i) & 1u ? 1.0 : 0.0);
        int v = i - N;
        return ((qks[j].cov1 >> v) & 1u ? 1.0 : 0.0) - 0.5;
    };
    for (int i = 0; i < k; ++i) {
        basis[1 + i] = m + 1 + i;
        double c0 = Cij(i, 0);
        for (int j = 1; j < m; ++j) at(1 + i, j) = c0 - Cij(i, j);
        at(1 + i, m) = 1.0; at(1 + i, m + 1 + i) = 1.0; at(1 + i, nv) = 1.0 + c0;
    }
    at(k + 1, m) = -1.0;
    for (int iter = 0; iter < 5000; ++iter) {
        int enter = -1; double min_rc = -1e-9;
        for (int j = 0; j < nv; ++j) if (at(k + 1, j) < min_rc) { min_rc = at(k + 1, j); enter = j; }
        if (enter == -1) break;
        int leave = -1; double best_r = 1e18;
        for (int i = 0; i <= k; ++i) {
            double a = at(i, enter);
            if (a > 1e-11) {
                double r = at(i, nv) / a;
                if (r < best_r - 1e-12 || (fabs(r - best_r) <= 1e-12 && basis[i] < basis[leave])) {
                    best_r = r; leave = i;
                }
            }
        }
        if (leave == -1) break;
        double inv = 1.0 / at(leave, enter);
        for (int j = 0; j <= nv; ++j) at(leave, j) *= inv;
        for (int i = 0; i <= k + 1; ++i) {
            if (i == leave) continue;
            double f = at(i, enter);
            if (fabs(f) < 1e-15) continue;
            for (int j = 0; j <= nv; ++j) at(i, j) -= f * at(leave, j);
        }
        basis[leave] = enter;
    }
    return at(k + 1, nv) - 1.0;
}

void report_ce(const char* tag, double val) {
    cout << "COUNTEREXAMPLE " << tag << " n=" << N << " #QK=" << qks.size()
         << " val=" << fixed << setprecision(6) << val << " adj=[";
    for (int i = 0; i < N; ++i) { if (i) cout << ","; cout << adj[i]; }
    cout << "]" << endl;
}

int main() {
    mt19937_64 rng(998244353ULL);
    // 1. Exhaustive ALL labeled source-free digraphs on n=3 (64 total) and n=4 (4096 total)
    for (int n : {3, 4}) {
        N = n;
        int edges = n * (n - 1);
        int sf = 0, fails = 0;
        double minv = 1.0;
        for (uint32_t mask = 0; mask < (1u << edges); ++mask) {
            for (int i = 0; i < n; ++i) adj[i] = 0;
            int bit = 0;
            for (int u = 0; u < n; ++u)
                for (int v = 0; v < n; ++v)
                    if (u != v) {
                        if ((mask >> bit) & 1u) adj[u] |= (1u << v);
                        bit++;
                    }
            if (!is_source_free()) continue;
            sf++;
            compute_qks();
            double v = solve_simplex();
            if (v < minv) minv = v;
            if (v < -1e-6) { fails++; report_ce("EXH", v); return 0; }
        }
        cout << "EXHAUSTIVE n=" << n << ": sf=" << sf << " fails=" << fails << " min=" << minv << endl;
    }

    // 2. Adversarial 2-SCC digraphs C1 -> C2 (n1 in {3,5,7}, n2 in {3,4,5,6,7})
    int two_scc_tested = 0;
    double min_2scc = 1.0;
    for (auto [n1, n2] : vector<pair<int,int>>{{3,3},{3,4},{3,5},{3,6},{5,3},{5,4},{5,5},{7,3},{7,4},{7,5},{3,7}}) {
        N = n1 + n2;
        for (int trial = 0; trial < 300; ++trial) {
            for (int i = 0; i < N; ++i) adj[i] = 0;
            // C1: Paley/cycle/random SC
            if (n1 == 7 && (trial % 2 == 0)) {
                int qr[3] = {1, 2, 4};
                for (int u = 0; u < 7; ++u) for (int s : qr) adj[u] |= (1u << ((u + s) % 7));
            } else {
                for (int u = 0; u < n1; ++u) adj[u] |= (1u << ((u + 1) % n1));
                for (int u = 0; u < n1; ++u)
                    for (int v = 0; v < n1; ++v)
                        if (u != v && (rng() % 100) < 25) adj[u] |= (1u << v);
            }
            // C2: cycle + random arcs (possibly with digons or oriented)
            for (int u = 0; u < n2; ++u) adj[n1 + u] |= (1u << (n1 + (u + 1) % n2));
            for (int u = 0; u < n2; ++u)
                for (int v = 0; v < n2; ++v)
                    if (u != v && (rng() % 100) < 30) adj[n1 + u] |= (1u << (n1 + v));
            // Cross arcs C1 -> C2
            int p_cross = (trial % 4 == 0 ? 15 : (trial % 4 == 1 ? 35 : (trial % 4 == 2 ? 60 : 85)));
            for (int u = 0; u < n1; ++u)
                for (int v = 0; v < n2; ++v)
                    if ((int)(rng() % 100) < p_cross) adj[u] |= (1u << (n1 + v));
            compute_qks();
            if (qks.size() > 2500) continue;
            double val = solve_simplex();
            two_scc_tested++;
            if (val < min_2scc) min_2scc = val;
            if (val < -1e-6) { report_ce("2SCC", val); return 0; }
        }
    }
    cout << "2-SCC tested=" << two_scc_tested << " min_margin=" << min_2scc << endl;

    // 3. Dense / Tournaments / Semicomplete / Low-alpha (n=7..14)
    int dense_tested = 0;
    double min_dense = 1.0;
    for (int n = 7; n <= 14; ++n) {
        N = n;
        int trials = (n <= 11 ? 400 : 150);
        for (int t = 0; t < trials; ++t) {
            for (int i = 0; i < N; ++i) adj[i] = 0;
            int mode = t % 3; // 0=tournament, 1=semicomplete+digons, 2=80% oriented
            for (int u = 0; u < N; ++u) {
                for (int v = u + 1; v < N; ++v) {
                    if (mode == 0) {
                        if (rng() & 1) adj[u] |= (1u << v); else adj[v] |= (1u << u);
                    } else if (mode == 1) {
                        int r = rng() % 5;
                        if (r == 0) { adj[u] |= (1u << v); adj[v] |= (1u << u); }
                        else if (r <= 2) adj[u] |= (1u << v);
                        else adj[v] |= (1u << u);
                    } else {
                        int r = rng() % 10;
                        if (r < 4) adj[u] |= (1u << v);
                        else if (r < 8) adj[v] |= (1u << u);
                    }
                }
            }
            if (!is_source_free()) continue;
            compute_qks();
            if (qks.size() > 2500) continue;
            double val = solve_simplex();
            dense_tested++;
            if (val < min_dense) min_dense = val;
            if (val < -1e-6) { report_ce("DENSE", val); return 0; }
        }
    }
    cout << "DENSE/TOURNAMENT tested=" << dense_tested << " min_margin=" << min_dense << endl;
    return 0;
}
