#include <bits/stdc++.h>
using namespace std;

struct Digraph { int n; vector<uint32_t> out; };

bool is_source_free(const Digraph& D) {
    uint32_t has_in = 0;
    for (int u = 0; u < D.n; ++u) has_in |= D.out[u];
    return has_in == ((1u << D.n) - 1u);
}

bool has_indep_3(const Digraph& D) {
    vector<uint32_t> nonadj(D.n, 0);
    uint32_t full = (1u << D.n) - 1u;
    for (int u = 0; u < D.n; ++u) {
        uint32_t adj = D.out[u] | (1u << u);
        for (int v = 0; v < D.n; ++v) if ((D.out[v] >> u) & 1u) adj |= (1u << v);
        nonadj[u] = full ^ adj;
    }
    for (int u = 0; u < D.n; ++u) {
        uint32_t m = nonadj[u] >> (u + 1);
        while (m) {
            int v = u + 1 + __builtin_ctz(m);
            m &= m - 1;
            if ((nonadj[u] & nonadj[v]) >> (v + 1)) return true;
        }
    }
    return false;
}

void get_qks(const Digraph& D, vector<uint32_t>& qks, vector<uint32_t>& co_list, int cap = 500) {
    qks.clear(); co_list.clear();
    vector<uint32_t> adj(D.n, 0);
    for (int u = 0; u < D.n; ++u)
        for (int v = 0; v < D.n; ++v)
            if ((D.out[u] >> v) & 1u) { adj[u] |= 1u << v; adj[v] |= 1u << u; }
    uint32_t full = (1u << D.n) - 1u;
    function<void(int, uint32_t, uint32_t)> dfs = [&](int u, uint32_t q, uint32_t blocked) {
        if ((int)qks.size() >= cap) return;
        if (u == D.n) {
            uint32_t n1 = 0, tmp = q;
            while (tmp) { int i = __builtin_ctz(tmp); tmp &= tmp - 1; n1 |= D.out[i]; }
            uint32_t co = q | n1;
            uint32_t n2 = 0; tmp = n1;
            while (tmp) { int i = __builtin_ctz(tmp); tmp &= tmp - 1; n2 |= D.out[i]; }
            if ((co | n2) == full) { qks.push_back(q); co_list.push_back(co); }
            return;
        }
        if (!((blocked >> u) & 1u)) dfs(u + 1, q | (1u << u), blocked | adj[u] | (1u << u));
        dfs(u + 1, q, blocked);
    };
    dfs(0, 0, 0);
}

double solve_jss_lp(int n, const vector<uint32_t>& qks, const vector<uint32_t>& co_list) {
    int m = (int)qks.size();
    if (m == 0) return -1.0;
    int rows = 2 * n + 1, cols = m + 1 + 2 * n;
    vector<double> tab((rows + 1) * (cols + 1), 0.0);
    auto at = [&](int r, int c) -> double& { return tab[r * (cols + 1) + c]; };
    for (int j = 0; j < m; ++j) at(0, j) = 1.0;
    at(0, cols) = 1.0;
    for (int v = 0; v < n; ++v) {
        int r1 = 1 + v, r2 = 1 + n + v;
        for (int j = 0; j < m; ++j) {
            at(r1, j) = ((qks[j] >> v) & 1u) ? 0.5 : -0.5;
            at(r2, j) = ((co_list[j] >> v) & 1u) ? -0.5 : 0.5;
        }
        at(r1, m) = 1.0; at(r1, m + 1 + v) = 1.0; at(r1, cols) = 1.0;
        at(r2, m) = 1.0; at(r2, m + 1 + n + v) = 1.0; at(r2, cols) = 1.0;
    }
    at(rows, m) = -1.0;
    vector<int> basis(rows);
    basis[0] = 0;
    for (int k = 0; k < 2 * n; ++k) basis[1 + k] = m + 1 + k;
    for (int r = 1; r < rows; ++r) {
        double f = at(r, 0);
        if (fabs(f) > 1e-12) for (int c = 0; c <= cols; ++c) at(r, c) -= f * at(0, c);
    }
    for (int iter = 0; iter < 5000; ++iter) {
        int pc = -1; double best_rc = -1e-9;
        for (int c = 0; c < cols; ++c) if (at(rows, c) < best_rc) { best_rc = at(rows, c); pc = c; }
        if (pc == -1) break;
        int pr = -1; double best_ratio = 1e100;
        for (int r = 0; r < rows; ++r) {
            double a = at(r, pc);
            if (a > 1e-11) {
                double ratio = at(r, cols) / a;
                if (ratio < best_ratio - 1e-12 || (fabs(ratio - best_ratio) <= 1e-12 && basis[r] < basis[pr])) {
                    best_ratio = ratio; pr = r;
                }
            }
        }
        if (pr == -1) break;
        double pv = at(pr, pc);
        for (int c = 0; c <= cols; ++c) at(pr, c) /= pv;
        for (int r = 0; r <= rows; ++r) {
            if (r == pr) continue;
            double f = at(r, pc);
            if (fabs(f) > 1e-14) for (int c = 0; c <= cols; ++c) at(r, c) -= f * at(pr, c);
        }
        basis[pr] = pc;
    }
    return at(rows, cols) - 1.0;
}

int main() {
    mt19937 rng(998244353);
    long long a2_solved = 0, a2_ce = 0;
    double a2_min_t = 1e9;
    // SA strictly on alpha(D) <= 2 digraphs n=6..12
    for (int n = 6; n <= 12; ++n) {
        for (int restart = 0; restart < 25; ++restart) {
            Digraph D{n, vector<uint32_t>(n, 0)};
            // Start from random tournament minus a few arcs (guaranteed alpha <= 2)
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v) {
                    if (rng() & 1) D.out[u] |= 1u << v;
                    else D.out[v] |= 1u << u;
                }
            // Remove random non-triangle-creating edges while keeping alpha <= 2
            for (int k = 0; k < n; ++k) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                Digraph cand = D;
                cand.out[u] &= ~(1u << v);
                cand.out[v] &= ~(1u << u);
                if (is_source_free(cand) && !has_indep_3(cand)) D = cand;
            }
            if (!is_source_free(D) || has_indep_3(D)) continue;
            vector<uint32_t> qks, co;
            get_qks(D, qks, co, 400);
            double cur_t = solve_jss_lp(n, qks, co);
            a2_solved++;
            if (cur_t < a2_min_t) a2_min_t = cur_t;
            for (int step = 0; step < 150; ++step) {
                Digraph cand = D;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                int op = rng() % 3;
                if (op == 0) cand.out[u] ^= (1u << v);
                else if (op == 1) { cand.out[u] &= ~(1u << v); cand.out[v] &= ~(1u << u); }
                else { // reverse arc
                    bool uv = (cand.out[u] >> v) & 1u;
                    bool vu = (cand.out[v] >> u) & 1u;
                    cand.out[u] = (cand.out[u] & ~(1u << v)) | (vu << v);
                    cand.out[v] = (cand.out[v] & ~(1u << u)) | (uv << u);
                }
                if (!is_source_free(cand) || has_indep_3(cand)) continue;
                get_qks(cand, qks, co, 400);
                if (qks.empty() || (int)qks.size() >= 400) continue;
                double nt = solve_jss_lp(n, qks, co);
                a2_solved++;
                if (nt < a2_min_t) a2_min_t = nt;
                if (nt < -1e-6) {
                    a2_ce++;
                    cout << "ALPHA<=2 CE n=" << n << " t=" << nt << "\n";
                }
                double temp = 0.03 * (1.0 - step / 150.0) + 0.001;
                if (nt <= cur_t || uniform_real_distribution<>(0,1)(rng) < exp((cur_t - nt) / temp)) {
                    D = cand; cur_t = nt;
                }
            }
        }
    }
    cout << "ALPHA<=2 SA (n=6..12): solved=" << a2_solved << " ce=" << a2_ce
         << " min_t=" << fixed << setprecision(6) << a2_min_t << "\n";

    // Also test Single-QK Joint Condition on random d-regular oriented digraphs n=7..13, d=2,3,4
    long long reg_tested = 0, reg_sqk_fail = 0, reg_jss_fail = 0;
    for (int n = 7; n <= 13; ++n) {
        for (int d = 2; d <= min(4, (n - 1) / 2); ++d) {
            for (int trial = 0; trial < 100; ++trial) {
                // Build random d-regular oriented digraph by union of d random derangements (retry if collision)
                Digraph D{n, vector<uint32_t>(n, 0)};
                bool ok = true;
                for (int layer = 0; layer < d; ++layer) {
                    vector<int> perm(n); iota(perm.begin(), perm.end(), 0);
                    bool found = false;
                    for (int att = 0; att < 50; ++att) {
                        shuffle(perm.begin(), perm.end(), rng);
                        bool good = true;
                        for (int u = 0; u < n; ++u) {
                            int v = perm[u];
                            if (v == u || ((D.out[u] >> v) & 1u) || ((D.out[v] >> u) & 1u)) { good = false; break; }
                        }
                        if (good) {
                            for (int u = 0; u < n; ++u) D.out[u] |= (1u << perm[u]);
                            found = true; break;
                        }
                    }
                    if (!found) { ok = false; break; }
                }
                if (!ok) continue;
                vector<uint32_t> qks, co;
                get_qks(D, qks, co, 400);
                if (qks.empty() || (int)qks.size() >= 400) continue;
                reg_tested++;
                bool has_sqk = false;
                for (size_t i = 0; i < qks.size(); ++i) {
                    if (2 * __builtin_popcount(qks[i]) <= n && 2 * __builtin_popcount(co[i]) >= n) {
                        has_sqk = true; break;
                    }
                }
                if (!has_sqk) {
                    reg_sqk_fail++;
                    cout << "REG SINGLE-QK FAIL n=" << n << " d=" << d << "\n";
                }
                double t = solve_jss_lp(n, qks, co);
                if (t < -1e-6) reg_jss_fail++;
            }
        }
    }
    cout << "RANDOM REGULAR ORIENTED (n=7..13, d=2..4): tested=" << reg_tested
         << " single_qk_fail=" << reg_sqk_fail << " jss_fail=" << reg_jss_fail << "\n";
    return 0;
}
