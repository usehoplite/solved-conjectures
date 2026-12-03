#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>
#include <sstream>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    uint64_t out[64], in[64], adj[64], reach2[64], in2[64], all_mask;
    void init(int n_) {
        n = n_;
        all_mask = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
        for (int i = 0; i < n; ++i) out[i] = in[i] = adj[i] = 0;
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v); in[v] |= (1ULL << u);
        adj[u] |= (1ULL << v); adj[v] |= (1ULL << u);
    }
    void precompute() {
        for (int i = 0; i < n; ++i) {
            uint64_t r = (1ULL << i) | out[i];
            uint64_t m = out[i];
            while (m) { int u = __builtin_ctzll(m); m &= m - 1; r |= out[u]; }
            reach2[i] = r;
        }
        for (int i = 0; i < n; ++i) in2[i] = 0;
        for (int i = 0; i < n; ++i) {
            uint64_t m = reach2[i];
            while (m) { int v = __builtin_ctzll(m); m &= m - 1; in2[v] |= (1ULL << i); }
        }
    }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
};

struct QKEnumerator {
    const Digraph& D;
    vector<uint64_t> qks;
    vector<uint64_t> open_out;
    unordered_set<uint64_t> seen_pair;
    size_t limit;
    QKEnumerator(const Digraph& d, size_t lim = 200000) : D(d), limit(lim) {}
    void extend_max_indep(uint64_t Q, uint64_t outQ, uint64_t P, uint64_t X) {
        if (qks.size() >= limit) return;
        if (P == 0 && X == 0) {
            uint64_t h = Q * 1000003ULL ^ (outQ * 1000000007ULL);
            if (seen_pair.insert(h).second) {
                qks.push_back(Q);
                open_out.push_back(outQ);
            }
            return;
        }
        if (P == 0) return;
        uint64_t PX = P | X;
        int pivot = -1, best_cnt = -1;
        uint64_t tmp = PX;
        while (tmp) {
            int u = __builtin_ctzll(tmp); tmp &= tmp - 1;
            int cnt = __builtin_popcountll(P & ~D.adj[u] & ~(1ULL << u));
            if (cnt > best_cnt) { best_cnt = cnt; pivot = u; }
        }
        uint64_t cands = P & (D.adj[pivot] | (1ULL << pivot));
        while (cands) {
            int v = __builtin_ctzll(cands); cands &= cands - 1;
            uint64_t vbit = 1ULL << v;
            uint64_t na = ~D.adj[v] & ~vbit;
            extend_max_indep(Q | vbit, outQ | D.out[v], P & na, X & na);
            P &= ~vbit; X |= vbit;
            if (qks.size() >= limit) return;
        }
    }
    void dfs(uint64_t Q, uint64_t outQ, uint64_t cov2, uint64_t P, uint64_t X) {
        if (qks.size() >= limit) return;
        if (cov2 == D.all_mask) { extend_max_indep(Q, outQ, P, X); return; }
        uint64_t rem = D.all_mask & ~cov2;
        int best_deg = 1000;
        uint64_t best_cands = 0;
        while (rem) {
            int v = __builtin_ctzll(rem); rem &= rem - 1;
            uint64_t cands = P & D.in2[v];
            if (cands == 0) return;
            int deg = __builtin_popcountll(cands);
            if (deg < best_deg) { best_deg = deg; best_cands = cands; if (deg == 1) break; }
        }
        uint64_t c = best_cands;
        while (c) {
            int u = __builtin_ctzll(c); c &= c - 1;
            uint64_t ubit = 1ULL << u;
            uint64_t na = ~D.adj[u] & ~ubit;
            dfs(Q | ubit, outQ | D.out[u], cov2 | D.reach2[u], P & na, X & na);
            P &= ~ubit; X |= ubit;
            if (qks.size() >= limit) return;
        }
    }
    void run() {
        uint64_t Q0 = 0, out0 = 0, cov2 = 0, P0 = D.all_mask;
        for (int v = 0; v < D.n; ++v) {
            if (D.in[v] == 0) {
                uint64_t b = 1ULL << v;
                Q0 |= b; out0 |= D.out[v]; cov2 |= D.reach2[v];
                P0 &= (~D.adj[v] & ~b);
            }
        }
        dfs(Q0, out0, cov2, P0, 0);
    }
};

double solve_alpha(const Digraph& D, double alpha, vector<double>* out_f = nullptr) {
    QKEnumerator en(D, 150000);
    en.run();
    int n = D.n, m = (int)en.qks.size();
    if (m == 0) return -1.0;

    vector<int> basis(n);
    vector<vector<double>> Binv(n, vector<double>(n, 0.0));
    vector<double> xB(n, 1.0);
    for (int i = 0; i < n; ++i) { basis[i] = m + n + i; Binv[i][i] = 1.0; }

    auto col_cost = [&](int col, int phase) -> double {
        if (phase == 1) return (col >= m + n) ? 1.0 : 0.0;
        return (col < m) ? 1.0 : 0.0;
    };
    auto col_dot = [&](int j, const vector<double>& vec) -> double {
        double s = 0.0;
        uint64_t qm = en.qks[j];
        while (qm) { int r = __builtin_ctzll(qm); qm &= qm - 1; s += alpha * vec[r]; }
        uint64_t om = en.open_out[j];
        while (om) { int r = __builtin_ctzll(om); om &= om - 1; s += vec[r]; }
        return s;
    };
    auto solve_phase = [&](int phase) -> bool {
        const double EPS = 1e-10;
        vector<double> pi(n), d(n);
        for (int iter = 0; iter < 20000; ++iter) {
            for (int j = 0; j < n; ++j) {
                double s = 0.0;
                for (int i = 0; i < n; ++i) s += col_cost(basis[i], phase) * Binv[i][j];
                pi[j] = s;
            }
            int enter = -1; double best_rc = -EPS;
            bool bland = (iter > 250);
            for (int j = 0; j < m; ++j) {
                double rc = col_cost(j, phase) - col_dot(j, pi);
                if (rc < -EPS) {
                    if (bland) { enter = j; break; }
                    if (rc < best_rc) { best_rc = rc; enter = j; }
                }
            }
            if (enter == -1 || !bland) {
                for (int i = 0; i < n; ++i) {
                    if (pi[i] < -EPS) {
                        if (bland) { enter = m + i; break; }
                        if (pi[i] < best_rc) { best_rc = pi[i]; enter = m + i; }
                    }
                }
            }
            if (enter == -1) return true;
            for (int i = 0; i < n; ++i) {
                if (enter < m) d[i] = col_dot(enter, Binv[i]);
                else d[i] = -Binv[i][enter - m];
            }
            int leave = -1; double min_ratio = 1e300;
            for (int i = 0; i < n; ++i) {
                if (d[i] > EPS) {
                    double ratio = xB[i] / d[i];
                    if (ratio < min_ratio - 1e-12 || (fabs(ratio - min_ratio) <= 1e-12 && (leave == -1 || basis[i] < basis[leave]))) {
                        min_ratio = ratio; leave = i;
                    }
                }
            }
            if (leave == -1) return false;
            double inv_piv = 1.0 / d[leave];
            for (int j = 0; j < n; ++j) Binv[leave][j] *= inv_piv;
            xB[leave] *= inv_piv;
            for (int i = 0; i < n; ++i) {
                if (i == leave) continue;
                double fac = d[i];
                if (fabs(fac) < 1e-15) continue;
                for (int j = 0; j < n; ++j) Binv[i][j] -= fac * Binv[leave][j];
                xB[i] -= fac * xB[leave];
                if (xB[i] < 0 && xB[i] > -1e-12) xB[i] = 0.0;
            }
            basis[leave] = enter;
        }
        return false;
    };

    if (!solve_phase(1)) return 2.0;
    for (int i = 0; i < n; ++i) {
        if (basis[i] >= m + n) {
            int enter = -1; double best_d = 0.0;
            for (int j = 0; j < m + n; ++j) {
                bool in_b = false; for (int k = 0; k < n; ++k) if (basis[k] == j) { in_b = true; break; }
                if (in_b) continue;
                double s = (j < m) ? col_dot(j, Binv[i]) : -Binv[i][j - m];
                if (fabs(s) > fabs(best_d)) { best_d = s; enter = j; }
            }
            if (enter != -1 && fabs(best_d) > 1e-9) {
                vector<double> d(n, 0.0);
                for (int r = 0; r < n; ++r) d[r] = (enter < m) ? col_dot(enter, Binv[r]) : -Binv[r][enter - m];
                double inv_piv = 1.0 / d[i];
                for (int j = 0; j < n; ++j) Binv[i][j] *= inv_piv;
                xB[i] *= inv_piv;
                for (int r = 0; r < n; ++r) {
                    if (r == i) continue;
                    double fac = d[r];
                    for (int j = 0; j < n; ++j) Binv[r][j] -= fac * Binv[i][j];
                    xB[r] -= fac * xB[i];
                }
                basis[i] = enter;
            }
        }
    }
    if (!solve_phase(2)) return 2.0;
    double obj = 0.0;
    for (int i = 0; i < n; ++i) if (basis[i] < m) obj += xB[i];
    if (out_f) {
        out_f->assign(n, 0.0);
        double spi = 0.0;
        for (int j = 0; j < n; ++j) {
            double s = 0.0;
            for (int i = 0; i < n; ++i) s += col_cost(basis[i], 2) * Binv[i][j];
            (*out_f)[j] = max(0.0, s);
            spi += (*out_f)[j];
        }
        if (spi > 0) for (int j = 0; j < n; ++j) (*out_f)[j] /= spi;
    }
    return 1.0 / obj;
}

int main(int argc, char** argv) {
    string mode = argv[1];
    if (mode == "--orient-sa") {
        double alpha = atof(argv[2]);
        int steps = atoi(argv[3]);
        uint64_t seed = strtoull(argv[4], nullptr, 10);
        int n, m;
        cin >> n >> m;
        vector<pair<int,int>> edges(m);
        for (int i = 0; i < m; ++i) cin >> edges[i].first >> edges[i].second;
        auto rng = [&]() -> uint64_t { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; return seed; };
        auto rdbl = [&]() -> double { return (rng() >> 11) * (1.0 / 9007199254740992.0); };

        vector<int> dir(m);
        for (int i = 0; i < m; ++i) dir[i] = rng() & 1;
        auto build = [&](const vector<int>& d) {
            Digraph D; D.init(n);
            for (int i = 0; i < m; ++i) {
                if (d[i] == 0) D.add_arc(edges[i].first, edges[i].second);
                else D.add_arc(edges[i].second, edges[i].first);
            }
            D.precompute();
            return D;
        };
        Digraph curD = build(dir);
        double cur_val = solve_alpha(curD, alpha);
        double best_val = cur_val;
        vector<int> best_dir = dir;
        double best_sf_val = curD.is_source_free() ? cur_val : 2.0;

        for (int step = 0; step < steps; ++step) {
            int idx = rng() % m;
            dir[idx] ^= 1;
            Digraph nxtD = build(dir);
            double val = solve_alpha(nxtD, alpha);
            double T = 0.03 * pow(0.002, (double)step / steps);
            if (val <= cur_val || rdbl() < exp(-(val - cur_val) / T)) {
                cur_val = val;
                if (cur_val < best_val - 1e-12) { best_val = cur_val; best_dir = dir; }
                if (nxtD.is_source_free() && cur_val < best_sf_val - 1e-12) best_sf_val = cur_val;
            } else {
                dir[idx] ^= 1;
            }
        }
        Digraph bD = build(best_dir);
        vector<double> f;
        double bv = solve_alpha(bD, alpha, &f);
        int supp = 0; for (double x : f) if (x > 1e-5) supp++;
        printf("ORIENT_SA n=%d m=%d alpha=%.2f best_val=%.10f best_sf_val=%.10f supp(f)=%d sf=%d\n",
               n, m, alpha, bv, best_sf_val, supp, bD.is_source_free() ? 1 : 0);
        return 0;
    }

    if (mode == "--exhaustive-sharp-sf") {
        int n = atoi(argv[2]);
        vector<pair<int,int>> pairs;
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                pairs.push_back({u, v});
        int E = (int)pairs.size();
        uint64_t total = 1; for (int i = 0; i < E; ++i) total *= 3;
        double min_all = 2.0, min_nt = 2.0;
        int cnt_half_nt = 0;
        uint64_t best_nt = 0;
        for (uint64_t code = 0; code < total; ++code) {
            Digraph D; D.init(n);
            uint64_t c = code; int ec = 0;
            for (int i = 0; i < E; ++i) {
                int s = c % 3; c /= 3;
                if (s == 1) { D.add_arc(pairs[i].first, pairs[i].second); ec++; }
                else if (s == 2) { D.add_arc(pairs[i].second, pairs[i].first); ec++; }
            }
            if (!D.is_source_free()) continue;
            D.precompute();
            double v = solve_alpha(D, 0.5);
            if (v < min_all - 1e-9) min_all = v;
            if (ec < E) {
                if (v < min_nt - 1e-9) { min_nt = v; best_nt = code; cnt_half_nt = 1; }
                else if (fabs(v - min_nt) <= 1e-9) cnt_half_nt++;
            }
        }
        printf("EXHAUSTIVE_SHARP_SF n=%d min_all=%.10f min_nontourn=%.10f cnt_min_nt=%d arcs=",
               n, min_all, min_nt, cnt_half_nt);
        uint64_t c = best_nt;
        for (int i = 0; i < E; ++i) {
            int s = c % 3; c /= 3;
            if (s == 1) printf("%d->%d,", pairs[i].first, pairs[i].second);
            else if (s == 2) printf("%d->%d,", pairs[i].second, pairs[i].first);
        }
        printf("\n");
        return 0;
    }
    return 0;
}
