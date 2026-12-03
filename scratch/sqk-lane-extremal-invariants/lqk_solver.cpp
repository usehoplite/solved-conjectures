#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <limits>
#include <numeric>
#include <sstream>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

using namespace std;

// Fast exact solver for val_LQK(D) = max_{mu in Delta(Q(D))} min_v Pr[v in N^+[Q]]
// = 1 / min { 1^T y : A y >= 1, y >= 0 }
// where A_{v, j} = 1 iff v in N^+[Q_j].
// Uses bitmask maximal-QK enumeration + revised simplex with Bland's rule.

struct Digraph {
    int n;
    uint64_t out[64];
    uint64_t in[64];
    uint64_t adj[64];
    uint64_t reach2[64];   // vertices reachable from v in <= 2 steps
    uint64_t in2[64];      // vertices that can reach v in <= 2 steps
    uint64_t all_mask;

    void init(int n_) {
        n = n_;
        all_mask = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
        for (int i = 0; i < n; ++i) {
            out[i] = in[i] = adj[i] = 0;
        }
    }

    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
        adj[u] |= (1ULL << v);
        adj[v] |= (1ULL << u);
    }

    void precompute() {
        for (int i = 0; i < n; ++i) {
            uint64_t r = (1ULL << i) | out[i];
            uint64_t m = out[i];
            while (m) {
                int u = __builtin_ctzll(m);
                m &= m - 1;
                r |= out[u];
            }
            reach2[i] = r;
        }
        for (int i = 0; i < n; ++i) in2[i] = 0;
        for (int i = 0; i < n; ++i) {
            uint64_t m = reach2[i];
            while (m) {
                int v = __builtin_ctzll(m);
                m &= m - 1;
                in2[v] |= (1ULL << i);
            }
        }
    }
};

struct QKEnumerator {
    const Digraph& D;
    vector<uint64_t> qks;
    vector<uint64_t> covs; // N^+[Q] for each QK
    unordered_set<uint64_t> seen_covs;
    bool only_unique_cov;
    size_t limit;

    QKEnumerator(const Digraph& d, bool unique_cov = true, size_t lim = 500000)
        : D(d), only_unique_cov(unique_cov), limit(lim) {}

    // Bron-Kerbosch to extend an already-covering Q to maximal independent sets
    void extend_max_indep(uint64_t Q, uint64_t cov1, uint64_t P, uint64_t X) {
        if (qks.size() >= limit) return;
        if (P == 0 && X == 0) {
            if (!only_unique_cov || seen_covs.insert(cov1).second) {
                qks.push_back(Q);
                covs.push_back(cov1);
            }
            return;
        }
        if (P == 0) return;
        uint64_t PX = P | X;
        int pivot = -1;
        int best_cnt = -1;
        uint64_t tmp = PX;
        while (tmp) {
            int u = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            int cnt = __builtin_popcountll(P & ~D.adj[u] & ~(1ULL << u));
            if (cnt > best_cnt) {
                best_cnt = cnt;
                pivot = u;
            }
        }
        uint64_t cands = P & (D.adj[pivot] | (1ULL << pivot));
        while (cands) {
            int v = __builtin_ctzll(cands);
            cands &= cands - 1;
            uint64_t vbit = 1ULL << v;
            uint64_t non_adj = ~D.adj[v] & ~vbit;
            extend_max_indep(Q | vbit, cov1 | vbit | D.out[v], P & non_adj, X & non_adj);
            P &= ~vbit;
            X |= vbit;
            if (qks.size() >= limit) return;
        }
    }

    // MRV backtracking until reach2(Q) == all_mask, then extend to maximal IS
    void dfs(uint64_t Q, uint64_t cov1, uint64_t cov2, uint64_t P, uint64_t X) {
        if (qks.size() >= limit) return;
        if (cov2 == D.all_mask) {
            extend_max_indep(Q, cov1, P, X);
            return;
        }
        uint64_t rem = D.all_mask & ~cov2;
        int best_deg = 1000;
        uint64_t best_cands = 0;
        uint64_t rtmp = rem;
        while (rtmp) {
            int v = __builtin_ctzll(rtmp);
            rtmp &= rtmp - 1;
            uint64_t cands = P & D.in2[v];
            if (cands == 0) return;
            int deg = __builtin_popcountll(cands);
            if (deg < best_deg) {
                best_deg = deg;
                best_cands = cands;
                if (deg == 1) break;
            }
        }
        uint64_t c = best_cands;
        while (c) {
            int u = __builtin_ctzll(c);
            c &= c - 1;
            uint64_t ubit = 1ULL << u;
            uint64_t non_adj = ~D.adj[u] & ~ubit;
            dfs(Q | ubit, cov1 | ubit | D.out[u], cov2 | D.reach2[u],
                P & non_adj, X & non_adj);
            P &= ~ubit;
            X |= ubit;
            if (qks.size() >= limit) return;
        }
    }

    void run() {
        qks.clear();
        covs.clear();
        seen_covs.clear();
        uint64_t Q0 = 0, cov1 = 0, cov2 = 0;
        uint64_t P0 = D.all_mask;
        for (int v = 0; v < D.n; ++v) {
            if (D.in[v] == 0) {
                uint64_t vbit = 1ULL << v;
                Q0 |= vbit;
                cov1 |= vbit | D.out[v];
                cov2 |= D.reach2[v];
                P0 &= (~D.adj[v] & ~vbit);
            }
        }
        dfs(Q0, cov1, cov2, P0, 0);
    }
};

void filter_maximal_covs(vector<uint64_t>& qks, vector<uint64_t>& covs) {
    int m = (int)covs.size();
    vector<int> idx(m);
    iota(idx.begin(), idx.end(), 0);
    sort(idx.begin(), idx.end(), [&](int a, int b) {
        int pa = __builtin_popcountll(covs[a]);
        int pb = __builtin_popcountll(covs[b]);
        if (pa != pb) return pa > pb;
        return covs[a] > covs[b];
    });
    vector<uint64_t> nq, nc;
    nq.reserve(m);
    nc.reserve(m);
    for (int id : idx) {
        uint64_t c = covs[id];
        bool dominated = false;
        for (uint64_t ec : nc) {
            if ((c & ec) == c) {
                dominated = true;
                break;
            }
        }
        if (!dominated) {
            nq.push_back(qks[id]);
            nc.push_back(c);
        }
    }
    qks.swap(nq);
    covs.swap(nc);
}

struct LPResult {
    double val;
    double obj;
    vector<double> f;
    vector<pair<uint64_t, double>> mu;
    double primal_err;
    double dual_err;
    bool ok;
};

struct RevisedSimplex {
    int n;
    int m;
    const vector<uint64_t>& covs;
    int total_cols;
    vector<int> basis;
    vector<vector<double>> Binv;
    vector<double> xB;

    RevisedSimplex(int n_, const vector<uint64_t>& covs_)
        : n(n_), m((int)covs_.size()), covs(covs_) {
        total_cols = m + 2 * n;
        basis.resize(n);
        Binv.assign(n, vector<double>(n, 0.0));
        xB.assign(n, 1.0);
        for (int i = 0; i < n; ++i) {
            basis[i] = m + n + i;
            Binv[i][i] = 1.0;
        }
    }

    inline double col_cost(int col, int phase) const {
        if (phase == 1) return (col >= m + n) ? 1.0 : 0.0;
        if (col < m) return 1.0;
        return 0.0;
    }

    bool solve_phase(int phase) {
        const double EPS = 1e-10;
        const int MAX_ITER = 20000;
        vector<double> pi(n), d(n);
        int iter = 0;
        int bland_threshold = 200;

        while (iter++ < MAX_ITER) {
            for (int j = 0; j < n; ++j) {
                double s = 0.0;
                for (int i = 0; i < n; ++i) {
                    s += col_cost(basis[i], phase) * Binv[i][j];
                }
                pi[j] = s;
            }

            int enter = -1;
            double best_rc = -EPS;
            bool use_bland = (iter > bland_threshold);

            for (int j = 0; j < m; ++j) {
                uint64_t mask = covs[j];
                double dot = 0.0;
                while (mask) {
                    int r = __builtin_ctzll(mask);
                    mask &= mask - 1;
                    dot += pi[r];
                }
                double rc = col_cost(j, phase) - dot;
                if (rc < -EPS) {
                    if (use_bland) {
                        enter = j;
                        break;
                    }
                    if (rc < best_rc) {
                        best_rc = rc;
                        enter = j;
                    }
                }
            }
            if (enter == -1 || !use_bland) {
                for (int i = 0; i < n; ++i) {
                    int j = m + i;
                    double rc = pi[i];
                    if (rc < -EPS) {
                        if (use_bland) {
                            enter = j;
                            break;
                        }
                        if (rc < best_rc) {
                            best_rc = rc;
                            enter = j;
                        }
                    }
                }
            }
            if (enter == -1) return true;

            for (int i = 0; i < n; ++i) {
                double s = 0.0;
                if (enter < m) {
                    uint64_t mask = covs[enter];
                    while (mask) {
                        int r = __builtin_ctzll(mask);
                        mask &= mask - 1;
                        s += Binv[i][r];
                    }
                } else if (enter < m + n) {
                    s = -Binv[i][enter - m];
                } else {
                    s = Binv[i][enter - m - n];
                }
                d[i] = s;
            }

            int leave = -1;
            double min_ratio = numeric_limits<double>::infinity();
            for (int i = 0; i < n; ++i) {
                if (d[i] > EPS) {
                    double ratio = xB[i] / d[i];
                    if (ratio < min_ratio - 1e-12 ||
                        (fabs(ratio - min_ratio) <= 1e-12 &&
                         (leave == -1 || basis[i] < basis[leave]))) {
                        min_ratio = ratio;
                        leave = i;
                    }
                }
            }
            if (leave == -1) return false;

            double piv = d[leave];
            double inv_piv = 1.0 / piv;
            for (int j = 0; j < n; ++j) Binv[leave][j] *= inv_piv;
            xB[leave] *= inv_piv;
            for (int i = 0; i < n; ++i) {
                if (i == leave) continue;
                double factor = d[i];
                if (fabs(factor) < 1e-15) continue;
                for (int j = 0; j < n; ++j) {
                    Binv[i][j] -= factor * Binv[leave][j];
                }
                xB[i] -= factor * xB[leave];
                if (xB[i] < 0 && xB[i] > -1e-12) xB[i] = 0.0;
            }
            basis[leave] = enter;
        }
        return false;
    }

    void remove_artificials() {
        const double EPS = 1e-9;
        for (int i = 0; i < n; ++i) {
            if (basis[i] >= m + n) {
                int enter = -1;
                double best_d = 0.0;
                for (int j = 0; j < m + n; ++j) {
                    bool in_b = false;
                    for (int k = 0; k < n; ++k) if (basis[k] == j) { in_b = true; break; }
                    if (in_b) continue;
                    double s = 0.0;
                    if (j < m) {
                        uint64_t mask = covs[j];
                        while (mask) {
                            int r = __builtin_ctzll(mask);
                            mask &= mask - 1;
                            s += Binv[i][r];
                        }
                    } else {
                        s = -Binv[i][j - m];
                    }
                    if (fabs(s) > fabs(best_d)) {
                        best_d = s;
                        enter = j;
                    }
                }
                if (enter != -1 && fabs(best_d) > EPS) {
                    vector<double> d(n, 0.0);
                    for (int r = 0; r < n; ++r) {
                        if (enter < m) {
                            uint64_t mask = covs[enter];
                            while (mask) {
                                int k = __builtin_ctzll(mask);
                                mask &= mask - 1;
                                d[r] += Binv[r][k];
                            }
                        } else {
                            d[r] = -Binv[r][enter - m];
                        }
                    }
                    double inv_piv = 1.0 / d[i];
                    for (int j = 0; j < n; ++j) Binv[i][j] *= inv_piv;
                    xB[i] *= inv_piv;
                    for (int r = 0; r < n; ++r) {
                        if (r == i) continue;
                        double factor = d[r];
                        for (int j = 0; j < n; ++j) Binv[r][j] -= factor * Binv[i][j];
                        xB[r] -= factor * xB[i];
                    }
                    basis[i] = enter;
                }
            }
        }
    }

    LPResult solve(const vector<uint64_t>& qks) {
        LPResult res;
        res.ok = false;
        if (!solve_phase(1)) return res;
        remove_artificials();
        if (!solve_phase(2)) return res;

        double obj = 0.0;
        for (int i = 0; i < n; ++i) {
            if (basis[i] < m) obj += xB[i];
        }
        vector<double> pi(n, 0.0);
        for (int j = 0; j < n; ++j) {
            double s = 0.0;
            for (int i = 0; i < n; ++i) {
                s += col_cost(basis[i], 2) * Binv[i][j];
            }
            pi[j] = max(0.0, s);
        }
        double sum_pi = accumulate(pi.begin(), pi.end(), 0.0);

        res.obj = obj;
        res.val = 1.0 / obj;
        res.f.resize(n);
        for (int i = 0; i < n; ++i) res.f[i] = (sum_pi > 0) ? (pi[i] / sum_pi) : 0.0;
        for (int i = 0; i < n; ++i) {
            if (basis[i] < m && xB[i] > 1e-12) {
                res.mu.push_back({qks[basis[i]], xB[i] / obj});
            }
        }

        vector<double> Ay(n, 0.0);
        for (int i = 0; i < n; ++i) {
            if (basis[i] < m) {
                uint64_t mask = covs[basis[i]];
                while (mask) {
                    int r = __builtin_ctzll(mask);
                    mask &= mask - 1;
                    Ay[r] += xB[i];
                }
            }
        }
        double p_err = 0.0;
        for (int r = 0; r < n; ++r) p_err = max(p_err, max(0.0, 1.0 - Ay[r]));
        double d_err = 0.0;
        for (int j = 0; j < m; ++j) {
            uint64_t mask = covs[j];
            double dot = 0.0;
            while (mask) {
                int r = __builtin_ctzll(mask);
                mask &= mask - 1;
                dot += pi[r];
            }
            d_err = max(d_err, max(0.0, dot - 1.0));
        }
        d_err = max(d_err, fabs(obj - sum_pi));
        res.primal_err = p_err;
        res.dual_err = d_err;
        res.ok = (p_err < 1e-7 && d_err < 1e-7);
        return res;
    }
};

LPResult solve_digraph(const Digraph& D, int& num_qks, int& num_max_covs) {
    QKEnumerator en(D, true, 500000);
    en.run();
    num_qks = (int)en.qks.size();
    filter_maximal_covs(en.qks, en.covs);
    num_max_covs = (int)en.covs.size();
    if (!en.covs.empty() && en.covs[0] == D.all_mask) {
        LPResult r;
        r.val = 1.0;
        r.obj = 1.0;
        r.f.assign(D.n, 1.0 / D.n);
        r.mu.push_back({en.qks[0], 1.0});
        r.primal_err = r.dual_err = 0.0;
        r.ok = true;
        return r;
    }
    RevisedSimplex lp(D.n, en.covs);
    return lp.solve(en.qks);
}

int main(int argc, char** argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);

    if (argc < 2) {
        cerr << "Usage: lqk_solver --stdin | --exhaustive-oriented n | --exhaustive-digraphs n | --sa n steps seed oriented_only [min_girth]\n";
        return 1;
    }
    string mode = argv[1];

    if (mode == "--stdin") {
        string line;
        while (getline(cin, line)) {
            if (line.empty()) continue;
            istringstream iss(line);
            int n, m;
            if (!(iss >> n >> m)) continue;
            Digraph D;
            D.init(n);
            for (int i = 0; i < m; ++i) {
                int u, v;
                iss >> u >> v;
                D.add_arc(u, v);
            }
            D.precompute();
            int nq = 0, nmc = 0;
            LPResult r = solve_digraph(D, nq, nmc);
            printf("%.12f %.12f %d %d %d", r.val, r.obj, nq, nmc, r.ok ? 1 : 0);
            for (int i = 0; i < n; ++i) printf(" %.8f", r.f[i]);
            printf(" | %zu", r.mu.size());
            for (auto& kv : r.mu) printf(" %llu %.8f", (unsigned long long)kv.first, kv.second);
            printf("\n");
            fflush(stdout);
        }
        return 0;
    }

    if (mode == "--exhaustive-digraphs") {
        int n = atoi(argv[2]);
        int pairs = n * (n - 1);
        uint64_t total = 1ULL << pairs;
        double min_val = 2.0;
        uint64_t best_mask = 0;
        int min_count = 0;
        vector<pair<int,int>> arcs;
        for (int u = 0; u < n; ++u)
            for (int v = 0; v < n; ++v)
                if (u != v) arcs.push_back({u, v});
        for (uint64_t mask = 0; mask < total; ++mask) {
            Digraph D;
            D.init(n);
            for (int i = 0; i < pairs; ++i)
                if ((mask >> i) & 1ULL) D.add_arc(arcs[i].first, arcs[i].second);
            D.precompute();
            int nq, nmc;
            LPResult r = solve_digraph(D, nq, nmc);
            if (!r.ok) {
                cerr << "LP FAILED on mask " << mask << "\n";
                return 2;
            }
            if (r.val < min_val - 1e-9) {
                min_val = r.val;
                best_mask = mask;
                min_count = 1;
            } else if (fabs(r.val - min_val) <= 1e-9) {
                min_count++;
            }
        }
        printf("EXHAUSTIVE_DIGRAPHS n=%d total=%llu min_val=%.12f min_count=%d best_arcs=",
               n, (unsigned long long)total, min_val, min_count);
        for (int i = 0; i < pairs; ++i)
            if ((best_mask >> i) & 1ULL) printf("%d->%d,", arcs[i].first, arcs[i].second);
        printf("\n");
        return 0;
    }

    if (mode == "--exhaustive-oriented") {
        int n = atoi(argv[2]);
        vector<pair<int,int>> pairs;
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                pairs.push_back({u, v});
        int E = (int)pairs.size();
        uint64_t total = 1;
        for (int i = 0; i < E; ++i) total *= 3;
        double min_val = 2.0;
        uint64_t best_code = 0;
        int min_count = 0;
        double min_val_nontourn = 2.0;
        uint64_t best_nontourn = 0;
        for (uint64_t code = 0; code < total; ++code) {
            Digraph D;
            D.init(n);
            uint64_t c = code;
            int edge_cnt = 0;
            for (int i = 0; i < E; ++i) {
                int s = c % 3;
                c /= 3;
                if (s == 1) { D.add_arc(pairs[i].first, pairs[i].second); edge_cnt++; }
                else if (s == 2) { D.add_arc(pairs[i].second, pairs[i].first); edge_cnt++; }
            }
            D.precompute();
            int nq, nmc;
            LPResult r = solve_digraph(D, nq, nmc);
            if (!r.ok) {
                cerr << "LP FAILED on code " << code << "\n";
                return 2;
            }
            if (r.val < min_val - 1e-9) {
                min_val = r.val;
                best_code = code;
                min_count = 1;
            } else if (fabs(r.val - min_val) <= 1e-9) {
                min_count++;
            }
            if (edge_cnt < E && r.val < min_val_nontourn - 1e-9) {
                min_val_nontourn = r.val;
                best_nontourn = code;
            }
        }
        auto print_code = [&](uint64_t code) {
            uint64_t c = code;
            for (int i = 0; i < E; ++i) {
                int s = c % 3; c /= 3;
                if (s == 1) printf("%d->%d,", pairs[i].first, pairs[i].second);
                else if (s == 2) printf("%d->%d,", pairs[i].second, pairs[i].first);
            }
        };
        printf("EXHAUSTIVE_ORIENTED n=%d total=%llu min_val=%.12f min_count=%d best_arcs=",
               n, (unsigned long long)total, min_val, min_count);
        print_code(best_code);
        printf(" min_nontourn=%.12f nontourn_arcs=", min_val_nontourn);
        print_code(best_nontourn);
        printf("\n");
        return 0;
    }

    if (mode == "--sa") {
        int n = atoi(argv[2]);
        int steps = atoi(argv[3]);
        uint64_t seed = strtoull(argv[4], nullptr, 10);
        int oriented_only = atoi(argv[5]);
        int min_girth = (argc >= 7) ? atoi(argv[6]) : 0;

        auto rng = [&]() -> uint64_t {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            return seed;
        };
        auto rand_dbl = [&]() -> double {
            return (rng() >> 11) * (1.0 / 9007199254740992.0);
        };

        auto check_girth = [&](const Digraph& D) -> bool {
            if (min_girth <= 2) return true;
            for (int u = 0; u < n; ++u)
                if (D.out[u] & D.in[u]) return false;
            if (min_girth <= 3) return true;
            for (int u = 0; u < n; ++u) {
                uint64_t m = D.out[u];
                while (m) {
                    int v = __builtin_ctzll(m);
                    m &= m - 1;
                    if (D.out[v] & D.in[u]) return false;
                }
            }
            if (min_girth <= 4) return true;
            for (int u = 0; u < n; ++u) {
                uint64_t r2 = 0;
                uint64_t m = D.out[u];
                while (m) {
                    int v = __builtin_ctzll(m);
                    m &= m - 1;
                    r2 |= D.out[v];
                }
                while (r2) {
                    int w = __builtin_ctzll(r2);
                    r2 &= r2 - 1;
                    if (D.out[w] & D.in[u]) return false;
                }
            }
            return true;
        };

        Digraph cur;
        cur.init(n);
        if (min_girth >= 4) {
            for (int i = 0; i < n; ++i) cur.add_arc(i, (i + 1) % n);
        } else if (oriented_only) {
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v) {
                    int r = rng() % 3;
                    if (r == 1) cur.add_arc(u, v);
                    else if (r == 2) cur.add_arc(v, u);
                }
        } else {
            for (int u = 0; u < n; ++u)
                for (int v = 0; v < n; ++v)
                    if (u != v && (rng() % 3 == 0)) cur.add_arc(u, v);
        }
        cur.precompute();
        int nq, nmc;
        LPResult cur_res = solve_digraph(cur, nq, nmc);
        double cur_val = cur_res.val;
        double best_val = cur_val;
        Digraph best_D = cur;
        LPResult best_res = cur_res;

        for (int step = 0; step < steps; ++step) {
            Digraph nxt = cur;
            int u = rng() % n;
            int v = rng() % (n - 1);
            if (v >= u) v++;
            if (oriented_only) {
                bool uv = (nxt.out[u] >> v) & 1ULL;
                bool vu = (nxt.out[v] >> u) & 1ULL;
                int cur_s = uv ? 1 : (vu ? 2 : 0);
                int new_s = (cur_s + 1 + (rng() % 2)) % 3;
                nxt.out[u] &= ~(1ULL << v); nxt.in[v] &= ~(1ULL << u);
                nxt.out[v] &= ~(1ULL << u); nxt.in[u] &= ~(1ULL << v);
                nxt.adj[u] &= ~(1ULL << v); nxt.adj[v] &= ~(1ULL << u);
                if (new_s == 1) nxt.add_arc(u, v);
                else if (new_s == 2) nxt.add_arc(v, u);
            } else {
                if ((nxt.out[u] >> v) & 1ULL) {
                    nxt.out[u] &= ~(1ULL << v);
                    nxt.in[v] &= ~(1ULL << u);
                    if (!((nxt.out[v] >> u) & 1ULL)) {
                        nxt.adj[u] &= ~(1ULL << v);
                        nxt.adj[v] &= ~(1ULL << u);
                    }
                } else {
                    nxt.add_arc(u, v);
                }
            }
            if (!check_girth(nxt)) continue;
            nxt.precompute();
            LPResult r = solve_digraph(nxt, nq, nmc);
            if (!r.ok) continue;
            double T = 0.05 * pow(0.002, (double)step / steps);
            double diff = r.val - cur_val;
            if (diff <= 0 || rand_dbl() < exp(-diff / T)) {
                cur = nxt;
                cur_val = r.val;
                cur_res = r;
                if (cur_val < best_val - 1e-12) {
                    best_val = cur_val;
                    best_D = cur;
                    best_res = cur_res;
                }
            }
        }
        int m_arcs = 0;
        for (int u = 0; u < n; ++u) m_arcs += __builtin_popcountll(best_D.out[u]);
        printf("SA n=%d oriented=%d girth>=%d best_val=%.12f arcs=%d |",
               n, oriented_only, min_girth, best_val, m_arcs);
        for (int u = 0; u < n; ++u) {
            uint64_t m = best_D.out[u];
            while (m) {
                int v = __builtin_ctzll(m);
                m &= m - 1;
                printf(" %d->%d", u, v);
            }
        }
        printf(" | f=");
        for (int i = 0; i < n; ++i) printf("%.4f,", best_res.f[i]);
        printf(" | mu_sz=%zu\n", best_res.mu.size());
        return 0;
    }

    return 0;
}
