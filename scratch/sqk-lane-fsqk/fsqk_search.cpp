#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

using namespace std;

// Bitmask-based digraph on n <= 24 vertices.
// out[u] = bitmask of N^+(u), in[u] = bitmask of N^-(u).
struct Digraph {
    int n;
    uint32_t out[24];
    uint32_t in[24];

    Digraph(int n_ = 0) : n(n_) {
        for (int i = 0; i < 24; ++i) out[i] = in[i] = 0;
    }
    inline void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    inline void rem_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    inline bool has_arc(int u, int v) const {
        return (out[u] >> v) & 1u;
    }
    inline bool is_source_free() const {
        for (int v = 0; v < n; ++v) {
            if (in[v] == 0) return false;
        }
        return true;
    }
};

// Enumerate all quasi-kernels of D.
struct QKFinder {
    int n;
    uint32_t all_mask;
    uint32_t reach2[24];
    uint32_t adj[24];
    uint32_t rev_reach2[24];
    vector<uint32_t> qks;
    bool stop_on_disjoint;
    bool found_disjoint;
    uint32_t first_qk;

    void init(const Digraph& D) {
        n = D.n;
        all_mask = (1u << n) - 1u;
        for (int u = 0; u < n; ++u) {
            uint32_t r1 = D.out[u];
            uint32_t r2 = r1 | (1u << u);
            uint32_t tmp = r1;
            while (tmp) {
                int w = __builtin_ctz(tmp);
                r2 |= D.out[w];
                tmp &= tmp - 1;
            }
            reach2[u] = r2;
            adj[u] = (1u << u) | D.out[u] | D.in[u];
        }
        for (int v = 0; v < n; ++v) rev_reach2[v] = 0;
        for (int u = 0; u < n; ++u) {
            uint32_t r = reach2[u];
            while (r) {
                int v = __builtin_ctz(r);
                rev_reach2[v] |= (1u << u);
                r &= r - 1;
            }
        }
        qks.clear();
        stop_on_disjoint = false;
        found_disjoint = false;
        first_qk = 0;
    }

    void dfs(uint32_t cur_q, uint32_t covered, uint32_t avail) {
        if (stop_on_disjoint && found_disjoint) return;
        if (covered == all_mask) {
            if (stop_on_disjoint) {
                if (first_qk == 0) {
                    first_qk = cur_q;
                    qks.push_back(cur_q);
                } else {
                    for (uint32_t prev : qks) {
                        if ((prev & cur_q) == 0) {
                            found_disjoint = true;
                            return;
                        }
                    }
                    qks.push_back(cur_q);
                }
            } else {
                qks.push_back(cur_q);
            }
            return;
        }
        uint32_t uncov = all_mask ^ covered;
        int best_cnt = 100;
        uint32_t best_cands = 0;
        uint32_t tmp = uncov;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            uint32_t cands = avail & rev_reach2[v];
            int cnt = __builtin_popcount(cands);
            if (cnt == 0) return;
            if (cnt < best_cnt) {
                best_cnt = cnt;
                best_cands = cands;
                if (cnt == 1) break;
            }
        }
        uint32_t cur_avail = avail;
        uint32_t c = best_cands;
        while (c) {
            int u = __builtin_ctz(c);
            c &= c - 1;
            cur_avail &= ~(1u << u);
            dfs(cur_q | (1u << u), covered | reach2[u], cur_avail & ~adj[u]);
            if (stop_on_disjoint && found_disjoint) return;
        }
    }

    bool has_disjoint_qks(const Digraph& D) {
        init(D);
        stop_on_disjoint = true;
        dfs(0, 0, all_mask);
        return found_disjoint;
    }

    vector<uint32_t> get_minimal_qks(const Digraph& D) {
        init(D);
        stop_on_disjoint = false;
        dfs(0, 0, all_mask);
        sort(qks.begin(), qks.end(), [](uint32_t a, uint32_t b) {
            int pa = __builtin_popcount(a), pb = __builtin_popcount(b);
            return pa != pb ? pa < pb : a < b;
        });
        vector<uint32_t> minimal;
        for (uint32_t q : qks) {
            bool sup = false;
            for (uint32_t m : minimal) {
                if ((m & q) == m) {
                    sup = true;
                    break;
                }
            }
            if (!sup) minimal.push_back(q);
        }
        return minimal;
    }
};

// Solve: max sum_j y_j s.t. A y <= 1, y >= 0. val_FSQK = 1 / nu*.
struct LPResult {
    double val_fsqk;
    double nu_star;
    vector<double> f;
    vector<pair<uint32_t, double>> mu;
};

LPResult solve_fsqk_lp(int n, const vector<uint32_t>& qks) {
    int m = (int)qks.size();
    int cols = m + n + 1;
    vector<double> T((n + 1) * cols, 0.0);
    auto at = [&](int r, int c) -> double& { return T[r * cols + c]; };

    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < m; ++j) {
            if ((qks[j] >> i) & 1u) at(i, j) = 1.0;
        }
        at(i, m + i) = 1.0;
        at(i, cols - 1) = 1.0;
    }
    for (int j = 0; j < m; ++j) {
        at(n, j) = -1.0;
    }

    vector<int> basis(n);
    for (int i = 0; i < n; ++i) basis[i] = m + i;

    const double EPS = 1e-11;
    int max_iters = 50000;
    for (int iter = 0; iter < max_iters; ++iter) {
        int enter = -1;
        if (iter < 1000) {
            double best = -EPS;
            for (int c = 0; c < m + n; ++c) {
                if (at(n, c) < best) {
                    best = at(n, c);
                    enter = c;
                }
            }
        } else {
            for (int c = 0; c < m + n; ++c) {
                if (at(n, c) < -EPS) {
                    enter = c;
                    break;
                }
            }
        }
        if (enter == -1) break;

        int leave = -1;
        double min_ratio = 1e100;
        for (int r = 0; r < n; ++r) {
            double a = at(r, enter);
            if (a > EPS) {
                double ratio = at(r, cols - 1) / a;
                if (ratio < min_ratio - 1e-12 ||
                    (fabs(ratio - min_ratio) <= 1e-12 && (leave == -1 || basis[r] < basis[leave]))) {
                    min_ratio = ratio;
                    leave = r;
                }
            }
        }
        if (leave == -1) break;

        double piv = at(leave, enter);
        double inv_piv = 1.0 / piv;
        for (int c = 0; c < cols; ++c) at(leave, c) *= inv_piv;
        for (int r = 0; r <= n; ++r) {
            if (r == leave) continue;
            double factor = at(r, enter);
            if (fabs(factor) > 1e-15) {
                for (int c = 0; c < cols; ++c) {
                    at(r, c) -= factor * at(leave, c);
                }
            }
        }
        basis[leave] = enter;
    }

    LPResult res;
    res.nu_star = at(n, cols - 1);
    res.val_fsqk = (res.nu_star > 1e-12) ? (1.0 / res.nu_star) : 1.0;

    res.f.assign(n, 0.0);
    double sum_x = 0.0;
    for (int i = 0; i < n; ++i) {
        double xi = max(0.0, at(n, m + i));
        res.f[i] = xi;
        sum_x += xi;
    }
    if (sum_x > 1e-12) {
        for (int i = 0; i < n; ++i) res.f[i] /= sum_x;
    }

    for (int r = 0; r < n; ++r) {
        if (basis[r] < m) {
            double yv = at(r, cols - 1);
            if (yv > 1e-12) {
                res.mu.push_back({qks[basis[r]], yv / res.nu_star});
            }
        }
    }
    return res;
}

void print_digraph(const Digraph& D) {
    cout << "n=" << D.n << " arcs: ";
    for (int u = 0; u < D.n; ++u) {
        for (int v = 0; v < D.n; ++v) {
            if (D.has_arc(u, v)) cout << u << "->" << v << " ";
        }
    }
    cout << "\n";
}

void report_result(const string& label, const Digraph& D, const LPResult& res, const vector<uint32_t>& qks) {
    cout << "[" << label << "] val_FSQK = " << fixed << setprecision(8) << res.val_fsqk
         << " (nu* = " << res.nu_star << ", |minQ|=" << qks.size() << ")\n";
    print_digraph(D);
    cout << "  f*: ";
    for (int i = 0; i < D.n; ++i) cout << setprecision(5) << res.f[i] << " ";
    cout << "\n  mu*: ";
    for (auto [q, w] : res.mu) {
        cout << setprecision(5) << w << "*{";
        bool first = true;
        for (int i = 0; i < D.n; ++i) {
            if ((q >> i) & 1u) {
                if (!first) cout << ",";
                cout << i;
                first = false;
            }
        }
        cout << "} ";
    }
    cout << "\n";
}

void test_exhaustive_digraphs(int n) {
    auto t0 = chrono::steady_clock::now();
    uint64_t sf_count = 0;
    uint64_t no_disjoint_count = 0;
    uint64_t violations = 0;
    double max_val = 0.0;
    Digraph best_D(n);
    LPResult best_res;
    vector<uint32_t> best_qks;
    QKFinder finder;

    int lim = (1 << (n - 1)) - 1;
    vector<vector<uint32_t>> in_masks(n, vector<uint32_t>(lim + 1, 0));
    for (int v = 0; v < n; ++v) {
        for (int m = 1; m <= lim; ++m) {
            uint32_t real_m = 0;
            int bit = 0;
            for (int u = 0; u < n; ++u) {
                if (u == v) continue;
                if ((m >> bit) & 1) real_m |= (1u << u);
                bit++;
            }
            in_masks[v][m] = real_m;
        }
    }

    vector<int> idx(n, 1);
    while (true) {
        Digraph D(n);
        for (int v = 0; v < n; ++v) {
            uint32_t im = in_masks[v][idx[v]];
            D.in[v] = im;
            uint32_t tmp = im;
            while (tmp) {
                int u = __builtin_ctz(tmp);
                D.out[u] |= (1u << v);
                tmp &= tmp - 1;
            }
        }
        sf_count++;

        if (!finder.has_disjoint_qks(D)) {
            no_disjoint_count++;
            auto qks = finder.get_minimal_qks(D);
            auto res = solve_fsqk_lp(n, qks);
            if (res.val_fsqk > max_val + 1e-9) {
                max_val = res.val_fsqk;
                best_D = D;
                best_res = res;
                best_qks = qks;
            }
            if (res.val_fsqk > 0.5 + 1e-7) {
                violations++;
                if (violations <= 3) {
                    report_result("VIOLATION n=" + to_string(n), D, res, qks);
                }
            }
        }

        int pos = 0;
        while (pos < n) {
            idx[pos]++;
            if (idx[pos] <= lim) break;
            idx[pos] = 1;
            pos++;
        }
        if (pos == n) break;
    }

    auto t1 = chrono::steady_clock::now();
    double sec = chrono::duration<double>(t1 - t0).count();
    cout << "=== Exhaustive source-free digraphs n=" << n << " ===\n";
    cout << "  source-free: " << sf_count << ", no-disjoint-QK: " << no_disjoint_count
         << ", violations (>0.5): " << violations
         << ", max_val (among no-disjoint): " << fixed << setprecision(8) << max_val
         << " (" << setprecision(2) << sec << "s)\n";
    if (no_disjoint_count > 0) {
        report_result("BEST no-disjoint digraph n=" + to_string(n), best_D, best_res, best_qks);
    }
}

void test_exhaustive_oriented(int n) {
    auto t0 = chrono::steady_clock::now();
    vector<pair<int, int>> pairs;
    for (int u = 0; u < n; ++u)
        for (int v = u + 1; v < n; ++v)
            pairs.push_back({u, v});
    int P = (int)pairs.size();

    uint64_t sf_count = 0;
    uint64_t no_disjoint_count = 0;
    uint64_t violations = 0;
    double max_val = 0.0;
    Digraph best_D(n);
    LPResult best_res;
    vector<uint32_t> best_qks;
    QKFinder finder;

    vector<int> rem_deg(n, n - 1);
    Digraph D(n);

    auto rec = [&](auto&& self, int p_idx) -> void {
        if (p_idx == P) {
            sf_count++;
            if (!finder.has_disjoint_qks(D)) {
                no_disjoint_count++;
                auto qks = finder.get_minimal_qks(D);
                auto res = solve_fsqk_lp(n, qks);
                if (res.val_fsqk > max_val + 1e-9) {
                    max_val = res.val_fsqk;
                    best_D = D;
                    best_res = res;
                    best_qks = qks;
                }
                if (res.val_fsqk > 0.5 + 1e-7) {
                    violations++;
                    if (violations <= 3) {
                        report_result("VIOLATION oriented n=" + to_string(n), D, res, qks);
                    }
                }
            }
            return;
        }
        auto [u, v] = pairs[p_idx];
        rem_deg[u]--;
        rem_deg[v]--;

        if ((D.in[u] != 0 || rem_deg[u] > 0) && (D.in[v] != 0 || rem_deg[v] > 0)) {
            self(self, p_idx + 1);
        }
        if (D.in[u] != 0 || rem_deg[u] > 0) {
            D.add_arc(u, v);
            self(self, p_idx + 1);
            D.rem_arc(u, v);
        }
        if (D.in[v] != 0 || rem_deg[v] > 0) {
            D.add_arc(v, u);
            self(self, p_idx + 1);
            D.rem_arc(v, u);
        }

        rem_deg[u]++;
        rem_deg[v]++;
    };

    rec(rec, 0);

    auto t1 = chrono::steady_clock::now();
    double sec = chrono::duration<double>(t1 - t0).count();
    cout << "=== Exhaustive source-free oriented n=" << n << " ===\n";
    cout << "  source-free: " << sf_count << ", no-disjoint-QK: " << no_disjoint_count
         << ", violations (>0.5): " << violations
         << ", max_val (among no-disjoint): " << fixed << setprecision(8) << max_val
         << " (" << setprecision(2) << sec << "s)\n";
    if (no_disjoint_count > 0) {
        report_result("BEST no-disjoint oriented n=" + to_string(n), best_D, best_res, best_qks);
    }
}

void run_sa(int n, bool oriented_only, int restarts, int steps_per_restart, uint64_t seed) {
    mt19937_64 rng(seed);
    QKFinder finder;
    double global_best = 0.0;
    Digraph best_D(n);
    LPResult best_res;
    vector<uint32_t> best_qks;
    int violations = 0;

    for (int r = 0; r < restarts; ++r) {
        Digraph D(n);
        for (int v = 0; v < n; ++v) {
            int u = rng() % (n - 1);
            if (u >= v) u++;
            D.add_arc(u, v);
        }
        double p = 0.15 + 0.35 * (double)(r % 4) / 3.0;
        for (int u = 0; u < n; ++u) {
            for (int v = 0; v < n; ++v) {
                if (u == v) continue;
                if (oriented_only && (D.has_arc(u, v) || D.has_arc(v, u))) continue;
                if (uniform_real_distribution<double>(0.0, 1.0)(rng) < p) {
                    D.add_arc(u, v);
                }
            }
        }
        auto qks = finder.get_minimal_qks(D);
        auto res = solve_fsqk_lp(n, qks);
        double cur_val = res.val_fsqk;

        if (cur_val > global_best + 1e-9) {
            global_best = cur_val;
            best_D = D;
            best_res = res;
            best_qks = qks;
        }

        for (int step = 0; step < steps_per_restart; ++step) {
            double T = 0.08 * pow(0.002 / 0.08, (double)step / steps_per_restart);
            int u = rng() % n;
            int v = rng() % (n - 1);
            if (v >= u) v++;

            Digraph cand = D;
            if (oriented_only) {
                int state = cand.has_arc(u, v) ? 1 : (cand.has_arc(v, u) ? 2 : 0);
                int nstate = (state + 1 + (rng() % 2)) % 3;
                cand.rem_arc(u, v);
                cand.rem_arc(v, u);
                if (nstate == 1) cand.add_arc(u, v);
                else if (nstate == 2) cand.add_arc(v, u);
            } else {
                if (cand.has_arc(u, v)) cand.rem_arc(u, v);
                else cand.add_arc(u, v);
            }
            if (!cand.is_source_free()) continue;

            auto cqks = finder.get_minimal_qks(cand);
            if (cqks.size() > 600) continue;
            auto cres = solve_fsqk_lp(n, cqks);
            double nval = cres.val_fsqk;

            if (nval > cur_val || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((nval - cur_val) / T)) {
                D = cand;
                cur_val = nval;
                if (cur_val > global_best + 1e-9) {
                    global_best = cur_val;
                    best_D = D;
                    best_res = cres;
                    best_qks = cqks;
                    if (cur_val > 0.5 + 1e-7) {
                        violations++;
                        if (violations <= 3) {
                            report_result(string("SA VIOLATION ") + (oriented_only ? "oriented" : "general") + " n=" + to_string(n), best_D, best_res, best_qks);
                        }
                    }
                }
            }
        }
    }

    cout << "=== SA " << (oriented_only ? "oriented" : "general") << " n=" << n
         << " (restarts=" << restarts << ", steps=" << steps_per_restart << ") ===\n";
    cout << "  global_best val_FSQK = " << fixed << setprecision(8) << global_best
         << ", violations (>0.5): " << violations << "\n";
    if (global_best > 0.5 + 1e-7) {
        report_result("SA BEST VIOLATION", best_D, best_res, best_qks);
    } else if (global_best > 0.499999) {
        report_result("SA TIGHT (0.5)", best_D, best_res, best_qks);
    }
}

int main(int argc, char** argv) {
    string mode = (argc > 1) ? argv[1] : "all";
    if (mode == "all" || mode == "ex_di") {
        test_exhaustive_digraphs(2);
        test_exhaustive_digraphs(3);
        test_exhaustive_digraphs(4);
        test_exhaustive_digraphs(5);
    }
    if (mode == "all" || mode == "ex_ori") {
        test_exhaustive_oriented(3);
        test_exhaustive_oriented(4);
        test_exhaustive_oriented(5);
        test_exhaustive_oriented(6);
    }
    if (mode == "all" || mode == "sa") {
        for (int n = 6; n <= 12; ++n) {
            run_sa(n, false, 30, 800, 1000 + n);
            run_sa(n, true, 30, 800, 2000 + n);
        }
        for (int n = 13; n <= 14; ++n) {
            run_sa(n, false, 15, 400, 3000 + n);
            run_sa(n, true, 15, 400, 4000 + n);
        }
    }
    return 0;
}
