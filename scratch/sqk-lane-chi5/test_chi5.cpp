#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <limits>
#include <numeric>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

using namespace std;

struct Digraph {
    int n = 0;
    vector<uint64_t> out; // out[u] = N^+(u)
    vector<uint64_t> in;  // in[u]  = N^-(u)
    vector<int> color;    // 0..4

    Digraph() = default;
    Digraph(int n_) : n(n_), out(n_, 0), in(n_, 0), color(n_, 0) {}

    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }

    uint64_t out_set(uint64_t S) const {
        uint64_t res = 0;
        uint64_t tmp = S;
        while (tmp) {
            int u = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            res |= out[u];
        }
        return res;
    }

    uint64_t closed_out(uint64_t S) const { return S | out_set(S); }

    bool is_indep(uint64_t Q) const { return (out_set(Q) & Q) == 0; }

    bool is_qk(uint64_t Q) const {
        if (!is_indep(Q)) return false;
        uint64_t c1 = closed_out(Q);
        uint64_t c2 = closed_out(c1);
        uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
        return c2 == all;
    }
};

struct LPResult {
    double val = 0.0;
    vector<double> f;
    vector<double> p;
};

LPResult solve_minimax_lp(const vector<uint64_t>& rows_in, int n) {
    LPResult res;
    res.f.assign(n, 0.0);
    if (rows_in.empty()) {
        res.val = 0.0;
        if (n > 0) res.f[0] = 1.0;
        return res;
    }

    vector<uint64_t> rows = rows_in;
    sort(rows.begin(), rows.end());
    rows.erase(unique(rows.begin(), rows.end()), rows.end());
    vector<uint64_t> filtered;
    filtered.reserve(rows.size());
    for (size_t i = 0; i < rows.size(); ++i) {
        bool dominated = false;
        for (size_t j = 0; j < rows.size(); ++j) {
            if (i != j && (rows[i] & rows[j]) == rows[i]) {
                dominated = true;
                break;
            }
        }
        if (!dominated) filtered.push_back(rows[i]);
    }
    rows.swap(filtered);

    uint64_t union_mask = 0;
    for (uint64_t r : rows) union_mask |= r;
    for (int j = 0; j < n; ++j) {
        if (!((union_mask >> j) & 1ULL)) {
            res.val = 0.0;
            res.f[j] = 1.0;
            return res;
        }
    }

    int m = (int)rows.size();
    int cols = n + m;
    vector<vector<double>> T(m + 1, vector<double>(cols + 1, 0.0));
    vector<int> basis(m);
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < n; ++j) {
            if ((rows[i] >> j) & 1ULL) T[i][j] = 1.0;
        }
        T[i][n + i] = 1.0;
        T[i][cols] = 1.0;
        basis[i] = n + i;
    }
    for (int j = 0; j < n; ++j) T[m][j] = -1.0;

    const double EPS = 1e-11;
    int iter = 0;
    int stall = 0;
    double last_obj = 0.0;
    while (iter < 20000) {
        ++iter;
        int enter = -1;
        if (stall > 50) {
            for (int j = 0; j < cols; ++j) {
                if (T[m][j] < -EPS) { enter = j; break; }
            }
        } else {
            double best = -EPS;
            for (int j = 0; j < cols; ++j) {
                if (T[m][j] < best) { best = T[m][j]; enter = j; }
            }
        }
        if (enter == -1) break;

        int leave = -1;
        double min_ratio = numeric_limits<double>::infinity();
        for (int i = 0; i < m; ++i) {
            if (T[i][enter] > EPS) {
                double ratio = T[i][cols] / T[i][enter];
                if (ratio < min_ratio - 1e-13 ||
                    (fabs(ratio - min_ratio) <= 1e-13 && leave != -1 && basis[i] < basis[leave])) {
                    min_ratio = ratio;
                    leave = i;
                }
            }
        }
        if (leave == -1) {
            res.val = 0.0;
            return res;
        }

        double piv = T[leave][enter];
        for (int j = 0; j <= cols; ++j) T[leave][j] /= piv;
        for (int i = 0; i <= m; ++i) {
            if (i == leave) continue;
            double factor = T[i][enter];
            if (fabs(factor) > 1e-15) {
                for (int j = 0; j <= cols; ++j) T[i][j] -= factor * T[leave][j];
            }
        }
        basis[leave] = enter;

        if (fabs(T[m][cols] - last_obj) < 1e-12) stall++;
        else { stall = 0; last_obj = T[m][cols]; }
    }

    double opt = T[m][cols];
    if (opt <= 1e-12) {
        res.val = 0.0;
        return res;
    }
    res.val = 1.0 / opt;
    vector<double> x(n, 0.0);
    for (int i = 0; i < m; ++i) {
        if (basis[i] < n) x[basis[i]] = max(0.0, T[i][cols]);
    }
    double sumx = accumulate(x.begin(), x.end(), 0.0);
    if (sumx > 0) {
        for (int j = 0; j < n; ++j) res.f[j] = x[j] / sumx;
    }
    res.p.assign(m, 0.0);
    double sump = 0.0;
    for (int i = 0; i < m; ++i) {
        res.p[i] = max(0.0, T[m][n + i]);
        sump += res.p[i];
    }
    if (sump > 0) {
        for (int i = 0; i < m; ++i) res.p[i] /= sump;
    }
    return res;
}

uint64_t bipartite_kernel(const Digraph& D, uint64_t A, uint64_t B, bool prefer_A = true) {
    uint64_t W = A | B;
    uint64_t K = 0;
    while (W) {
        uint64_t sources = 0;
        uint64_t tmp = W;
        while (tmp) {
            int u = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            if ((D.in[u] & W) == 0) sources |= (1ULL << u);
        }
        if (sources == 0) {
            K |= (prefer_A ? (W & A) : (W & B));
            break;
        }
        K |= sources;
        W &= ~D.closed_out(sources);
    }
    return K;
}

void enum_all_kernels_rec(const Digraph& D, uint64_t W, uint64_t can_pick,
                          uint64_t K, vector<uint64_t>& out_kernels, int cap) {
    if ((int)out_kernels.size() >= cap) return;
    while (W) {
        bool changed = false;
        uint64_t tmp = W;
        while (tmp) {
            int u = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            uint64_t doms = (D.in[u] | (1ULL << u)) & can_pick;
            if (doms == 0) return;
            if ((doms & (doms - 1)) == 0) {
                int v = __builtin_ctzll(doms);
                K |= (1ULL << v);
                W &= ~D.closed_out(1ULL << v);
                can_pick &= ~(D.closed_out(1ULL << v) | D.in[v]);
                changed = true;
                break;
            }
        }
        if (!changed) break;
    }
    if (W == 0) {
        out_kernels.push_back(K);
        return;
    }
    int best_v = -1, best_deg = -1;
    uint64_t tmp = can_pick;
    while (tmp) {
        int v = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        int deg = __builtin_popcountll(D.closed_out(1ULL << v) & W);
        if (deg > best_deg) { best_deg = deg; best_v = v; }
    }
    if (best_v == -1) return;
    enum_all_kernels_rec(D,
                         W & ~D.closed_out(1ULL << best_v),
                         can_pick & ~(D.closed_out(1ULL << best_v) | D.in[best_v]),
                         K | (1ULL << best_v),
                         out_kernels, cap);
    enum_all_kernels_rec(D, W, can_pick & ~(1ULL << best_v), K, out_kernels, cap);
}

vector<uint64_t> all_bipartite_kernels(const Digraph& D, uint64_t S, int cap = 64) {
    vector<uint64_t> res;
    enum_all_kernels_rec(D, S, S, 0, res, cap);
    return res;
}

vector<uint64_t> build_Q30_coverages(const Digraph& D, bool all_kernels = false, bool add_singletons = false) {
    uint64_t I[5] = {0, 0, 0, 0, 0};
    for (int v = 0; v < D.n; ++v) I[D.color[v]] |= (1ULL << v);

    vector<uint64_t> covs;
    uint64_t all_V = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1ULL);

    for (int a = 0; a < 5; ++a) {
        for (int b = a + 1; b < 5; ++b) {
            uint64_t S = I[a] | I[b];
            uint64_t H = all_V & ~D.closed_out(S);
            int rem[3], rcnt = 0;
            for (int c = 0; c < 5; ++c) if (c != a && c != b) rem[rcnt++] = c;

            for (int ei = 0; ei < 3; ++ei) {
                int e = rem[ei];
                int c = rem[(ei + 1) % 3];
                int d = rem[(ei + 2) % 3];

                uint64_t T = (I[c] | I[d]) & H;
                uint64_t U = (I[e] & H) & ~D.closed_out(T);
                uint64_t T_prime = T & ~D.out_set(U);

                vector<uint64_t> KTs;
                if (all_kernels) {
                    KTs = all_bipartite_kernels(D, T_prime, 32);
                } else {
                    uint64_t k1 = bipartite_kernel(D, T_prime & I[c], T_prime & I[d], true);
                    uint64_t k2 = bipartite_kernel(D, T_prime & I[c], T_prime & I[d], false);
                    KTs.push_back(k1);
                    if (k2 != k1) KTs.push_back(k2);
                }

                for (uint64_t KT : KTs) {
                    uint64_t QH = U | KT;
                    uint64_t S_prime = S & ~D.out_set(QH);
                    vector<uint64_t> KSs;
                    if (all_kernels) {
                        KSs = all_bipartite_kernels(D, S_prime, 32);
                    } else {
                        uint64_t k1 = bipartite_kernel(D, S_prime & I[a], S_prime & I[b], true);
                        uint64_t k2 = bipartite_kernel(D, S_prime & I[a], S_prime & I[b], false);
                        KSs.push_back(k1);
                        if (k2 != k1) KSs.push_back(k2);
                    }
                    for (uint64_t KS : KSs) {
                        uint64_t Q = QH | KS;
                        assert(D.is_qk(Q));
                        covs.push_back(D.closed_out(Q));
                    }
                }
            }
        }
    }

    if (add_singletons) {
        for (int a = 0; a < 5; ++a) {
            uint64_t S = I[a];
            uint64_t H = all_V & ~D.closed_out(S);
            int rem[4], rcnt = 0;
            for (int c = 0; c < 5; ++c) if (c != a) rem[rcnt++] = c;
            for (int bi = 0; bi < 4; ++bi) {
                for (int ci = bi + 1; ci < 4; ++ci) {
                    int b = rem[bi], c = rem[ci];
                    int d = -1, e = -1;
                    for (int k = 0; k < 4; ++k) if (k != bi && k != ci) {
                        if (d == -1) d = rem[k]; else e = rem[k];
                    }
                    uint64_t T = (I[b] | I[c]) & H;
                    uint64_t H2 = (I[d] | I[e]) & H & ~D.closed_out(T);

                    vector<uint64_t> KH2s;
                    if (all_kernels) {
                        KH2s = all_bipartite_kernels(D, H2, 16);
                    } else {
                        uint64_t k1 = bipartite_kernel(D, H2 & I[d], H2 & I[e], true);
                        uint64_t k2 = bipartite_kernel(D, H2 & I[d], H2 & I[e], false);
                        KH2s.push_back(k1);
                        if (k2 != k1) KH2s.push_back(k2);
                    }
                    for (uint64_t KH2 : KH2s) {
                        uint64_t T_prime = T & ~D.out_set(KH2);
                        vector<uint64_t> KTs;
                        if (all_kernels) {
                            KTs = all_bipartite_kernels(D, T_prime, 16);
                        } else {
                            uint64_t k1 = bipartite_kernel(D, T_prime & I[b], T_prime & I[c], true);
                            uint64_t k2 = bipartite_kernel(D, T_prime & I[b], T_prime & I[c], false);
                            KTs.push_back(k1);
                            if (k2 != k1) KTs.push_back(k2);
                        }
                        for (uint64_t KT : KTs) {
                            uint64_t QH = KH2 | KT;
                            uint64_t S_prime = S & ~D.out_set(QH);
                            uint64_t Q = QH | S_prime;
                            assert(D.is_qk(Q));
                            covs.push_back(D.closed_out(Q));
                        }
                    }
                }
            }
        }
    }

    return covs;
}

double pure_boundary_minimax(const Digraph& D) {
    uint64_t I[5] = {0, 0, 0, 0, 0};
    for (int v = 0; v < D.n; ++v) I[D.color[v]] |= (1ULL << v);
    uint64_t all_V = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1ULL);

    int m = 10, n = D.n, cols = n + m;
    vector<vector<double>> T(m + 1, vector<double>(cols + 1, 0.0));
    vector<int> basis(m);
    int row = 0;
    for (int a = 0; a < 5; ++a) {
        for (int b = a + 1; b < 5; ++b) {
            uint64_t S = I[a] | I[b];
            uint64_t H = all_V & ~D.closed_out(S);
            for (int j = 0; j < n; ++j) {
                if ((S >> j) & 1ULL) T[row][j] = 1.0;
                else if ((H >> j) & 1ULL) T[row][j] = 2.0 / 3.0;
            }
            T[row][n + row] = 1.0;
            T[row][cols] = 1.0;
            basis[row] = n + row;
            ++row;
        }
    }
    for (int j = 0; j < n; ++j) T[m][j] = -1.0;
    const double EPS = 1e-11;
    for (int iter = 0; iter < 5000; ++iter) {
        int enter = -1;
        double best = -EPS;
        for (int j = 0; j < cols; ++j) {
            if (T[m][j] < best) { best = T[m][j]; enter = j; }
        }
        if (enter == -1) break;
        int leave = -1;
        double min_r = numeric_limits<double>::infinity();
        for (int i = 0; i < m; ++i) {
            if (T[i][enter] > EPS) {
                double r = T[i][cols] / T[i][enter];
                if (r < min_r - 1e-13) { min_r = r; leave = i; }
            }
        }
        if (leave == -1) return 0.0;
        double piv = T[leave][enter];
        for (int j = 0; j <= cols; ++j) T[leave][j] /= piv;
        for (int i = 0; i <= m; ++i) {
            if (i == leave) continue;
            double f = T[i][enter];
            if (fabs(f) > 1e-15)
                for (int j = 0; j <= cols; ++j) T[i][j] -= f * T[leave][j];
        }
        basis[leave] = enter;
    }
    return 1.0 / T[m][cols];
}

Digraph random_5colorable(int n, double p_arc, bool allow_2cycles, mt19937_64& rng) {
    Digraph D(n);
    for (int i = 0; i < n; ++i) D.color[i] = i % 5;
    uniform_real_distribution<double> U(0.0, 1.0);
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            if (D.color[u] == D.color[v]) continue;
            if (allow_2cycles) {
                if (U(rng) < p_arc) D.add_arc(u, v);
                if (U(rng) < p_arc) D.add_arc(v, u);
            } else {
                if (U(rng) < p_arc) {
                    if (U(rng) < 0.5) D.add_arc(u, v);
                    else D.add_arc(v, u);
                }
            }
        }
    }
    return D;
}

pair<vector<vector<int>>, vector<int>> mycielskian(const vector<vector<int>>& adj, const vector<int>& col) {
    int n = (int)adj.size();
    int N = 2 * n + 1;
    vector<vector<int>> nadj(N);
    vector<int> ncol(N, 0);
    int maxc = *max_element(col.begin(), col.end());
    for (int u = 0; u < n; ++u) {
        ncol[u] = col[u];
        ncol[n + u] = col[u];
        for (int v : adj[u]) {
            nadj[u].push_back(v);
            nadj[u].push_back(n + v);
            nadj[n + v].push_back(u);
        }
        nadj[n + u].push_back(2 * n);
        nadj[2 * n].push_back(n + u);
    }
    ncol[2 * n] = maxc + 1;
    for (int u = 0; u < N; ++u) {
        sort(nadj[u].begin(), nadj[u].end());
        nadj[u].erase(unique(nadj[u].begin(), nadj[u].end()), nadj[u].end());
    }
    return {nadj, ncol};
}

Digraph orient_undirected(const vector<vector<int>>& adj, const vector<int>& col, mt19937_64& rng) {
    int n = (int)adj.size();
    Digraph D(n);
    D.color = col;
    uniform_int_distribution<int> B(0, 1);
    for (int u = 0; u < n; ++u) {
        for (int v : adj[u]) {
            if (u < v) {
                if (B(rng)) D.add_arc(u, v);
                else D.add_arc(v, u);
            }
        }
    }
    return D;
}

void print_digraph(const Digraph& D) {
    cout << "n=" << D.n << " colors: ";
    for (int i = 0; i < D.n; ++i) cout << D.color[i] << (i + 1 == D.n ? "" : ",");
    cout << "\nArcs: ";
    for (int u = 0; u < D.n; ++u) {
        for (int v = 0; v < D.n; ++v) {
            if (D.has_arc(u, v)) cout << "(" << u << "," << v << ") ";
        }
    }
    cout << "\n";
}

int main() {
    mt19937_64 rng(20261203ULL);
    cout << fixed << setprecision(6);

    // 1. All 1024 labeled tournaments on n=5
    {
        double min_pure = 1.0, min_q30 = 1.0, min_q30s = 1.0;
        for (int mask = 0; mask < (1 << 10); ++mask) {
            Digraph D(5);
            for (int i = 0; i < 5; ++i) D.color[i] = i;
            int idx = 0;
            for (int u = 0; u < 5; ++u) {
                for (int v = u + 1; v < 5; ++v) {
                    if ((mask >> idx) & 1) D.add_arc(u, v);
                    else D.add_arc(v, u);
                    ++idx;
                }
            }
            min_pure = min(min_pure, pure_boundary_minimax(D));
            auto c30 = build_Q30_coverages(D, false, false);
            min_q30 = min(min_q30, solve_minimax_lp(c30, 5).val);
            auto c30s = build_Q30_coverages(D, false, true);
            min_q30s = min(min_q30s, solve_minimax_lp(c30s, 5).val);
        }
        cout << "[T_5 all 1024] min_pure=" << min_pure
             << " min_Q30=" << min_q30
             << " min_Q30+single=" << min_q30s << "\n";
    }

    // 2. Random 5-colorable digraphs n = 6..12 (oriented and with 2-cycles)
    for (int mode = 0; mode < 2; ++mode) {
        bool allow2 = (mode == 1);
        double min_q30 = 1.0, min_q30_allk = 1.0, min_q30s = 1.0, min_q30s_allk = 1.0;
        int fail_q30 = 0, fail_q30s = 0;
        Digraph worst_D;
        double worst_val = 1.0;
        for (int n = 6; n <= 12; ++n) {
            for (int trial = 0; trial < 300; ++trial) {
                double p = 0.25 + 0.55 * (trial % 5) / 4.0;
                Digraph D = random_5colorable(n, p, allow2, rng);
                auto c30 = build_Q30_coverages(D, false, false);
                double v30 = solve_minimax_lp(c30, n).val;
                if (v30 < min_q30) min_q30 = v30;
                if (v30 < 0.5 - 1e-9) {
                    fail_q30++;
                    auto c30a = build_Q30_coverages(D, true, false);
                    double v30a = solve_minimax_lp(c30a, n).val;
                    min_q30_allk = min(min_q30_allk, v30a);
                }
                auto c30s = build_Q30_coverages(D, false, true);
                double v30s = solve_minimax_lp(c30s, n).val;
                if (v30s < min_q30s) min_q30s = v30s;
                if (v30s < 0.5 - 1e-9) {
                    fail_q30s++;
                    auto c30sa = build_Q30_coverages(D, true, true);
                    double v30sa = solve_minimax_lp(c30sa, n).val;
                    min_q30s_allk = min(min_q30s_allk, v30sa);
                    if (v30sa < worst_val) { worst_val = v30sa; worst_D = D; }
                }
            }
        }
        cout << "[Random n=6..12 " << (allow2 ? "2-cycles" : "oriented")
             << "] min_Q30=" << min_q30 << " (fails=" << fail_q30
             << ", allK=" << min_q30_allk << ")"
             << " | min_Q30+single=" << min_q30s << " (fails=" << fail_q30s
             << ", allK=" << min_q30s_allk << ")\n";
        if (worst_val < 0.5 - 1e-9) {
            cout << "  Worst Q30+single(allK) = " << worst_val << ":\n";
            print_digraph(worst_D);
        }
    }

    // 3. Complete 5-partite digraphs (n=10, 15, oriented)
    {
        double min_q30 = 1.0, min_q30s = 1.0;
        for (int n : {10, 15}) {
            for (int trial = 0; trial < 200; ++trial) {
                Digraph D = random_5colorable(n, 1.0, false, rng);
                double v30 = solve_minimax_lp(build_Q30_coverages(D, false, false), n).val;
                double v30s = solve_minimax_lp(build_Q30_coverages(D, false, true), n).val;
                min_q30 = min(min_q30, v30);
                min_q30s = min(min_q30s, v30s);
            }
        }
        cout << "[Complete 5-partite n=10,15] min_Q30=" << min_q30
             << " min_Q30+single=" << min_q30s << "\n";
    }

    // 4. Structured chi=5 graphs: M(K_4) (n=9), M(Grotzsch) (n=23), KG(7,2) (n=21)
    {
        vector<vector<int>> K4(4);
        vector<int> colK4 = {0, 1, 2, 3};
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j) if (i != j) K4[i].push_back(j);
        auto [adjMK4, colMK4] = mycielskian(K4, colK4);
        double min30 = 1.0, min30s = 1.0;
        for (int t = 0; t < 200; ++t) {
            Digraph D = orient_undirected(adjMK4, colMK4, rng);
            min30 = min(min30, solve_minimax_lp(build_Q30_coverages(D, false, false), D.n).val);
            min30s = min(min30s, solve_minimax_lp(build_Q30_coverages(D, false, true), D.n).val);
        }
        cout << "[M(K_4) n=9, 200 orients] min_Q30=" << min30 << " min_Q30+single=" << min30s << "\n";

        vector<vector<int>> C5(5);
        vector<int> colC5 = {0, 1, 0, 1, 2};
        for (int i = 0; i < 5; ++i) {
            C5[i].push_back((i + 1) % 5);
            C5[i].push_back((i + 4) % 5);
        }
        auto [adjG, colG] = mycielskian(C5, colC5);
        auto [adjMG, colMG] = mycielskian(adjG, colG);
        min30 = 1.0; min30s = 1.0;
        for (int t = 0; t < 100; ++t) {
            Digraph D = orient_undirected(adjMG, colMG, rng);
            min30 = min(min30, solve_minimax_lp(build_Q30_coverages(D, false, false), D.n).val);
            min30s = min(min30s, solve_minimax_lp(build_Q30_coverages(D, false, true), D.n).val);
        }
        cout << "[M(Grotzsch) n=23, 100 orients] min_Q30=" << min30 << " min_Q30+single=" << min30s << "\n";

        vector<pair<int,int>> pairs;
        for (int i = 0; i < 7; ++i)
            for (int j = i + 1; j < 7; ++j) pairs.push_back({i, j});
        int nKG = (int)pairs.size();
        vector<vector<int>> adjKG(nKG);
        vector<int> colKG(nKG);
        for (int i = 0; i < nKG; ++i) {
            colKG[i] = min(pairs[i].first, 4);
            for (int j = i + 1; j < nKG; ++j) {
                auto [a, b] = pairs[i];
                auto [c, d] = pairs[j];
                if (a != c && a != d && b != c && b != d) {
                    adjKG[i].push_back(j);
                    adjKG[j].push_back(i);
                }
            }
        }
        min30 = 1.0; min30s = 1.0;
        for (int t = 0; t < 100; ++t) {
            Digraph D = orient_undirected(adjKG, colKG, rng);
            min30 = min(min30, solve_minimax_lp(build_Q30_coverages(D, false, false), D.n).val);
            min30s = min(min30s, solve_minimax_lp(build_Q30_coverages(D, false, true), D.n).val);
        }
        cout << "[KG(7,2) n=21, 100 orients] min_Q30=" << min30 << " min_Q30+single=" << min30s << "\n";
    }

    // 5. Simulated Annealing directly minimizing val(Q30) and val(Q30 + singletons)
    for (int target = 0; target < 2; ++target) {
        bool with_single = (target == 1);
        cout << "\n--- SA minimizing " << (with_single ? "Q30+single" : "Q30") << " (oriented) ---\n";
        for (int n : {8, 10, 12, 15}) {
            double global_best = 1.0;
            Digraph best_D;
            for (int restart = 0; restart < 10; ++restart) {
                Digraph D = random_5colorable(n, 0.5, false, rng);
                double cur = solve_minimax_lp(build_Q30_coverages(D, false, with_single), n).val;
                if (cur < global_best) { global_best = cur; best_D = D; }
                uniform_int_distribution<int> Vd(0, n - 1);
                uniform_real_distribution<double> U(0.0, 1.0);
                int steps = 1500;
                for (int step = 0; step < steps; ++step) {
                    int u = Vd(rng), v = Vd(rng);
                    if (u == v || D.color[u] == D.color[v]) continue;
                    bool uv = D.has_arc(u, v), vu = D.has_arc(v, u);
                    int old_state = uv ? 1 : (vu ? 2 : 0);
                    int new_state = (old_state + 1 + (int)(U(rng) * 2)) % 3;
                    D.del_arc(u, v); D.del_arc(v, u);
                    if (new_state == 1) D.add_arc(u, v);
                    else if (new_state == 2) D.add_arc(v, u);

                    double nxt = solve_minimax_lp(build_Q30_coverages(D, false, with_single), n).val;
                    double temp = 0.05 * pow(0.01, (double)step / steps);
                    if (nxt <= cur || U(rng) < exp((cur - nxt) / temp)) {
                        cur = nxt;
                        if (cur < global_best) { global_best = cur; best_D = D; }
                    } else {
                        D.del_arc(u, v); D.del_arc(v, u);
                        if (old_state == 1) D.add_arc(u, v);
                        else if (old_state == 2) D.add_arc(v, u);
                    }
                }
            }
            double check_allk = solve_minimax_lp(build_Q30_coverages(best_D, true, with_single), n).val;
            cout << "  n=" << n << " best=" << global_best << " (allK=" << check_allk << ")\n";
            if (check_allk < 0.5 - 1e-9) {
                print_digraph(best_D);
                auto lp = solve_minimax_lp(build_Q30_coverages(best_D, true, with_single), n);
                cout << "  opt f: ";
                for (int i = 0; i < n; ++i) cout << lp.f[i] << " ";
                cout << "\n";
            }
        }
    }

    return 0;
}
