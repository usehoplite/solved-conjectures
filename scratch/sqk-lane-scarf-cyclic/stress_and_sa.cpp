#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out_adj;
    vector<uint64_t> in_adj;

    Digraph(int n_ = 0) : n(n_), out_adj(n_, 0), in_adj(n_, 0) {}

    void add_arc(int u, int v) {
        if (u == v) return;
        out_adj[u] |= (1ULL << v);
        in_adj[v] |= (1ULL << u);
    }

    bool is_source_free() const {
        for (int v = 0; v < n; ++v)
            if (in_adj[v] == 0) return false;
        return true;
    }

    uint64_t Nplus_closed(uint64_t S) const {
        uint64_t res = S, tmp = S;
        while (tmp) {
            int u = __builtin_ctzll(tmp); tmp &= tmp - 1;
            res |= out_adj[u];
        }
        return res;
    }

    uint64_t Npp_closed(uint64_t S) const {
        return Nplus_closed(Nplus_closed(S));
    }

    Digraph permute(const vector<int>& perm) const {
        Digraph G(n);
        for (int u = 0; u < n; ++u) {
            uint64_t adj = out_adj[u];
            while (adj) {
                int v = __builtin_ctzll(adj); adj &= adj - 1;
                G.add_arc(perm[u], perm[v]);
            }
        }
        return G;
    }

    vector<uint64_t> all_qks(int limit = 2000) const {
        uint64_t full = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
        vector<uint64_t> undir(n, 0);
        for (int u = 0; u < n; ++u) undir[u] = out_adj[u] | in_adj[u];
        vector<uint64_t> qks;
        bool overflow = false;
        function<void(int, uint64_t, uint64_t)> dfs = [&](int idx, uint64_t cur, uint64_t forbidden) {
            if (overflow) return;
            if (idx == n) {
                if (cur != 0 && Npp_closed(cur) == full) {
                    qks.push_back(cur);
                    if ((int)qks.size() > limit) overflow = true;
                }
                return;
            }
            if (!(forbidden & (1ULL << idx))) {
                dfs(idx + 1, cur | (1ULL << idx), forbidden | undir[idx]);
            }
            dfs(idx + 1, cur, forbidden);
        };
        dfs(0, 0, 0);
        if (overflow) return {};
        return qks;
    }
};

struct ScarfResult {
    bool ok;
    double sum_x;
    double max_p;
    int pivots;
    bool verified;
};

ScarfResult run_scarf(int m, const vector<uint64_t>& qks, const vector<vector<int>>& pref_rank, int max_pivots = 200000) {
    int N = (int)qks.size();
    if (N == 0) return {false, 0.0, 1.0, 0, false};
    int total_cols = m + N;

    vector<int> B(m);
    vector<char> in_B(total_cols, 0);
    for (int i = 0; i < m; ++i) { B[i] = i; in_B[i] = 1; }

    vector<vector<double>> Binv(m, vector<double>(m, 0.0));
    for (int i = 0; i < m; ++i) Binv[i][i] = 1.0;

    vector<int> O(m);
    vector<char> in_O(total_cols, 0);
    for (int i = 1; i < m; ++i) { O[i] = i; in_O[i] = 1; }
    int j_star = -1, best_val = -1;
    for (int j = 0; j < total_cols; ++j) {
        if (in_O[j]) continue;
        if (pref_rank[0][j] > best_val) { best_val = pref_rank[0][j]; j_star = j; }
    }
    O[0] = j_star;
    in_O[j_star] = 1;

    vector<int> row_min_col(m);
    for (int i = 0; i < m; ++i) {
        int best_k = O[0];
        for (int t = 1; t < m; ++t)
            if (pref_rank[i][O[t]] < pref_rank[i][best_k]) best_k = O[t];
        row_min_col[i] = best_k;
    }

    int enter_col = j_star;
    int pivots = 0;
    const double EPS = 1e-11;

    while (pivots < max_pivots) {
        pivots++;
        vector<double> d(m, 0.0);
        if (enter_col < m) {
            for (int i = 0; i < m; ++i) d[i] = Binv[i][enter_col];
        } else {
            uint64_t tmp = qks[enter_col - m];
            while (tmp) {
                int r = __builtin_ctzll(tmp); tmp &= tmp - 1;
                for (int i = 0; i < m; ++i) d[i] += Binv[i][r];
            }
        }
        vector<double> xB(m, 0.0);
        for (int i = 0; i < m; ++i) {
            double s = 0.0;
            for (int c = 0; c < m; ++c) s += Binv[i][c];
            xB[i] = s;
        }
        int leave_pos = -1;
        for (int i = 0; i < m; ++i) {
            if (d[i] <= EPS) continue;
            if (leave_pos == -1) {
                leave_pos = i;
            } else {
                double r1 = xB[i] / d[i];
                double r2 = xB[leave_pos] / d[leave_pos];
                if (r1 < r2 - 1e-11) {
                    leave_pos = i;
                } else if (fabs(r1 - r2) <= 1e-11) {
                    for (int c = 0; c < m; ++c) {
                        double t1 = Binv[i][c] / d[i];
                        double t2 = Binv[leave_pos][c] / d[leave_pos];
                        if (fabs(t1 - t2) > 1e-11) {
                            if (t1 < t2) leave_pos = i;
                            break;
                        }
                    }
                }
            }
        }
        if (leave_pos == -1) return {false, 0.0, 1.0, pivots, false};

        int leave_col = B[leave_pos];
        B[leave_pos] = enter_col;
        in_B[leave_col] = 0;
        in_B[enter_col] = 1;

        double piv = d[leave_pos];
        for (int c = 0; c < m; ++c) Binv[leave_pos][c] /= piv;
        for (int i = 0; i < m; ++i) {
            if (i == leave_pos) continue;
            double factor = d[i];
            if (fabs(factor) < 1e-15) continue;
            for (int c = 0; c < m; ++c) Binv[i][c] -= factor * Binv[leave_pos][c];
        }

        if (!in_O[leave_col]) break;

        in_O[leave_col] = 0;
        int pos_in_O = -1;
        for (int t = 0; t < m; ++t) if (O[t] == leave_col) { pos_in_O = t; break; }
        int i_r = -1;
        for (int i = 0; i < m; ++i) if (row_min_col[i] == leave_col) { i_r = i; break; }
        int u = -1, best_u_val = INT_MAX;
        for (int t = 0; t < m; ++t) {
            if (t == pos_in_O) continue;
            int col = O[t];
            if (pref_rank[i_r][col] < best_u_val) { best_u_val = pref_rank[i_r][col]; u = col; }
        }
        int i_u = -1;
        for (int i = 0; i < m; ++i) if (i != i_r && row_min_col[i] == u) { i_u = i; break; }
        vector<int> min_val_excl(m);
        for (int i = 0; i < m; ++i) min_val_excl[i] = (i == i_r) ? pref_rank[i][u] : pref_rank[i][row_min_col[i]];

        int j_new = -1, best_iu_val = -1;
        for (int j = 0; j < total_cols; ++j) {
            if (in_O[j] || j == leave_col) continue;
            if (pref_rank[i_u][j] <= best_iu_val) continue;
            bool ok_j = true;
            for (int i = 0; i < m; ++i) {
                if (i == i_u) continue;
                if (pref_rank[i][j] <= min_val_excl[i]) { ok_j = false; break; }
            }
            if (ok_j) { best_iu_val = pref_rank[i_u][j]; j_new = j; }
        }
        if (j_new == -1) return {false, 0.0, 1.0, pivots, false};
        O[pos_in_O] = j_new;
        in_O[j_new] = 1;
        row_min_col[i_r] = u;
        row_min_col[i_u] = j_new;
        if (in_B[j_new]) break;
        enter_col = j_new;
    }
    if (pivots >= max_pivots) return {false, 0.0, 1.0, pivots, false};

    vector<double> xB(m, 0.0);
    for (int i = 0; i < m; ++i) {
        double s = 0.0;
        for (int c = 0; c < m; ++c) s += Binv[i][c];
        xB[i] = s;
    }
    double sum_x = 0.0;
    vector<pair<int, double>> supp;
    vector<double> row_sum(m, 0.0);
    for (int i = 0; i < m; ++i) {
        if (B[i] >= m && xB[i] > 1e-9) {
            int q = B[i] - m;
            sum_x += xB[i];
            supp.push_back({q, xB[i]});
            uint64_t mask = qks[q];
            while (mask) {
                int r = __builtin_ctzll(mask); mask &= mask - 1;
                row_sum[r] += xB[i];
            }
        }
    }
    double max_row = 0.0;
    for (int i = 0; i < m; ++i) max_row = max(max_row, row_sum[i]);
    double max_p = (sum_x > 1e-12) ? (max_row / sum_x) : 1.0;

    bool dom_ok = true;
    for (int q = 0; q < N; ++q) {
        bool q_dom = false;
        uint64_t mask = qks[q];
        while (mask) {
            int v = __builtin_ctzll(mask); mask &= mask - 1;
            if (fabs(row_sum[v] - 1.0) > 1e-6) continue;
            bool all_ge = true;
            for (auto& [sq, sval] : supp) {
                if (qks[sq] & (1ULL << v)) {
                    if (pref_rank[v][m + sq] < pref_rank[v][m + q]) { all_ge = false; break; }
                }
            }
            if (all_ge) { q_dom = true; break; }
        }
        if (!q_dom) { dom_ok = false; break; }
    }
    return {true, sum_x, max_p, pivots, dom_ok};
}

vector<int> shifted_vec(uint64_t mask, int v, int n) {
    vector<int> res;
    uint64_t tmp = mask & ~(1ULL << v);
    while (tmp) {
        int u = __builtin_ctzll(tmp); tmp &= tmp - 1;
        res.push_back((u - v + n) % n);
    }
    sort(res.begin(), res.end());
    return res;
}

vector<vector<int>> build_pref_p4a(int n, const vector<uint64_t>& qks) {
    int N = (int)qks.size();
    int total_cols = n + N;
    vector<vector<int>> pref(n, vector<int>(total_cols, 0));
    vector<int> qsize(N);
    for (int q = 0; q < N; ++q) qsize[q] = __builtin_popcountll(qks[q]);

    for (int v = 0; v < n; ++v) {
        vector<int> containing, not_containing;
        vector<vector<int>> svec(N);
        for (int q = 0; q < N; ++q) {
            if (qks[q] & (1ULL << v)) {
                containing.push_back(q);
                svec[q] = shifted_vec(qks[q], v, n);
            } else not_containing.push_back(q);
        }
        sort(containing.begin(), containing.end(), [&](int q1, int q2) {
            if (qsize[q1] != qsize[q2]) return qsize[q1] > qsize[q2]; // larger = worse
            return svec[q1] > svec[q2]; // lex larger = worse
        });
        pref[v][v] = 0;
        for (int idx = 0; idx < (int)containing.size(); ++idx) pref[v][n + containing[idx]] = idx + 1;
        int base_not = N + 1;
        for (int idx = 0; idx < (int)not_containing.size(); ++idx) pref[v][n + not_containing[idx]] = base_not + idx;
        int base_slack = 2 * N + 1, sc = 0;
        for (int k = 0; k < n; ++k) if (k != v) pref[v][k] = base_slack + (sc++);
    }
    return pref;
}

vector<vector<int>> build_pref_random_smallQ(int n, const vector<uint64_t>& qks, mt19937& rng) {
    int N = (int)qks.size();
    int total_cols = n + N;
    vector<vector<int>> pref(n, vector<int>(total_cols, 0));
    vector<int> qsize(N);
    for (int q = 0; q < N; ++q) qsize[q] = __builtin_popcountll(qks[q]);

    for (int v = 0; v < n; ++v) {
        vector<int> containing, not_containing;
        for (int q = 0; q < N; ++q) {
            if (qks[q] & (1ULL << v)) containing.push_back(q);
            else not_containing.push_back(q);
        }
        vector<int> rnd(N);
        for (int q = 0; q < N; ++q) rnd[q] = rng();
        sort(containing.begin(), containing.end(), [&](int q1, int q2) {
            if (qsize[q1] != qsize[q2]) return qsize[q1] > qsize[q2];
            return rnd[q1] < rnd[q2];
        });
        pref[v][v] = 0;
        for (int idx = 0; idx < (int)containing.size(); ++idx) pref[v][n + containing[idx]] = idx + 1;
        int base_not = N + 1;
        for (int idx = 0; idx < (int)not_containing.size(); ++idx) pref[v][n + not_containing[idx]] = base_not + idx;
        int base_slack = 2 * N + 1, sc = 0;
        for (int k = 0; k < n; ++k) if (k != v) pref[v][k] = base_slack + (sc++);
    }
    return pref;
}

Digraph make_paley(int p) {
    Digraph D(p);
    set<int> qr;
    for (int x = 1; x < p; ++x) qr.insert((x * x) % p);
    for (int u = 0; u < p; ++u)
        for (int d : qr) D.add_arc(u, (u + d) % p);
    return D;
}

Digraph make_plus(const Digraph& H) {
    int m = H.n;
    Digraph D(2 * m);
    for (int u = 0; u < m; ++u) {
        for (int v = 0; v < m; ++v)
            if (H.out_adj[u] & (1ULL << v)) D.add_arc(u, v);
        D.add_arc(u, m + u);
    }
    return D;
}

int main() {
    mt19937 rng(20261204);

    // 1. Test random relabelings of GKTY-14 (Paley7+) under P4a_smallQ_cyclic_asc
    {
        auto gkty14 = make_plus(make_paley(7));
        int trials = 200, fails = 0;
        double min_sum = 1e9, max_p = 0.0;
        for (int t = 0; t < trials; ++t) {
            vector<int> perm(14);
            iota(perm.begin(), perm.end(), 0);
            shuffle(perm.begin(), perm.end(), rng);
            auto G = gkty14.permute(perm);
            auto qks = G.all_qks();
            auto pref = build_pref_p4a(14, qks);
            auto res = run_scarf(14, qks, pref);
            if (!res.ok || !res.verified) { cerr << "Scarf error!\n"; return 1; }
            if (res.sum_x < 2.0 - 1e-6) fails++;
            min_sum = min(min_sum, res.sum_x);
            max_p = max(max_p, res.max_p);
        }
        cout << "[1] GKTY-14 random relabelings (P4a_smallQ_cyclic_asc, 200 trials): fails=" << fails
             << " min_sum=" << fixed << setprecision(5) << min_sum << " max_p=" << max_p << "\n";
    }

    // 2. Test random vertex-specific orders (small|Q| first) on GKTY-14
    {
        auto gkty14 = make_plus(make_paley(7));
        auto qks = gkty14.all_qks();
        int trials = 200, fails = 0;
        double min_sum = 1e9, max_p = 0.0;
        for (int t = 0; t < trials; ++t) {
            auto pref = build_pref_random_smallQ(14, qks, rng);
            auto res = run_scarf(14, qks, pref);
            if (res.sum_x < 2.0 - 1e-6) fails++;
            min_sum = min(min_sum, res.sum_x);
            max_p = max(max_p, res.max_p);
        }
        cout << "[2] GKTY-14 random vertex-specific smallQ (200 trials): fails=" << fails
             << " min_sum=" << min_sum << " max_p=" << max_p << "\n";
    }

    // 3. Test random source-free tournaments T+ (m = 7, 8, 9) under P4a_smallQ_cyclic_asc
    for (int m : {7, 8, 9}) {
        int trials = (m == 9) ? 100 : 300;
        int fails = 0, tested = 0;
        double min_sum = 1e9, max_p = 0.0;
        for (int t = 0; t < trials; ++t) {
            Digraph T(m);
            for (int u = 0; u < m; ++u)
                for (int v = u + 1; v < m; ++v) {
                    if (rng() & 1) T.add_arc(u, v);
                    else T.add_arc(v, u);
                }
            if (!T.is_source_free()) continue;
            auto D = make_plus(T);
            auto qks = D.all_qks(1000);
            if (qks.empty()) continue;
            auto pref = build_pref_p4a(2 * m, qks);
            auto res = run_scarf(2 * m, qks, pref);
            if (!res.ok || !res.verified) continue;
            tested++;
            if (res.sum_x < 2.0 - 1e-6) fails++;
            min_sum = min(min_sum, res.sum_x);
            max_p = max(max_p, res.max_p);
        }
        cout << "[3] Random T+ (m=" << m << ", n=" << 2*m << ", tested=" << tested << ") P4a_smallQ_cyclic_asc: fails="
             << fails << " min_sum=" << min_sum << " max_p=" << max_p << "\n";
    }

    // 4. Random source-free digraphs (n = 6..10, oriented and with digons) under P4a_smallQ_cyclic_asc
    for (int allow_digons : {0, 1}) {
        for (int n : {6, 7, 8, 9, 10}) {
            int trials = (n <= 8) ? 600 : 250;
            int fails = 0, tested = 0;
            double min_sum = 1e9, max_p = 0.0;
            Digraph worst_D(n);
            for (int t = 0; t < trials; ++t) {
                Digraph D(n);
                double p_arc = 0.25 + 0.5 * ((double)(rng() % 100) / 100.0);
                for (int u = 0; u < n; ++u) {
                    for (int v = u + 1; v < n; ++v) {
                        if (!allow_digons) {
                            double r = (double)(rng() % 10000) / 10000.0;
                            if (r < p_arc * 0.5) D.add_arc(u, v);
                            else if (r < p_arc) D.add_arc(v, u);
                        } else {
                            if ((double)(rng() % 10000) / 10000.0 < p_arc * 0.5) D.add_arc(u, v);
                            if ((double)(rng() % 10000) / 10000.0 < p_arc * 0.5) D.add_arc(v, u);
                        }
                    }
                }
                if (!D.is_source_free()) continue;
                auto qks = D.all_qks(500);
                if (qks.empty()) continue;
                auto pref = build_pref_p4a(n, qks);
                auto res = run_scarf(n, qks, pref);
                if (!res.ok || !res.verified) continue;
                tested++;
                if (res.sum_x < 2.0 - 1e-6) {
                    fails++;
                    if (res.sum_x < min_sum) { min_sum = res.sum_x; worst_D = D; }
                }
                min_sum = min(min_sum, res.sum_x);
                max_p = max(max_p, res.max_p);
            }
            cout << "[4] Random sf (digons=" << allow_digons << ", n=" << n << ", tested=" << tested
                 << ") P4a: fails=" << fails << " min_sum=" << min_sum << " max_p=" << max_p << "\n";
            if (fails > 0) {
                cout << "    WORST WITNESS arcs: ";
                for (int u = 0; u < n; ++u)
                    for (int v = 0; v < n; ++v)
                        if (worst_D.out_adj[u] & (1ULL << v)) cout << "(" << u << "," << v << ") ";
                cout << "\n";
            }
        }
    }

    return 0;
}
