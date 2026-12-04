#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    string name;
    vector<uint64_t> out_adj;
    vector<uint64_t> in_adj;

    Digraph(int n_, string name_ = "") : n(n_), name(name_), out_adj(n_, 0), in_adj(n_, 0) {}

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
        uint64_t res = S;
        uint64_t tmp = S;
        while (tmp) {
            int u = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            res |= out_adj[u];
        }
        return res;
    }

    uint64_t Npp_closed(uint64_t S) const {
        return Nplus_closed(Nplus_closed(S));
    }

    uint64_t Nminus_closed(uint64_t S) const {
        uint64_t res = S;
        uint64_t tmp = S;
        while (tmp) {
            int u = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            res |= in_adj[u];
        }
        return res;
    }

    uint64_t Nmm_closed(uint64_t S) const {
        return Nminus_closed(Nminus_closed(S));
    }

    vector<uint64_t> all_qks() const {
        uint64_t full = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
        vector<uint64_t> undir(n, 0);
        for (int u = 0; u < n; ++u) undir[u] = out_adj[u] | in_adj[u];

        vector<uint64_t> qks;
        function<void(int, uint64_t, uint64_t)> dfs = [&](int idx, uint64_t cur, uint64_t forbidden) {
            if (idx == n) {
                if (cur != 0 && Npp_closed(cur) == full) {
                    qks.push_back(cur);
                }
                return;
            }
            if (!(forbidden & (1ULL << idx))) {
                dfs(idx + 1, cur | (1ULL << idx), forbidden | undir[idx]);
            }
            dfs(idx + 1, cur, forbidden);
        };
        dfs(0, 0, 0);
        return qks;
    }
};

struct ScarfResult {
    bool ok;
    double sum_x;
    double max_p;
    int pivots;
    vector<pair<int, double>> support;
    bool verified_dominating;
};

ScarfResult run_scarf(int m, const vector<uint64_t>& qks, const vector<vector<int>>& pref_rank, int max_pivots = 500000) {
    int N = (int)qks.size();
    int total_cols = m + N;

    vector<int> B(m);
    vector<char> in_B(total_cols, 0);
    for (int i = 0; i < m; ++i) {
        B[i] = i;
        in_B[i] = 1;
    }

    vector<vector<double>> Binv(m, vector<double>(m, 0.0));
    for (int i = 0; i < m; ++i) Binv[i][i] = 1.0;

    vector<int> O(m);
    vector<char> in_O(total_cols, 0);
    for (int i = 1; i < m; ++i) {
        O[i] = i;
        in_O[i] = 1;
    }
    int j_star = -1;
    int best_val = -1;
    for (int j = 0; j < total_cols; ++j) {
        if (in_O[j]) continue;
        if (pref_rank[0][j] > best_val) {
            best_val = pref_rank[0][j];
            j_star = j;
        }
    }
    O[0] = j_star;
    in_O[j_star] = 1;

    vector<int> row_min_col(m);
    for (int i = 0; i < m; ++i) {
        int best_k = O[0];
        for (int t = 1; t < m; ++t) {
            if (pref_rank[i][O[t]] < pref_rank[i][best_k]) best_k = O[t];
        }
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
            uint64_t mask = qks[enter_col - m];
            uint64_t tmp = mask;
            while (tmp) {
                int r = __builtin_ctzll(tmp);
                tmp &= tmp - 1;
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

        if (leave_pos == -1) {
            cerr << "DEBUG fail: leave_pos == -1 at piv=" << pivots << " enter_col=" << enter_col << "\n";
            return {false, 0.0, 1.0, pivots, {}, false};
        }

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
            for (int c = 0; c < m; ++c) {
                Binv[i][c] -= factor * Binv[leave_pos][c];
            }
        }

        if (!in_O[leave_col]) {
            break;
        }

        in_O[leave_col] = 0;
        int pos_in_O = -1;
        for (int t = 0; t < m; ++t) {
            if (O[t] == leave_col) { pos_in_O = t; break; }
        }
        int i_r = -1;
        for (int i = 0; i < m; ++i) {
            if (row_min_col[i] == leave_col) { i_r = i; break; }
        }
        int u = -1;
        int best_u_val = INT_MAX;
        for (int t = 0; t < m; ++t) {
            if (t == pos_in_O) continue;
            int col = O[t];
            if (pref_rank[i_r][col] < best_u_val) {
                best_u_val = pref_rank[i_r][col];
                u = col;
            }
        }
        int i_u = -1;
        for (int i = 0; i < m; ++i) {
            if (i != i_r && row_min_col[i] == u) { i_u = i; break; }
        }
        vector<int> min_val_excl(m);
        for (int i = 0; i < m; ++i) {
            if (i == i_r) min_val_excl[i] = pref_rank[i][u];
            else min_val_excl[i] = pref_rank[i][row_min_col[i]];
        }
        int j_new = -1;
        int best_iu_val = -1;
        for (int j = 0; j < total_cols; ++j) {
            if (in_O[j] || j == leave_col) continue;
            if (pref_rank[i_u][j] <= best_iu_val) continue;
            bool ok_j = true;
            for (int i = 0; i < m; ++i) {
                if (i == i_u) continue;
                if (pref_rank[i][j] <= min_val_excl[i]) { ok_j = false; break; }
            }
            if (ok_j) {
                best_iu_val = pref_rank[i_u][j];
                j_new = j;
            }
        }
        if (j_new == -1) {
            cerr << "DEBUG fail: j_new == -1 at piv=" << pivots << " leave_col=" << leave_col << " i_r=" << i_r << " u=" << u << " i_u=" << i_u << "\n";
            return {false, 0.0, 1.0, pivots, {}, false};
        }
        O[pos_in_O] = j_new;
        in_O[j_new] = 1;
        row_min_col[i_r] = u;
        row_min_col[i_u] = j_new;
        if (in_B[j_new]) {
            break;
        }
        enter_col = j_new;
    }

    if (pivots >= max_pivots) {
        return {false, 0.0, 1.0, pivots, {}, false};
    }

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
                int r = __builtin_ctzll(mask);
                mask &= mask - 1;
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
            int v = __builtin_ctzll(mask);
            mask &= mask - 1;
            if (fabs(row_sum[v] - 1.0) > 1e-6) continue;
            bool all_ge = true;
            for (auto& [sq, sval] : supp) {
                if (qks[sq] & (1ULL << v)) {
                    if (pref_rank[v][m + sq] < pref_rank[v][m + q]) {
                        all_ge = false;
                        break;
                    }
                }
            }
            if (all_ge) { q_dom = true; break; }
        }
        if (!q_dom) { dom_ok = false; break; }
    }

    return {true, sum_x, max_p, pivots, supp, dom_ok};
}

vector<vector<int>> build_pref_matrix(int n, const vector<uint64_t>& qks,
                                      function<bool(int, int, int)> more_preferred) {
    int N = (int)qks.size();
    int total_cols = n + N;
    vector<vector<int>> pref(n, vector<int>(total_cols, 0));

    for (int v = 0; v < n; ++v) {
        vector<int> containing;
        vector<int> not_containing;
        for (int q = 0; q < N; ++q) {
            if (qks[q] & (1ULL << v)) containing.push_back(q);
            else not_containing.push_back(q);
        }
        sort(containing.begin(), containing.end(), [&](int q1, int q2) {
            if (more_preferred(v, q1, q2)) return false;
            if (more_preferred(v, q2, q1)) return true;
            return q1 < q2;
        });

        pref[v][v] = 0;
        for (int idx = 0; idx < (int)containing.size(); ++idx) {
            pref[v][n + containing[idx]] = idx + 1;
        }
        int base_not = N + 1;
        for (int idx = 0; idx < (int)not_containing.size(); ++idx) {
            pref[v][n + not_containing[idx]] = base_not + idx;
        }
        int base_slack = 2 * N + 1;
        int sc = 0;
        for (int k = 0; k < n; ++k) {
            if (k == v) continue;
            pref[v][k] = base_slack + (sc++);
        }
    }
    return pref;
}

vector<int> shifted_vec(uint64_t mask, int v, int n) {
    vector<int> res;
    uint64_t tmp = mask & ~(1ULL << v);
    while (tmp) {
        int u = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        res.push_back((u - v + n) % n);
    }
    sort(res.begin(), res.end());
    return res;
}

Digraph make_paley(int p) {
    Digraph D(p, "Paley_" + to_string(p));
    set<int> qr;
    for (int x = 1; x < p; ++x) qr.insert((x * x) % p);
    for (int u = 0; u < p; ++u)
        for (int d : qr)
            D.add_arc(u, (u + d) % p);
    return D;
}

Digraph make_plus(const Digraph& H) {
    int m = H.n;
    Digraph D(2 * m, H.name + "+");
    for (int u = 0; u < m; ++u) {
        for (int v = 0; v < m; ++v) {
            if (H.out_adj[u] & (1ULL << v)) D.add_arc(u, v);
        }
        D.add_arc(u, m + u);
    }
    return D;
}

Digraph make_circulant(int n, vector<int> steps, string name) {
    Digraph D(n, name);
    for (int u = 0; u < n; ++u)
        for (int s : steps)
            D.add_arc(u, (u + s) % n);
    return D;
}

int count_dominating_single_qks(int n, const vector<uint64_t>& qks, const vector<vector<int>>& pref) {
    int N = (int)qks.size();
    int bad = 0;
    for (int q = 0; q < N; ++q) {
        bool is_dom = true;
        for (int q2 = 0; q2 < N; ++q2) {
            uint64_t inter = qks[q] & qks[q2];
            bool dom_q2 = false;
            while (inter) {
                int v = __builtin_ctzll(inter);
                inter &= inter - 1;
                if (pref[v][n + q] >= pref[v][n + q2]) {
                    dom_q2 = true;
                    break;
                }
            }
            if (!dom_q2) { is_dom = false; break; }
        }
        if (is_dom) bad++;
    }
    return bad;
}

void test_graph(const Digraph& D) {
    auto qks = D.all_qks();
    int n = D.n;
    int N = (int)qks.size();

    vector<vector<int>> dist_out(n, vector<int>(n, n + 1));
    vector<vector<int>> dist_in(n, vector<int>(n, n + 1));
    for (int s = 0; s < n; ++s) {
        dist_out[s][s] = 0;
        queue<int> q; q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            uint64_t adj = D.out_adj[u];
            while (adj) {
                int w = __builtin_ctzll(adj); adj &= adj - 1;
                if (dist_out[s][w] > dist_out[s][u] + 1) {
                    dist_out[s][w] = dist_out[s][u] + 1;
                    q.push(w);
                }
            }
        }
        dist_in[s][s] = 0;
        q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            uint64_t adj = D.in_adj[u];
            while (adj) {
                int w = __builtin_ctzll(adj); adj &= adj - 1;
                if (dist_in[s][w] > dist_in[s][u] + 1) {
                    dist_in[s][w] = dist_in[s][u] + 1;
                    q.push(w);
                }
            }
        }
    }

    vector<int> qsize(N);
    for (int q = 0; q < N; ++q) qsize[q] = __builtin_popcountll(qks[q]);
    vector<uint64_t> v_npp(n), v_nmm(n);
    for (int v = 0; v < n; ++v) {
        v_npp[v] = D.Npp_closed(1ULL << v);
        v_nmm[v] = D.Nmm_closed(1ULL << v);
    }

    struct Rule {
        string name;
        function<bool(int, int, int)> cmp;
    };

    vector<Rule> rules;

    rules.push_back({"Global_smallQ", [&](int v, int q1, int q2) {
        if (qsize[q1] != qsize[q2]) return qsize[q1] < qsize[q2];
        return q1 < q2;
    }});

    rules.push_back({"P1a_few_Nminus_cov1", [&](int v, int q1, int q2) {
        int c1 = __builtin_popcountll(D.Nplus_closed(qks[q1] & ~(1ULL << v)) & D.in_adj[v]);
        int c2 = __builtin_popcountll(D.Nplus_closed(qks[q2] & ~(1ULL << v)) & D.in_adj[v]);
        if (c1 != c2) return c1 < c2;
        if (qsize[q1] != qsize[q2]) return qsize[q1] < qsize[q2];
        return shifted_vec(qks[q1], v, n) < shifted_vec(qks[q2], v, n);
    }});

    rules.push_back({"P1b_more_Nminus_cov1", [&](int v, int q1, int q2) {
        int c1 = __builtin_popcountll(D.Nplus_closed(qks[q1] & ~(1ULL << v)) & D.in_adj[v]);
        int c2 = __builtin_popcountll(D.Nplus_closed(qks[q2] & ~(1ULL << v)) & D.in_adj[v]);
        if (c1 != c2) return c1 > c2;
        if (qsize[q1] != qsize[q2]) return qsize[q1] < qsize[q2];
        return shifted_vec(qks[q1], v, n) < shifted_vec(qks[q2], v, n);
    }});

    rules.push_back({"P2a_cyclic_lex_asc", [&](int v, int q1, int q2) {
        return shifted_vec(qks[q1], v, n) < shifted_vec(qks[q2], v, n);
    }});

    rules.push_back({"P2b_outdist_lex", [&](int v, int q1, int q2) {
        auto get_vec = [&](int q) {
            vector<pair<int,int>> res;
            uint64_t tmp = qks[q] & ~(1ULL << v);
            while (tmp) {
                int u = __builtin_ctzll(tmp); tmp &= tmp - 1;
                res.push_back({dist_out[v][u], (u - v + n) % n});
            }
            sort(res.begin(), res.end());
            return res;
        };
        return get_vec(q1) < get_vec(q2);
    }});

    rules.push_back({"P3a_min_Npp_cap", [&](int v, int q1, int q2) {
        int c1 = __builtin_popcountll(qks[q1] & v_npp[v]);
        int c2 = __builtin_popcountll(qks[q2] & v_npp[v]);
        if (c1 != c2) return c1 < c2;
        if (qsize[q1] != qsize[q2]) return qsize[q1] < qsize[q2];
        return shifted_vec(qks[q1], v, n) < shifted_vec(qks[q2], v, n);
    }});

    rules.push_back({"P3b_min_Nmm_cap", [&](int v, int q1, int q2) {
        int c1 = __builtin_popcountll(qks[q1] & v_nmm[v]);
        int c2 = __builtin_popcountll(qks[q2] & v_nmm[v]);
        if (c1 != c2) return c1 < c2;
        if (qsize[q1] != qsize[q2]) return qsize[q1] < qsize[q2];
        return shifted_vec(qks[q1], v, n) < shifted_vec(qks[q2], v, n);
    }});

    rules.push_back({"P4a_smallQ_cyclic_asc", [&](int v, int q1, int q2) {
        if (qsize[q1] != qsize[q2]) return qsize[q1] < qsize[q2];
        return shifted_vec(qks[q1], v, n) < shifted_vec(qks[q2], v, n);
    }});

    rules.push_back({"P4b_smallQ_cyclic_desc", [&](int v, int q1, int q2) {
        if (qsize[q1] != qsize[q2]) return qsize[q1] < qsize[q2];
        return shifted_vec(qks[q1], v, n) > shifted_vec(qks[q2], v, n);
    }});

    rules.push_back({"P4c_smallQ_outdist", [&](int v, int q1, int q2) {
        if (qsize[q1] != qsize[q2]) return qsize[q1] < qsize[q2];
        auto get_vec = [&](int q) {
            vector<pair<int,int>> res;
            uint64_t tmp = qks[q] & ~(1ULL << v);
            while (tmp) {
                int u = __builtin_ctzll(tmp); tmp &= tmp - 1;
                res.push_back({dist_out[v][u], (u - v + n) % n});
            }
            sort(res.begin(), res.end());
            return res;
        };
        return get_vec(q1) < get_vec(q2);
    }});

    cout << "=== " << D.name << " (n=" << n << ", |Q(D)|=" << N << ") ===\n";
    for (auto& r : rules) {
        auto pref = build_pref_matrix(n, qks, r.cmp);
        int dom1 = count_dominating_single_qks(n, qks, pref);
        auto res = run_scarf(n, qks, pref);
        cout << "  " << setw(24) << left << r.name
             << " | dom1=" << setw(2) << dom1
             << " | ok=" << res.ok << " ver=" << res.verified_dominating
             << " | sum_x=" << fixed << setprecision(5) << res.sum_x
             << " | maxP=" << res.max_p
             << " | |supp|=" << res.support.size()
             << " | piv=" << res.pivots << "\n";
    }
}

int main() {
    auto paley7 = make_paley(7);
    auto gkty14 = make_plus(paley7);
    gkty14.name = "GKTY-14 (Paley7+)";
    test_graph(gkty14);

    auto paley11 = make_paley(11);
    auto paley11_plus = make_plus(paley11);
    test_graph(paley11_plus);

    auto c9 = make_circulant(9, {1, 4}, "C_9(1,4)");
    test_graph(c9);

    auto c9_plus = make_plus(c9);
    test_graph(c9_plus);

    return 0;
}
