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

    void del_arc(int u, int v) {
        out_adj[u] &= ~(1ULL << v);
        in_adj[v] &= ~(1ULL << u);
    }

    bool has_arc(int u, int v) const {
        return (out_adj[u] >> v) & 1ULL;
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

    vector<uint64_t> all_qks(int limit = 1500) const {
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

ScarfResult run_scarf(int m, const vector<uint64_t>& qks, const vector<vector<int>>& pref_rank, int max_pivots = 100000) {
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

// Build T+ preference matrix using coordinated cyclic order sigma on V(T)
// mode 0: small|Q| + coordinated cyclic (sigma[k] - sigma[u]) mod m
// mode 1: small|Q| + local out-degree in T[N^+(u)] (smaller = preferred, i.e., loses more!) + coordinated cyclic
// mode 2: small|Q| + local out-degree in T[N^+(u)] (larger = preferred) + coordinated cyclic
vector<vector<int>> build_pref_tplus(const Digraph& T, const vector<uint64_t>& qks, const vector<int>& sigma, int mode) {
    int m = T.n;
    int n = 2 * m;
    int N = (int)qks.size();
    int total_cols = n + N;
    vector<vector<int>> pref(n, vector<int>(total_cols, 0));
    vector<int> qsize(N), qking(N, -1);
    uint64_t tmask = (1ULL << m) - 1;
    for (int q = 0; q < N; ++q) {
        qsize[q] = __builtin_popcountll(qks[q]);
        qking[q] = __builtin_ctzll(qks[q] & tmask);
    }

    for (int v = 0; v < n; ++v) {
        vector<int> containing, not_containing;
        for (int q = 0; q < N; ++q) {
            if (qks[q] & (1ULL << v)) containing.push_back(q);
            else not_containing.push_back(q);
        }
        int u = (v < m) ? v : (v - m);
        uint64_t out_u = T.out_adj[u];
        sort(containing.begin(), containing.end(), [&](int q1, int q2) {
            // Return true if q1 is WORSE than q2
            if (qsize[q1] != qsize[q2]) return qsize[q1] > qsize[q2];
            int k1 = qking[q1], k2 = qking[q2];
            if (k1 != k2) {
                if (mode == 1 || mode == 2) {
                    int d1 = __builtin_popcountll(T.out_adj[k1] & out_u);
                    int d2 = __builtin_popcountll(T.out_adj[k2] & out_u);
                    if (d1 != d2) return (mode == 1) ? (d1 > d2) : (d1 < d2);
                }
                int s1 = (sigma[k1] - sigma[u] + m) % m;
                int s2 = (sigma[k2] - sigma[u] + m) % m;
                if (s1 != s2) return s1 > s2;
            }
            return q1 > q2;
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
            if (qks[q] & (1ULL << v)) { containing.push_back(q); svec[q] = shifted_vec(qks[q], v, n); }
            else not_containing.push_back(q);
        }
        sort(containing.begin(), containing.end(), [&](int q1, int q2) {
            if (qsize[q1] != qsize[q2]) return qsize[q1] > qsize[q2];
            return svec[q1] > svec[q2];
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

int main() {
    mt19937 rng(20261204);

    cout << "=== PART A: Coordinated T+ Orders ===\n";
    for (int p : {7, 11}) {
        auto T = make_paley(p);
        auto D = make_plus(T);
        auto qks = D.all_qks(2000);
        int trials = (p == 7) ? 500 : 100;
        for (int mode : {0, 1, 2}) {
            int fails = 0;
            double min_sum = 1e9, max_p = 0.0;
            for (int t = 0; t < trials; ++t) {
                vector<int> sigma(p);
                iota(sigma.begin(), sigma.end(), 0);
                shuffle(sigma.begin(), sigma.end(), rng);
                auto pref = build_pref_tplus(T, qks, sigma, mode);
                auto res = run_scarf(2 * p, qks, pref);
                if (!res.ok || !res.verified) { cerr << "Scarf err!\n"; return 1; }
                if (res.sum_x < 2.0 - 1e-6) fails++;
                min_sum = min(min_sum, res.sum_x);
                max_p = max(max_p, res.max_p);
            }
            cout << "  Paley_" << p << "+ mode=" << mode << " (" << trials << " random sigma): fails=" << fails
                 << " min_sum=" << fixed << setprecision(5) << min_sum << " max_p=" << max_p << "\n";
        }
    }

    for (int m : {7, 8, 9}) {
        int trials = (m == 9) ? 150 : 300;
        for (int mode : {0, 1, 2}) {
            int fails = 0, tested = 0;
            double min_sum = 1e9, max_p = 0.0;
            for (int t = 0; t < trials; ++t) {
                Digraph T(m);
                for (int u = 0; u < m; ++u)
                    for (int v = u + 1; v < m; ++v)
                        if (rng() & 1) T.add_arc(u, v); else T.add_arc(v, u);
                if (!T.is_source_free()) continue;
                auto D = make_plus(T);
                auto qks = D.all_qks(1000);
                if (qks.empty()) continue;
                vector<int> sigma(m);
                iota(sigma.begin(), sigma.end(), 0);
                auto pref = build_pref_tplus(T, qks, sigma, mode);
                auto res = run_scarf(2 * m, qks, pref);
                if (!res.ok || !res.verified) continue;
                tested++;
                if (res.sum_x < 2.0 - 1e-6) fails++;
                min_sum = min(min_sum, res.sum_x);
                max_p = max(max_p, res.max_p);
            }
            cout << "  Random T+ m=" << m << " mode=" << mode << " (tested=" << tested << "): fails=" << fails
                 << " min_sum=" << min_sum << " max_p=" << max_p << "\n";
        }
    }

    cout << "\n=== PART B: Aggressive SA Attack on P4a_smallQ_cyclic_asc ===\n";
    for (int allow_digons : {0, 1}) {
        for (int n : {6, 7, 8, 9, 10}) {
            double global_min_sum = 1e9;
            Digraph best_D(n);
            int restarts = (n <= 8) ? 20 : 12;
            int steps = (n <= 8) ? 400 : 250;
            for (int r = 0; r < restarts; ++r) {
                // Start from random source-free digraph
                Digraph cur(n);
                for (int v = 0; v < n; ++v) {
                    int u = (v + 1 + rng() % (n - 1)) % n;
                    cur.add_arc(u, v);
                }
                for (int u = 0; u < n; ++u)
                    for (int v = u + 1; v < n; ++v) {
                        if (!allow_digons && (cur.has_arc(u, v) || cur.has_arc(v, u))) continue;
                        if (rng() % 3 == 0) {
                            if (rng() & 1) cur.add_arc(u, v); else cur.add_arc(v, u);
                        }
                    }
                auto qks = cur.all_qks(400);
                if (qks.empty()) continue;
                auto pref = build_pref_p4a(n, qks);
                auto res = run_scarf(n, qks, pref);
                if (!res.ok || !res.verified) continue;
                double cur_val = res.sum_x;
                if (cur_val < global_min_sum) { global_min_sum = cur_val; best_D = cur; }

                for (int s = 0; s < steps; ++s) {
                    Digraph nxt = cur;
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    if (!allow_digons) {
                        int state = (nxt.has_arc(u, v) ? 1 : 0) + (nxt.has_arc(v, u) ? 2 : 0);
                        int nstate = (state + 1 + rng() % 2) % 3;
                        nxt.del_arc(u, v); nxt.del_arc(v, u);
                        if (nstate == 1) nxt.add_arc(u, v);
                        else if (nstate == 2) nxt.add_arc(v, u);
                    } else {
                        if (nxt.has_arc(u, v)) nxt.del_arc(u, v);
                        else nxt.add_arc(u, v);
                    }
                    if (!nxt.is_source_free()) continue;
                    auto nqks = nxt.all_qks(400);
                    if (nqks.empty()) continue;
                    auto npref = build_pref_p4a(n, nqks);
                    auto nres = run_scarf(n, nqks, npref);
                    if (!nres.ok || !nres.verified) continue;
                    double nxt_val = nres.sum_x;
                    double temp = 0.25 * (1.0 - (double)s / steps) + 0.01;
                    if (nxt_val <= cur_val || ((double)(rng() % 10000) / 10000.0) < exp((cur_val - nxt_val) / temp)) {
                        cur = nxt;
                        cur_val = nxt_val;
                        if (cur_val < global_min_sum) { global_min_sum = cur_val; best_D = cur; }
                    }
                }
            }
            cout << "  SA P4a (digons=" << allow_digons << ", n=" << n << "): min_sum=" << fixed << setprecision(5) << global_min_sum
                 << (global_min_sum < 2.0 - 1e-6 ? "  <-- COUNTEREXAMPLE!" : "  (PASS)") << "\n";
            if (global_min_sum < 2.0 - 1e-6) {
                cout << "    Arcs: ";
                for (int u = 0; u < n; ++u)
                    for (int v = 0; v < n; ++v)
                        if (best_D.has_arc(u, v)) cout << "(" << u << "," << v << ") ";
                cout << "\n";
            }
        }
    }

    return 0;
}
