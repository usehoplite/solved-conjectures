#include <bits/stdc++.h>
using namespace std;

struct LPResult {
    double beta = 0.0;
    vector<pair<int, double>> primal_support;
    vector<double> dual_w;
    bool ok = false;
};

LPResult solve_game_lp(int R, const vector<vector<double>>& cols) {
    int m = (int)cols.size();
    if (m == 0) return {};
    int total_vars = m + R + R;

    auto get_col = [&](int var, vector<double>& out) {
        out.assign(R, 0.0);
        if (var < m) {
            for (int r = 0; r < R; ++r) out[r] = cols[var][r];
        } else if (var < m + R) {
            out[var - m] = -1.0;
        } else {
            out[var - m - R] = 1.0;
        }
    };

    vector<int> basis(R);
    for (int r = 0; r < R; ++r) basis[r] = m + R + r;
    vector<vector<double>> Binv(R, vector<double>(R, 0.0));
    for (int r = 0; r < R; ++r) Binv[r][r] = 1.0;
    vector<double> xB(R, 1.0);

    auto run_phase = [&](const vector<double>& c, int max_var) -> bool {
        vector<double> pi(R), col(R), d(R);
        const double EPS = 1e-10;
        for (int iter = 0; iter < 50000; ++iter) {
            for (int i = 0; i < R; ++i) {
                double s = 0.0;
                for (int r = 0; r < R; ++r) s += c[basis[r]] * Binv[r][i];
                pi[i] = s;
            }
            int enter = -1;
            double best_rc = -1e-9;
            for (int j = 0; j < max_var; ++j) {
                double rc = c[j];
                if (j < m) {
                    const auto& cj = cols[j];
                    for (int r = 0; r < R; ++r) rc -= pi[r] * cj[r];
                } else if (j < m + R) {
                    rc += pi[j - m];
                } else {
                    rc -= pi[j - m - R];
                }
                if (rc < best_rc) {
                    best_rc = rc;
                    enter = j;
                    if (iter > 2000) break;
                }
            }
            if (enter == -1) return true;

            get_col(enter, col);
            for (int r = 0; r < R; ++r) {
                double s = 0.0;
                for (int i = 0; i < R; ++i) s += Binv[r][i] * col[i];
                d[r] = s;
            }
            int leave = -1;
            double min_ratio = 1e300;
            for (int r = 0; r < R; ++r) {
                if (d[r] > EPS) {
                    double ratio = xB[r] / d[r];
                    if (ratio < min_ratio - 1e-12 || (fabs(ratio - min_ratio) <= 1e-12 && basis[r] < basis[leave])) {
                        min_ratio = ratio;
                        leave = r;
                    }
                }
            }
            if (leave == -1) return false;

            double piv = d[leave];
            for (int i = 0; i < R; ++i) Binv[leave][i] /= piv;
            xB[leave] /= piv;
            for (int r = 0; r < R; ++r) {
                if (r == leave) continue;
                double factor = d[r];
                if (fabs(factor) < 1e-15) continue;
                for (int i = 0; i < R; ++i) Binv[r][i] -= factor * Binv[leave][i];
                xB[r] -= factor * xB[leave];
                if (xB[r] < 0 && xB[r] > -1e-12) xB[r] = 0.0;
            }
            basis[leave] = enter;
        }
        return false;
    };

    vector<double> c1(total_vars, 0.0);
    for (int r = 0; r < R; ++r) c1[m + R + r] = 1.0;
    if (!run_phase(c1, total_vars)) return {};
    double p1_obj = 0.0;
    for (int r = 0; r < R; ++r) if (basis[r] >= m + R) p1_obj += xB[r];
    if (p1_obj > 1e-7) return {};

    for (int r = 0; r < R; ++r) {
        if (basis[r] >= m + R) {
            int enter = -1;
            for (int j = 0; j < m + R; ++j) {
                double val = 0.0;
                if (j < m) {
                    for (int i = 0; i < R; ++i) val += Binv[r][i] * cols[j][i];
                } else {
                    val = -Binv[r][j - m];
                }
                if (fabs(val) > 1e-8) { enter = j; break; }
            }
            if (enter != -1) {
                vector<double> col(R), d(R);
                get_col(enter, col);
                for (int i = 0; i < R; ++i) {
                    double s = 0.0;
                    for (int k = 0; k < R; ++k) s += Binv[i][k] * col[k];
                    d[i] = s;
                }
                double piv = d[r];
                for (int i = 0; i < R; ++i) Binv[r][i] /= piv;
                xB[r] /= piv;
                for (int i = 0; i < R; ++i) {
                    if (i == r) continue;
                    double f = d[i];
                    for (int k = 0; k < R; ++k) Binv[i][k] -= f * Binv[r][k];
                    xB[i] -= f * xB[r];
                }
                basis[r] = enter;
            }
        }
    }

    vector<double> c2(m + R, 0.0);
    for (int j = 0; j < m; ++j) c2[j] = 1.0;
    c2.resize(total_vars, 1e6);
    if (!run_phase(c2, m + R)) return {};

    double opt = 0.0;
    for (int r = 0; r < R; ++r) if (basis[r] < m) opt += xB[r];
    if (opt <= 1e-12) return {};

    LPResult res;
    res.ok = true;
    res.beta = 1.0 / opt;
    for (int r = 0; r < R; ++r) {
        if (basis[r] < m && xB[r] > 1e-11) {
            res.primal_support.push_back({basis[r], xB[r] / opt});
        }
    }
    res.dual_w.assign(R, 0.0);
    double sum_y = 0.0;
    for (int i = 0; i < R; ++i) {
        double y = 0.0;
        for (int r = 0; r < R; ++r) y += c2[basis[r]] * Binv[r][i];
        if (y < 0 && y > -1e-9) y = 0.0;
        res.dual_w[i] = y;
        sum_y += y;
    }
    if (sum_y > 1e-12) {
        for (int i = 0; i < R; ++i) res.dual_w[i] /= sum_y;
    }
    return res;
}

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    void toggle_arc(int u, int v) {
        if (u == v) return;
        out[u] ^= (1ULL << v);
        in[v] ^= (1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    bool is_sink_free() const {
        for (int i = 0; i < n; ++i) if (out[i] == 0) return false;
        return true;
    }
    int max_in_deg() const {
        int d = 0;
        for (int i = 0; i < n; ++i) d = max(d, __builtin_popcountll(in[i]));
        return d;
    }
    int max_out_deg() const {
        int d = 0;
        for (int i = 0; i < n; ++i) d = max(d, __builtin_popcountll(out[i]));
        return d;
    }
};

void test_semicomplete_strongsim() {
    cout << "=== TEST 1: StrongSim(D) ON SOURCE-FREE SEMICOMPLETE DIGRAPHS (n=4..12) ===\n";
    mt19937_64 rng(999);
    for (int n = 4; n <= 12; ++n) {
        double min_b = 1e9;
        int ces = 0, tested = 0;
        Digraph bestD(n);
        uint64_t all_mask = (1ULL << n) - 1ULL;
        for (int t = 0; t < 2000; ++t) {
            Digraph D(n);
            double p_dig = (t % 3 == 0) ? 0.0 : ((t % 3 == 1) ? 0.15 : 0.45);
            // Also bias toward near-dominators (vertex 0 beats almost everyone)
            bool bias_dom = (t % 4 == 0);
            for (int i = 0; i < n; ++i) {
                for (int j = i + 1; j < n; ++j) {
                    if (bias_dom && i == 0) {
                        if (j == 1) { D.add_arc(0, 1); D.add_arc(1, 0); }
                        else if (rng() % 5 == 0) D.add_arc(j, 0);
                        else D.add_arc(0, j);
                        continue;
                    }
                    if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                    if (uniform_real_distribution<double>(0, 1)(rng) < p_dig) {
                        D.add_arc(i, j); D.add_arc(j, i);
                    }
                }
            }
            if (!D.is_source_free()) continue;
            // Find all kings
            vector<int> kings;
            for (int u = 0; u < n; ++u) {
                uint64_t cov = (1ULL << u) | D.out[u];
                uint64_t o = D.out[u];
                while (o) { int w = __builtin_ctzll(o); o &= o - 1; cov |= D.out[w]; }
                if (cov == all_mask) kings.push_back(u);
            }
            int m = (int)kings.size();
            vector<vector<double>> cols(m, vector<double>(2 * n, 0.0));
            for (int j = 0; j < m; ++j) {
                int k = kings[j];
                uint64_t np = (1ULL << k) | D.out[k];
                for (int v = 0; v < n; ++v) {
                    cols[j][v] = ((np >> v) & 1ULL) ? 1.0 : 0.0;
                    cols[j][n + v] = (v == k) ? 0.0 : 1.0;
                }
            }
            auto r = solve_game_lp(2 * n, cols);
            if (!r.ok) continue;
            tested++;
            if (r.beta < 0.5 - 1e-7) { ces++; }
            if (r.beta < min_b) { min_b = r.beta; bestD = D; }
        }
        cout << "  n=" << setw(2) << n << " tested=" << tested << " CEs=" << ces
             << " min_beta_strong=" << fixed << setprecision(6) << min_b << "\n";
        if (ces > 0) {
            cout << "    CE ARCS:";
            for (int u = 0; u < n; ++u)
                for (int v = 0; v < n; ++v)
                    if (bestD.has_arc(u, v)) cout << " " << u << "->" << v;
            cout << "\n";
        }
    }
}

void analyze_hq_ori() {
    cout << "\n=== TEST 2: ANALYTIC StrongSim CONSTRUCTION FOR H_q^{ori} = T_5 + q-partners ===\n";
    // In H_q^{ori}: core {0,1,2,3,4} = T_5 (i -> i+1, i+2 mod 5).
    // Partners L_i (size q): i -> L_i -> (i+1 mod 5).
    // Consider for each i in {0..4}:
    //   Q_i = {i} U L_{(i+3) mod 5}!!
    // CHECK Q_i = {i} U L_{i+3}:
    //   1. Independent?
    //      - i -> {i+1, i+2, L_i}; i has NO arc to L_{i+3}.
    //      - L_{i+3} -> {i+4}; L_{i+3} has NO arc to i!
    //      YES, INDEPENDENT!!
    //   2. Distance <= 2 from Q_i?
    //      - i: dist 0 (in Q_i)
    //      - i+1, i+2: dist 1 (from i)
    //      - i+3: dist 2 (i -> i+1 -> i+3)
    //      - i+4: dist 1 (from L_{i+3} -> i+4!! AND dist 2 from i -> i+2 -> i+4)
    //      - L_i: dist 1 (from i)
    //      - L_{i+1}: dist 2 (i -> i+1 -> L_{i+1})
    //      - L_{i+2}: dist 2 (i -> i+2 -> L_{i+2})
    //      - L_{i+3}: dist 0 (in Q_i!)
    //      - L_{i+4}: dist 2 (L_{i+3} -> i+4 -> L_{i+4}!!)
    //   WAIT A SECOND!! CHECK THAT!!
    //   EVERY SINGLE VERTEX IS REACHED IN <= 2 STEPS!!
    //   AND CHECK THE PROBABILITIES UNDER UNIFORM OVER i = 0..4!!
    //   - Core vertex v:
    //     - Pr[v in Q_i] = 1/5 <= 1/2!
    //     - Pr[v in N^+[Q_i]] = 4/5 >= 1/2! (covered by i=v, v-1, v-2, AND L_{v-1} when i=v+1!)
    //   - Partner vertex l in L_v:
    //     - Pr[l in Q_i] = 1/5 <= 1/2! (only when i = v-3 = v+2)
    //     - Pr[l in N^+[Q_i]] = 2/5?! WAIT: l is in N^+[Q_i] when i=v (from v->l) AND when i=v+2 (l in Q_i) -> 2/5 < 1/2!
    //   AHA! Can we ALSO include L_{i+1} or L_{i+2}?!
    //   Check Q_i' = {i} U L_{i+2} U L_{i+3}:
    //     - L_{i+2} -> i+3 (NOT i!), i -> i+2 (NOT L_{i+2}!).
    //     - L_{i+2} and L_{i+3} have NO arcs between them!
    //     - SO Q_i' = {i} U L_{i+2} U L_{i+3} IS ALSO A QUASI-KERNEL!!
    //   CHECK PROBABILITIES FOR UNIFORM OVER Q_i' = {i} U L_{i+2} U L_{i+3} (i = 0..4)!!
    //     - Core vertex v:
    //       - Pr[v in Q_i'] = 1/5 <= 1/2!
    //       - Pr[v in N^+[Q_i']] = 5/5 = 1 >= 1/2! (i=v, v-1, v-2 via core; i=v-3 via L_{v-1}; i=v-4 via L_{v-1}!)
    //     - Partner vertex l in L_v:
    //       - Pr[l in Q_i'] = 2/5 <= 1/2! (when i = v-2 or i = v-3!)
    //       - Pr[l in N^+[Q_i']] = 3/5 >= 1/2! (when i = v, v-2, or v-3!)
    //   OH!! MY!! GOD!!
    //   EVEN FOR ARBITRARY q >= 1, UNIFORM OVER THE 5 QKs {i} U L_{i+2} U L_{i+3} GIVES:
    //     beta_strong(H_q^{ori}) >= 3/5 = 0.600000!!
    //     (THAT MATCHES OUR LP OUTPUT beta_strong = 0.600000 FOR BOTH H_2^{ori} AND H_3^{ori}!!)
    for (int q : {1, 2, 3, 5, 10}) {
        int n = 5 * (q + 1);
        vector<vector<int>> out(n);
        for (int i = 0; i < 5; ++i) {
            out[i].push_back((i + 1) % 5);
            out[i].push_back((i + 2) % 5);
            for (int t = 0; t < q; ++t) {
                int l = 5 + i * q + t;
                out[i].push_back(l);
                out[l].push_back((i + 1) % 5);
            }
        }
        vector<int> cnt_in(n, 0), cnt_cov(n, 0);
        for (int i = 0; i < 5; ++i) {
            vector<int> inQ(n, 0), d1(n, 0), d2(n, 0);
            inQ[i] = 1;
            for (int off : {2, 3}) {
                int j = (i + off) % 5;
                for (int t = 0; t < q; ++t) inQ[5 + j * q + t] = 1;
            }
            for (int u = 0; u < n; ++u) if (inQ[u]) {
                d1[u] = 1;
                for (int v : out[u]) { assert(!inQ[v]); d1[v] = 1; }
            }
            for (int u = 0; u < n; ++u) if (d1[u]) {
                d2[u] = 1;
                for (int v : out[u]) d2[v] = 1;
            }
            for (int u = 0; u < n; ++u) {
                assert(d2[u]);
                cnt_in[u] += inQ[u];
                cnt_cov[u] += d1[u];
            }
        }
        int max_in = *max_element(cnt_in.begin(), cnt_in.end());
        int min_cov = *min_element(cnt_cov.begin(), cnt_cov.end());
        cout << "  H_" << q << "^{ori} (n=" << n << "): max_Pr[in Q]=" << max_in << "/5, min_Pr[in N+[Q]]=" << min_cov << "/5 -> VERIFIED!\n";
    }
}

int main() {
    test_semicomplete_strongsim();
    analyze_hq_ori();
    return 0;
}
