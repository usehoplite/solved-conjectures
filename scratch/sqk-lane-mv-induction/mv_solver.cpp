#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out;
    vector<uint64_t> in;

    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}

    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }

    void remove_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
    }

    bool has_arc(int u, int v) const {
        return (out[u] >> v) & 1ULL;
    }

    void enum_qks(uint64_t sub, vector<uint64_t>& qks) const {
        qks.clear();
        if (sub == 0) {
            qks.push_back(0);
            return;
        }
        int verts[64];
        int m = 0;
        uint64_t tmp = sub;
        while (tmp) {
            int u = __builtin_ctzll(tmp);
            verts[m++] = u;
            tmp &= tmp - 1;
        }

        uint64_t n1[64], n2[64], adj[64];
        for (int i = 0; i < m; ++i) {
            int u = verts[i];
            uint64_t o = (out[u] & sub);
            n1[i] = o | (1ULL << u);
            uint64_t o2 = n1[i];
            uint64_t t = o;
            while (t) {
                int w = __builtin_ctzll(t);
                o2 |= (out[w] & sub);
                t &= t - 1;
            }
            n2[i] = o2;
            adj[i] = ((out[u] | in[u]) & sub) | (1ULL << u);
        }

        uint64_t dom_by[64];
        for (int i = 0; i < m; ++i) {
            uint64_t dm = 0;
            uint64_t ubit = 1ULL << verts[i];
            for (int j = 0; j < m; ++j) {
                if (n2[j] & ubit) dm |= (1ULL << j);
            }
            dom_by[i] = dm;
        }
        uint64_t local_adj[64], local_n2[64];
        for (int i = 0; i < m; ++i) {
            uint64_t la = 0, ln2 = 0;
            for (int j = 0; j < m; ++j) {
                uint64_t b = 1ULL << verts[j];
                if (adj[i] & b) la |= (1ULL << j);
                if (n2[i] & b) ln2 |= (1ULL << j);
            }
            local_adj[i] = la;
            local_n2[i] = ln2;
        }

        uint64_t all_local = (m == 64) ? ~0ULL : ((1ULL << m) - 1ULL);

        auto dfs = [&](auto&& self, uint64_t chosen_global, uint64_t covered_local, uint64_t cands_local) -> void {
            if (covered_local == all_local) {
                qks.push_back(chosen_global);
                uint64_t rem = cands_local;
                while (rem) {
                    int idx = __builtin_ctzll(rem);
                    rem &= rem - 1;
                    self(self, chosen_global | (1ULL << verts[idx]), all_local, rem & ~local_adj[idx]);
                }
                return;
            }
            uint64_t uncov = all_local & ~covered_local;
            int best_cnt = 100;
            uint64_t best_dom = 0;
            uint64_t t = uncov;
            while (t) {
                int u = __builtin_ctzll(t);
                t &= t - 1;
                uint64_t d = dom_by[u] & cands_local;
                int c = __builtin_popcountll(d);
                if (c == 0) return;
                if (c < best_cnt) {
                    best_cnt = c;
                    best_dom = d;
                    if (c == 1) break;
                }
            }
            uint64_t cur_cands = cands_local;
            uint64_t d = best_dom;
            while (d) {
                int idx = __builtin_ctzll(d);
                d &= d - 1;
                self(self, chosen_global | (1ULL << verts[idx]),
                     covered_local | local_n2[idx],
                     cur_cands & ~local_adj[idx]);
                cur_cands &= ~(1ULL << idx);
            }
        };

        dfs(dfs, 0ULL, 0ULL, all_local);
    }

    bool is_qk_of_D(uint64_t Q) const {
        uint64_t n1 = Q;
        uint64_t t = Q;
        while (t) {
            int u = __builtin_ctzll(t);
            t &= t - 1;
            if (out[u] & Q) return false;
            n1 |= out[u];
        }
        uint64_t n2 = n1;
        t = n1 & ~Q;
        while (t) {
            int w = __builtin_ctzll(t);
            t &= t - 1;
            n2 |= out[w];
        }
        uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
        return n2 == all;
    }

    uint64_t closed_out(uint64_t S) const {
        uint64_t res = S;
        uint64_t t = S;
        while (t) {
            int u = __builtin_ctzll(t);
            t &= t - 1;
            res |= out[u];
        }
        return res;
    }
};

double compute_val(int m, const vector<uint64_t>& raw_sets) {
    if (m == 0 || raw_sets.empty()) return 0.0;

    uint64_t all_m = (m == 64) ? ~0ULL : ((1ULL << m) - 1ULL);
    uint64_t uni = 0;
    for (uint64_t s : raw_sets) {
        if (s == all_m) return 1.0;
        uni |= s;
    }
    if (uni != all_m) return 0.0;

    vector<uint64_t> sets = raw_sets;
    sort(sets.begin(), sets.end(), [](uint64_t a, uint64_t b) {
        int pa = __builtin_popcountll(a), pb = __builtin_popcountll(b);
        if (pa != pb) return pa > pb;
        return a > b;
    });
    sets.erase(unique(sets.begin(), sets.end()), sets.end());
    vector<uint64_t> max_sets;
    for (uint64_t s : sets) {
        bool dom = false;
        for (uint64_t t : max_sets) {
            if ((s & t) == s) { dom = true; break; }
        }
        if (!dom) max_sets.push_back(s);
    }

    int k = (int)max_sets.size();
    vector<vector<double>> T(k + 1, vector<double>(m + 1, 0.0));
    for (int i = 0; i < k; ++i) {
        for (int j = 0; j < m; ++j) {
            if ((max_sets[i] >> j) & 1ULL) T[i][j] = 1.0;
        }
        T[i][m] = 1.0;
    }
    for (int j = 0; j < m; ++j) T[k][j] = 1.0;
    T[k][m] = 0.0;

    vector<int> B(k), N(m);
    iota(N.begin(), N.end(), 0);
    iota(B.begin(), B.end(), m);

    const double EPS = 1e-11;
    for (int iter = 0; iter < 50000; ++iter) {
        int enter = -1;
        for (int j = 0; j < m; ++j) {
            if (T[k][j] > EPS) {
                if (enter == -1 || N[j] < N[enter]) enter = j;
            }
        }
        if (enter == -1) break;

        int leave = -1;
        double best_ratio = 1e300;
        for (int i = 0; i < k; ++i) {
            if (T[i][enter] > EPS) {
                double ratio = T[i][m] / T[i][enter];
                if (ratio < best_ratio - EPS ||
                    (fabs(ratio - best_ratio) <= EPS && (leave == -1 || B[i] < B[leave]))) {
                    best_ratio = ratio;
                    leave = i;
                }
            }
        }
        if (leave == -1) return 0.0;

        double piv = T[leave][enter];
        double inv_piv = 1.0 / piv;
        for (int j = 0; j <= m; ++j) {
            if (j != enter) T[leave][j] *= inv_piv;
        }
        T[leave][enter] = inv_piv;

        for (int i = 0; i <= k; ++i) {
            if (i == leave) continue;
            double factor = T[i][enter];
            if (fabs(factor) < 1e-15) continue;
            for (int j = 0; j <= m; ++j) {
                if (j != enter) T[i][j] -= factor * T[leave][j];
            }
            T[i][enter] = -factor * inv_piv;
        }
        swap(B[leave], N[enter]);
    }

    double opt = -T[k][m];
    if (opt <= EPS) return 1.0;
    return 1.0 / opt;
}

struct VertexEval {
    int v;
    int m_size;
    int num_qks_mv;
    int num_bad_total;
    int num_bad_type1;
    int num_bad_type2;
    double val_total;
    double val_type1;
    bool h1_weight_ok;
    bool h1_full_ok;
};

VertexEval eval_vertex(const Digraph& D, const vector<double>& f, int v) {
    VertexEval res;
    res.v = v;
    double fV = 0.0;
    for (int u = 0; u < D.n; ++u) fV += f[u];

    uint64_t all = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1ULL);
    uint64_t np = D.out[v] | (1ULL << v);
    uint64_t nm_only = D.in[v] & ~np;
    uint64_t mv = all & ~(np | D.in[v]);

    double f_np = 0.0, f_nm_only = 0.0;
    for (int u = 0; u < D.n; ++u) {
        if ((np >> u) & 1ULL) f_np += f[u];
        if ((nm_only >> u) & 1ULL) f_nm_only += f[u];
    }
    res.h1_weight_ok = (f_np + 1e-12 >= f_nm_only);

    int m = __builtin_popcountll(mv);
    res.m_size = m;

    if (m == 0) {
        bool qk_ok = D.is_qk_of_D(1ULL << v);
        bool wt_ok = (f_np + 1e-12 >= fV * 0.5);
        res.num_qks_mv = 1;
        res.num_bad_type1 = qk_ok ? 0 : 1;
        res.num_bad_type2 = wt_ok ? 0 : 1;
        res.num_bad_total = (qk_ok && wt_ok) ? 0 : 1;
        res.val_type1 = qk_ok ? 0.0 : 1.0;
        res.val_total = (qk_ok && wt_ok) ? 0.0 : 1.0;
        res.h1_full_ok = res.h1_weight_ok && qk_ok;
        return res;
    }

    int mv_idx[64];
    int idx = 0;
    for (int u = 0; u < D.n; ++u) {
        if ((mv >> u) & 1ULL) mv_idx[u] = idx++;
        else mv_idx[u] = -1;
    }

    vector<uint64_t> qks;
    D.enum_qks(mv, qks);
    res.num_qks_mv = (int)qks.size();

    vector<uint64_t> bad_total_sets, bad_type1_sets;
    res.num_bad_total = 0;
    res.num_bad_type1 = 0;
    res.num_bad_type2 = 0;

    for (uint64_t qp : qks) {
        uint64_t q = qp | (1ULL << v);
        bool ok_qk = D.is_qk_of_D(q);
        uint64_t cov = D.closed_out(q);
        double f_cov = 0.0;
        uint64_t t = cov;
        while (t) {
            int u = __builtin_ctzll(t);
            t &= t - 1;
            f_cov += f[u];
        }
        bool ok_wt = (f_cov + 1e-12 >= fV * 0.5);
        if (!ok_qk || !ok_wt) {
            uint64_t cov_mv = D.closed_out(qp) & mv;
            uint64_t comp = 0;
            uint64_t c = cov_mv;
            while (c) {
                int u = __builtin_ctzll(c);
                c &= c - 1;
                comp |= (1ULL << mv_idx[u]);
            }
            bad_total_sets.push_back(comp);
            res.num_bad_total++;
            if (!ok_qk) {
                bad_type1_sets.push_back(comp);
                res.num_bad_type1++;
            }
            if (!ok_wt) {
                res.num_bad_type2++;
            }
        }
    }

    res.val_total = compute_val(m, bad_total_sets);
    res.val_type1 = compute_val(m, bad_type1_sets);
    res.h1_full_ok = res.h1_weight_ok && (res.num_bad_type1 == 0);
    return res;
}

double min_mv_val(const Digraph& D, const vector<double>& f, bool* any_h1 = nullptr, double* min_type1 = nullptr) {
    double best = 2.0;
    double best_t1 = 2.0;
    bool h1 = false;
    for (int v = 0; v < D.n; ++v) {
        auto ev = eval_vertex(D, f, v);
        if (ev.val_total < best) best = ev.val_total;
        if (ev.val_type1 < best_t1) best_t1 = ev.val_type1;
        if (ev.h1_full_ok) h1 = true;
    }
    if (any_h1) *any_h1 = h1;
    if (min_type1) *min_type1 = best_t1;
    return best;
}

Digraph make_circulant(int n, uint64_t S) {
    Digraph D(n);
    for (int i = 0; i < n; ++i) {
        for (int s = 1; s < n; ++s) {
            if ((S >> s) & 1ULL) D.add_arc(i, (i + s) % n);
        }
    }
    return D;
}

Digraph make_lex_product(const Digraph& G, const Digraph& H) {
    int n = G.n * H.n;
    Digraph D(n);
    for (int a = 0; a < G.n; ++a) {
        for (int b = 0; b < G.n; ++b) {
            if (G.has_arc(a, b)) {
                for (int x = 0; x < H.n; ++x)
                    for (int y = 0; y < H.n; ++y)
                        D.add_arc(a * H.n + x, b * H.n + y);
            }
        }
        for (int x = 0; x < H.n; ++x)
            for (int y = 0; y < H.n; ++y)
                if (H.has_arc(x, y))
                    D.add_arc(a * H.n + x, a * H.n + y);
    }
    return D;
}

void print_digraph(const Digraph& D) {
    cout << "n=" << D.n << " arcs:";
    for (int u = 0; u < D.n; ++u) {
        for (int v = 0; v < D.n; ++v) {
            if (D.has_arc(u, v)) cout << " " << u << "->" << v;
        }
    }
    cout << "\n";
}

int main(int argc, char** argv) {
    string mode = (argc > 1) ? argv[1] : "all";

    if (mode == "all" || mode == "circulants") {
        cout << "=== 1. CIRCULANTS C_n(S), f=1 ===\n";
        for (int n = 5; n <= 15; ++n) {
            double max_val = 0.0;
            uint64_t worst_S = 0;
            int cnt = 0, pos_cnt = 0, h1_fail = 0, ge_half = 0;
            vector<double> f(n, 1.0);

            if (n <= 12) {
                uint64_t lim = (1ULL << (n - 1));
                for (uint64_t mask = 0; mask < lim; ++mask) {
                    uint64_t S = mask << 1;
                    Digraph D = make_circulant(n, S);
                    auto ev = eval_vertex(D, f, 0);
                    cnt++;
                    if (ev.val_total > 1e-9) pos_cnt++;
                    if (!ev.h1_full_ok) h1_fail++;
                    if (ev.val_total >= 0.5 - 1e-9) ge_half++;
                    if (ev.val_total > max_val) {
                        max_val = ev.val_total;
                        worst_S = S;
                    }
                }
                cout << "All circulants n=" << n << " (" << cnt << "): pos=" << pos_cnt
                     << " h1_fail=" << h1_fail << " ge_half=" << ge_half
                     << " max_val=" << fixed << setprecision(6) << max_val << "\n";
            } else {
                int pairs = (n - 1) / 2;
                int total = 1;
                for (int i = 0; i < pairs; ++i) total *= 3;
                for (int code = 0; code < total; ++code) {
                    uint64_t S = 0;
                    int x = code;
                    for (int s = 1; s <= pairs; ++s) {
                        int r = x % 3; x /= 3;
                        if (r == 1) S |= (1ULL << s);
                        else if (r == 2) S |= (1ULL << (n - s));
                    }
                    Digraph D = make_circulant(n, S);
                    auto ev = eval_vertex(D, f, 0);
                    cnt++;
                    if (ev.val_total > 1e-9) pos_cnt++;
                    if (!ev.h1_full_ok) h1_fail++;
                    if (ev.val_total >= 0.5 - 1e-9) ge_half++;
                    if (ev.val_total > max_val) {
                        max_val = ev.val_total;
                        worst_S = S;
                    }
                }
                cout << "Oriented circulants n=" << n << " (" << cnt << "): pos=" << pos_cnt
                     << " h1_fail=" << h1_fail << " ge_half=" << ge_half
                     << " max_val=" << fixed << setprecision(6) << max_val << "\n";
            }
            if (max_val > 1e-9) {
                cout << "  Worst S for n=" << n << ": {";
                for (int s = 1; s < n; ++s) if ((worst_S >> s) & 1ULL) cout << s << ",";
                cout << "}\n";
                Digraph D = make_circulant(n, worst_S);
                auto ev = eval_vertex(D, f, 0);
                cout << "  m=" << ev.m_size << " qks_mv=" << ev.num_qks_mv
                     << " bad_tot=" << ev.num_bad_total << " bad_t1=" << ev.num_bad_type1
                     << " bad_t2=" << ev.num_bad_type2 << " val_tot=" << ev.val_total
                     << " val_t1=" << ev.val_type1 << " h1=" << ev.h1_full_ok << "\n";
            }
        }
    }

    if (mode == "all" || mode == "products") {
        cout << "\n=== 2. LEXICOGRAPHIC PRODUCTS & NAMED DIGRAPHS, f=1 ===\n";
        Digraph C3 = make_circulant(3, 1ULL << 1);
        Digraph C5 = make_circulant(5, 1ULL << 1);
        Digraph C7_12 = make_circulant(7, (1ULL << 1) | (1ULL << 2));
        Digraph E3(3);
        Digraph T3(3); T3.add_arc(0,1); T3.add_arc(1,2); T3.add_arc(0,2);
        Digraph Paley17 = make_circulant(17, (1ULL<<1)|(1ULL<<2)|(1ULL<<4)|(1ULL<<8)|(1ULL<<9)|(1ULL<<13)|(1ULL<<15)|(1ULL<<16));
        Digraph C17_1248 = make_circulant(17, (1ULL<<1)|(1ULL<<2)|(1ULL<<4)|(1ULL<<8));
        Digraph C15_135 = make_circulant(15, (1ULL<<1)|(1ULL<<3)|(1ULL<<5));
        Digraph C15_124 = make_circulant(15, (1ULL<<1)|(1ULL<<2)|(1ULL<<4));

        vector<pair<string, Digraph>> named = {
            {"C5[C3]", make_lex_product(C5, C3)},
            {"C5[T3]", make_lex_product(C5, T3)},
            {"C5[E3]", make_lex_product(C5, E3)},
            {"C7(1,2)[C3]", make_lex_product(C7_12, C3)},
            {"C5[C5]", make_lex_product(C5, C5)},
            {"C15(1,3,5)", C15_135},
            {"C15(1,2,4)", C15_124},
            {"C17(1,2,4,8)", C17_1248},
            {"Paley17(sym)", Paley17},
        };
        for (auto& [name, D] : named) {
            vector<double> f(D.n, 1.0);
            bool h1 = false;
            double mt1 = 0.0;
            double mv = min_mv_val(D, f, &h1, &mt1);
            cout << name << " (n=" << D.n << "): min_val=" << fixed << setprecision(6) << mv
                 << " min_t1=" << mt1 << " any_h1=" << h1 << "\n";
        }
    }

    if (mode == "all" || mode == "sa_unweighted") {
        cout << "\n=== 3. SA OVER UNWEIGHTED DIGRAPHS (f=1), n=7..12 ===\n";
        mt19937_64 rng(42);
        for (int n = 7; n <= 12; ++n) {
            double best_overall = -1.0;
            Digraph best_D(n);
            int h1_fail_found = 0;
            for (int restart = 0; restart < 40; ++restart) {
                Digraph D(n);
                double p = 0.25 + 0.1 * (restart % 4);
                bool oriented = (restart % 2 == 0);
                for (int u = 0; u < n; ++u) {
                    for (int v = u + 1; v < n; ++v) {
                        double r = uniform_real_distribution<double>(0, 1)(rng);
                        if (oriented) {
                            if (r < p) D.add_arc(u, v);
                            else if (r < 2 * p) D.add_arc(v, u);
                        } else {
                            if (r < p) D.add_arc(u, v);
                            if (uniform_real_distribution<double>(0, 1)(rng) < p) D.add_arc(v, u);
                        }
                    }
                }
                vector<double> f(n, 1.0);
                bool h1 = false;
                double cur = min_mv_val(D, f, &h1);
                if (!h1) h1_fail_found++;
                double cur_score = cur + (h1 ? 0.0 : 0.01);

                for (int step = 0; step < 600; ++step) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    bool had = D.has_arc(u, v);
                    if (had) D.remove_arc(u, v);
                    else D.add_arc(u, v);

                    bool nh1 = false;
                    double nval = min_mv_val(D, f, &nh1);
                    double nscore = nval + (nh1 ? 0.0 : 0.01);
                    double temp = 0.05 * (1.0 - (double)step / 600.0) + 0.001;
                    if (nscore >= cur_score || uniform_real_distribution<double>(0, 1)(rng) < exp((nscore - cur_score) / temp)) {
                        cur = nval;
                        cur_score = nscore;
                        h1 = nh1;
                        if (cur > best_overall) {
                            best_overall = cur;
                            best_D = D;
                        }
                    } else {
                        if (had) D.add_arc(u, v);
                        else D.remove_arc(u, v);
                    }
                }
            }
            cout << "SA unweighted n=" << n << ": best_min_val=" << fixed << setprecision(6) << best_overall
                 << " h1_fail_restarts=" << h1_fail_found << "\n";
            if (best_overall > 1e-9) {
                print_digraph(best_D);
                vector<double> f(n, 1.0);
                for (int v = 0; v < n; ++v) {
                    auto ev = eval_vertex(best_D, f, v);
                    cout << "  v=" << v << " m=" << ev.m_size << " bad=" << ev.num_bad_total
                         << "(t1=" << ev.num_bad_type1 << ",t2=" << ev.num_bad_type2 << ")"
                         << " val=" << ev.val_total << " t1=" << ev.val_type1 << " h1=" << ev.h1_full_ok << "\n";
                }
            }
        }
    }

    if (mode == "all" || mode == "sa_weighted") {
        cout << "\n=== 4. SA OVER WEIGHTED DIGRAPHS (D, f), n=7..11 ===\n";
        mt19937_64 rng(12345);
        for (int n = 7; n <= 11; ++n) {
            double best_overall = -1.0;
            Digraph best_D(n);
            vector<double> best_f(n, 1.0);
            for (int restart = 0; restart < 50; ++restart) {
                Digraph D(n);
                double p = 0.25 + 0.08 * (restart % 4);
                for (int u = 0; u < n; ++u) {
                    for (int v = 0; v < n; ++v) {
                        if (u != v && uniform_real_distribution<double>(0, 1)(rng) < p)
                            D.add_arc(u, v);
                    }
                }
                vector<double> f(n);
                for (int i = 0; i < n; ++i) f[i] = uniform_real_distribution<double>(0.01, 1.0)(rng);
                bool h1 = false;
                double cur = min_mv_val(D, f, &h1);
                double cur_score = cur + (h1 ? 0.0 : 0.005);

                for (int step = 0; step < 800; ++step) {
                    bool mut_graph = (rng() % 2 == 0);
                    int u = rng() % n, v = rng() % n;
                    bool had = false;
                    double old_f = f[u];
                    if (mut_graph) {
                        if (u == v) continue;
                        had = D.has_arc(u, v);
                        if (had) D.remove_arc(u, v);
                        else D.add_arc(u, v);
                    } else {
                        int kind = rng() % 3;
                        if (kind == 0) f[u] = 0.0;
                        else if (kind == 1) f[u] = uniform_real_distribution<double>(0.0, 2.0)(rng);
                        else f[u] *= exp(normal_distribution<double>(0.0, 0.5)(rng));
                        double s = 0; for (double x : f) s += x;
                        if (s < 1e-6) { f[u] = old_f; continue; }
                    }

                    bool nh1 = false;
                    double nval = min_mv_val(D, f, &nh1);
                    double nscore = nval + (nh1 ? 0.0 : 0.005);
                    double temp = 0.04 * (1.0 - (double)step / 800.0) + 0.001;
                    if (nscore >= cur_score || uniform_real_distribution<double>(0, 1)(rng) < exp((nscore - cur_score) / temp)) {
                        cur = nval;
                        cur_score = nscore;
                        if (cur > best_overall) {
                            best_overall = cur;
                            best_D = D;
                            best_f = f;
                        }
                    } else {
                        if (mut_graph) {
                            if (had) D.add_arc(u, v);
                            else D.remove_arc(u, v);
                        } else {
                            f[u] = old_f;
                        }
                    }
                }
            }
            cout << "SA weighted n=" << n << ": best_min_val=" << fixed << setprecision(6) << best_overall << "\n";
            if (best_overall > 1e-9) {
                print_digraph(best_D);
                cout << "  f = [";
                for (int i = 0; i < n; ++i) cout << fixed << setprecision(4) << best_f[i] << (i + 1 < n ? ", " : "]\n");
                for (int v = 0; v < n; ++v) {
                    auto ev = eval_vertex(best_D, best_f, v);
                    cout << "  v=" << v << " m=" << ev.m_size << " bad=" << ev.num_bad_total
                         << "(t1=" << ev.num_bad_type1 << ",t2=" << ev.num_bad_type2 << ")"
                         << " val=" << ev.val_total << " t1=" << ev.val_type1 << " h1=" << ev.h1_full_ok << "\n";
                }
            }
        }
    }

    return 0;
}
