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

double compute_val(int m, const vector<uint64_t>& raw_sets, double* cov_frac_out = nullptr) {
    if (m == 0) {
        if (cov_frac_out) *cov_frac_out = 0.0;
        return 0.0;
    }
    if (raw_sets.empty()) {
        if (cov_frac_out) *cov_frac_out = 0.0;
        return 0.0;
    }

    uint64_t all_m = (m == 64) ? ~0ULL : ((1ULL << m) - 1ULL);
    uint64_t uni = 0;
    for (uint64_t s : raw_sets) {
        if (s == all_m) {
            if (cov_frac_out) *cov_frac_out = 1.0;
            return 1.0;
        }
        uni |= s;
    }
    if (cov_frac_out) *cov_frac_out = (double)__builtin_popcountll(uni) / (double)m;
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

struct VertexRes {
    double val;
    double cov_frac;
    int num_bad, num_t1, num_t2, num_qks, m;
    bool h1_ok;
};

VertexRes eval_v(const Digraph& D, const vector<double>& f, int v) {
    VertexRes res{0.0, 0.0, 0, 0, 0, 0, 0, false};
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
    bool h1_w = (f_np + 1e-12 >= f_nm_only);
    int m = __builtin_popcountll(mv);
    res.m = m;

    if (m == 0) {
        bool qk_ok = D.is_qk_of_D(1ULL << v);
        bool wt_ok = (f_np + 1e-12 >= fV * 0.5);
        res.num_qks = 1;
        res.num_t1 = qk_ok ? 0 : 1;
        res.num_t2 = wt_ok ? 0 : 1;
        res.num_bad = (qk_ok && wt_ok) ? 0 : 1;
        res.val = (qk_ok && wt_ok) ? 0.0 : 1.0;
        res.cov_frac = res.val;
        res.h1_ok = h1_w && qk_ok;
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
    res.num_qks = (int)qks.size();

    vector<uint64_t> bad_sets;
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
            bad_sets.push_back(comp);
            res.num_bad++;
            if (!ok_qk) res.num_t1++;
            if (!ok_wt) res.num_t2++;
        }
    }

    res.val = compute_val(m, bad_sets, &res.cov_frac);
    res.h1_ok = h1_w && (res.num_t1 == 0);
    return res;
}

struct GraphEval {
    double min_val;
    double min_cov;
    double score; // smooth objective
    bool any_h1;
};

GraphEval eval_graph(const Digraph& D, const vector<double>& f) {
    double min_v = 2.0, min_c = 2.0, min_s = 10.0, sum_s = 0.0;
    bool h1 = false;
    for (int v = 0; v < D.n; ++v) {
        auto r = eval_v(D, f, v);
        if (r.val < min_v) min_v = r.val;
        if (r.cov_frac < min_c) min_c = r.cov_frac;
        double s = r.cov_frac + 3.0 * r.val;
        if (s < min_s) min_s = s;
        sum_s += s;
        if (r.h1_ok) h1 = true;
    }
    return {min_v, min_c, min_s + 0.15 * (sum_s / D.n), h1};
}

void print_digraph(const Digraph& D) {
    cout << "n=" << D.n << " arcs:";
    for (int u = 0; u < D.n; ++u)
        for (int v = 0; v < D.n; ++v)
            if (D.has_arc(u, v)) cout << " " << u << "->" << v;
    cout << "\n";
}

Digraph make_circulant(int n, uint64_t S) {
    Digraph D(n);
    for (int i = 0; i < n; ++i)
        for (int s = 1; s < n; ++s)
            if ((S >> s) & 1ULL) D.add_arc(i, (i + s) % n);
    return D;
}

int main() {
    mt19937_64 rng(20261203);

    cout << "=== A. ORIENTED CIRCULANTS n=16, 17 (f=1) ===\n";
    for (int n : {16, 17}) {
        int pairs = (n - 1) / 2;
        int total = 1;
        for (int i = 0; i < pairs; ++i) total *= 3;
        double max_val = 0.0, max_cov = 0.0;
        uint64_t worst_S = 0;
        int pos = 0, ge_half = 0, h1_fail = 0;
        vector<double> f(n, 1.0);
        for (int code = 0; code < total; ++code) {
            uint64_t S = 0;
            int x = code;
            for (int s = 1; s <= pairs; ++s) {
                int r = x % 3; x /= 3;
                if (r == 1) S |= (1ULL << s);
                else if (r == 2) S |= (1ULL << (n - s));
            }
            Digraph D = make_circulant(n, S);
            auto r = eval_v(D, f, 0);
            if (r.val > 1e-9) pos++;
            if (r.val >= 0.5 - 1e-9) ge_half++;
            if (!r.h1_ok) h1_fail++;
            if (r.cov_frac > max_cov) max_cov = r.cov_frac;
            if (r.val > max_val) { max_val = r.val; worst_S = S; }
        }
        cout << "Oriented circulants n=" << n << " (" << total << "): pos=" << pos
             << " ge_half=" << ge_half << " h1_fail=" << h1_fail
             << " max_cov=" << fixed << setprecision(4) << max_cov
             << " max_val=" << setprecision(6) << max_val << "\n";
    }

    cout << "\n=== B. SMOOTH-GUIDED SA: UNWEIGHTED (f=1), n=6..14 ===\n";
    for (int n = 6; n <= 14; ++n) {
        double best_val = -1.0, best_cov = -1.0;
        Digraph best_D(n);
        int restarts = (n <= 10) ? 80 : 40;
        int steps = (n <= 10) ? 1200 : 800;
        for (int r = 0; r < restarts; ++r) {
            Digraph D(n);
            double p = 0.2 + 0.12 * (r % 4);
            for (int u = 0; u < n; ++u)
                for (int v = 0; v < n; ++v)
                    if (u != v && uniform_real_distribution<double>(0,1)(rng) < p)
                        D.add_arc(u, v);
            vector<double> f(n, 1.0);
            auto cur = eval_graph(D, f);
            if (cur.min_val > best_val || (cur.min_val == best_val && cur.min_cov > best_cov)) {
                best_val = cur.min_val; best_cov = cur.min_cov; best_D = D;
            }
            for (int step = 0; step < steps; ++step) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                bool had = D.has_arc(u, v);
                if (had) D.remove_arc(u, v); else D.add_arc(u, v);
                auto nxt = eval_graph(D, f);
                double temp = 0.15 * (1.0 - (double)step / steps) + 0.002;
                if (nxt.score >= cur.score || uniform_real_distribution<double>(0,1)(rng) < exp((nxt.score - cur.score)/temp)) {
                    cur = nxt;
                    if (cur.min_val > best_val || (cur.min_val == best_val && cur.min_cov > best_cov)) {
                        best_val = cur.min_val; best_cov = cur.min_cov; best_D = D;
                    }
                } else {
                    if (had) D.add_arc(u, v); else D.remove_arc(u, v);
                }
            }
        }
        cout << "Unweighted n=" << n << ": best_min_val=" << fixed << setprecision(6) << best_val
             << " best_min_cov=" << setprecision(4) << best_cov << "\n";
        if (best_val > 1e-9) {
            print_digraph(best_D);
            vector<double> f(n, 1.0);
            for (int v = 0; v < n; ++v) {
                auto r = eval_v(best_D, f, v);
                cout << "  v=" << v << " m=" << r.m << " qks=" << r.num_qks
                     << " bad=" << r.num_bad << "(t1=" << r.num_t1 << ",t2=" << r.num_t2 << ")"
                     << " val=" << r.val << " h1=" << r.h1_ok << "\n";
            }
        }
    }

    cout << "\n=== C. SMOOTH-GUIDED SA: WEIGHTED (D, f), n=5..12 ===\n";
    for (int n = 5; n <= 12; ++n) {
        double best_val = -1.0, best_cov = -1.0;
        Digraph best_D(n);
        vector<double> best_f(n, 1.0);
        int restarts = (n <= 9) ? 100 : 50;
        int steps = (n <= 9) ? 1500 : 1000;
        for (int r = 0; r < restarts; ++r) {
            Digraph D(n);
            double p = 0.22 + 0.1 * (r % 4);
            for (int u = 0; u < n; ++u)
                for (int v = 0; v < n; ++v)
                    if (u != v && uniform_real_distribution<double>(0,1)(rng) < p)
                        D.add_arc(u, v);
            vector<double> f(n);
            for (int i = 0; i < n; ++i) f[i] = uniform_real_distribution<double>(0.0, 1.0)(rng);
            f[0] += 0.1;
            auto cur = eval_graph(D, f);
            if (cur.min_val > best_val || (cur.min_val == best_val && cur.min_cov > best_cov)) {
                best_val = cur.min_val; best_cov = cur.min_cov; best_D = D; best_f = f;
            }
            for (int step = 0; step < steps; ++step) {
                bool mut_g = (rng() % 2 == 0);
                int u = rng() % n, v = rng() % n;
                bool had = false;
                double old_fu = f[u];
                if (mut_g) {
                    if (u == v) continue;
                    had = D.has_arc(u, v);
                    if (had) D.remove_arc(u, v); else D.add_arc(u, v);
                } else {
                    int k = rng() % 4;
                    if (k == 0) f[u] = 0.0;
                    else if (k == 1) f[u] = uniform_real_distribution<double>(0.0, 5.0)(rng);
                    else if (k == 2) f[u] *= exp(normal_distribution<double>(0.0, 0.6)(rng));
                    else f[u] = (rng() % 2) ? 1.0 : 10.0;
                    double s = 0; for (double x : f) s += x;
                    if (s < 1e-6) { f[u] = old_fu; continue; }
                }
                auto nxt = eval_graph(D, f);
                double temp = 0.15 * (1.0 - (double)step / steps) + 0.002;
                if (nxt.score >= cur.score || uniform_real_distribution<double>(0,1)(rng) < exp((nxt.score - cur.score)/temp)) {
                    cur = nxt;
                    if (cur.min_val > best_val || (cur.min_val == best_val && cur.min_cov > best_cov)) {
                        best_val = cur.min_val; best_cov = cur.min_cov; best_D = D; best_f = f;
                    }
                } else {
                    if (mut_g) {
                        if (had) D.add_arc(u, v); else D.remove_arc(u, v);
                    } else {
                        f[u] = old_fu;
                    }
                }
            }
        }
        cout << "Weighted n=" << n << ": best_min_val=" << fixed << setprecision(6) << best_val
             << " best_min_cov=" << setprecision(4) << best_cov << "\n";
        if (best_val > 1e-9) {
            print_digraph(best_D);
            cout << "  f = [";
            for (int i = 0; i < n; ++i) cout << fixed << setprecision(4) << best_f[i] << (i + 1 < n ? ", " : "]\n");
            for (int v = 0; v < n; ++v) {
                auto r = eval_v(best_D, best_f, v);
                cout << "  v=" << v << " m=" << r.m << " qks=" << r.num_qks
                     << " bad=" << r.num_bad << "(t1=" << r.num_t1 << ",t2=" << r.num_t2 << ")"
                     << " val=" << r.val << " h1=" << r.h1_ok << "\n";
            }
        }
    }

    return 0;
}
