#include <algorithm>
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
    vector<uint64_t> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    void enum_qks(uint64_t sub, vector<uint64_t>& qks) const {
        qks.clear();
        if (sub == 0) { qks.push_back(0); return; }
        int verts[64], m = 0;
        for (uint64_t tmp = sub; tmp; tmp &= tmp - 1) verts[m++] = __builtin_ctzll(tmp);
        uint64_t n1[64], n2[64], adj[64];
        for (int i = 0; i < m; ++i) {
            int u = verts[i];
            uint64_t o = out[u] & sub;
            n1[i] = o | (1ULL << u);
            uint64_t o2 = n1[i];
            for (uint64_t t = o; t; t &= t - 1) o2 |= (out[__builtin_ctzll(t)] & sub);
            n2[i] = o2;
            adj[i] = ((out[u] | in[u]) & sub) | (1ULL << u);
        }
        uint64_t dom_by[64], local_adj[64], local_n2[64];
        for (int i = 0; i < m; ++i) {
            uint64_t dm = 0, la = 0, ln2 = 0;
            uint64_t ubit = 1ULL << verts[i];
            for (int j = 0; j < m; ++j) {
                if (n2[j] & ubit) dm |= (1ULL << j);
                uint64_t b = 1ULL << verts[j];
                if (adj[i] & b) la |= (1ULL << j);
                if (n2[i] & b) ln2 |= (1ULL << j);
            }
            dom_by[i] = dm; local_adj[i] = la; local_n2[i] = ln2;
        }
        uint64_t all_local = (m == 64) ? ~0ULL : ((1ULL << m) - 1ULL);
        auto dfs = [&](auto&& self, uint64_t cg, uint64_t cl, uint64_t cands) -> void {
            if (cl == all_local) {
                qks.push_back(cg);
                for (uint64_t rem = cands; rem; ) {
                    int idx = __builtin_ctzll(rem); rem &= rem - 1;
                    self(self, cg | (1ULL << verts[idx]), all_local, rem & ~local_adj[idx]);
                }
                return;
            }
            uint64_t uncov = all_local & ~cl;
            int best_cnt = 100; uint64_t best_dom = 0;
            for (uint64_t t = uncov; t; t &= t - 1) {
                uint64_t d = dom_by[__builtin_ctzll(t)] & cands;
                int c = __builtin_popcountll(d);
                if (c == 0) return;
                if (c < best_cnt) { best_cnt = c; best_dom = d; if (c == 1) break; }
            }
            uint64_t cur = cands;
            for (uint64_t d = best_dom; d; d &= d - 1) {
                int idx = __builtin_ctzll(d);
                self(self, cg | (1ULL << verts[idx]), cl | local_n2[idx], cur & ~local_adj[idx]);
                cur &= ~(1ULL << idx);
            }
        };
        dfs(dfs, 0ULL, 0ULL, all_local);
    }
    bool is_qk_of_D(uint64_t Q) const {
        uint64_t n1 = Q;
        for (uint64_t t = Q; t; t &= t - 1) {
            int u = __builtin_ctzll(t);
            if (out[u] & Q) return false;
            n1 |= out[u];
        }
        uint64_t n2 = n1;
        for (uint64_t t = n1 & ~Q; t; t &= t - 1) n2 |= out[__builtin_ctzll(t)];
        uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
        return n2 == all;
    }
    uint64_t closed_out(uint64_t S) const {
        uint64_t res = S;
        for (uint64_t t = S; t; t &= t - 1) res |= out[__builtin_ctzll(t)];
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
        return pa != pb ? pa > pb : a > b;
    });
    sets.erase(unique(sets.begin(), sets.end()), sets.end());
    vector<uint64_t> max_sets;
    for (uint64_t s : sets) {
        bool dom = false;
        for (uint64_t t : max_sets) if ((s & t) == s) { dom = true; break; }
        if (!dom) max_sets.push_back(s);
    }
    int k = (int)max_sets.size();
    vector<vector<double>> T(k + 1, vector<double>(m + 1, 0.0));
    for (int i = 0; i < k; ++i) {
        for (int j = 0; j < m; ++j) if ((max_sets[i] >> j) & 1ULL) T[i][j] = 1.0;
        T[i][m] = 1.0;
    }
    for (int j = 0; j < m; ++j) T[k][j] = 1.0;
    vector<int> B(k), N(m);
    iota(N.begin(), N.end(), 0);
    iota(B.begin(), B.end(), m);
    const double EPS = 1e-11;
    for (int iter = 0; iter < 50000; ++iter) {
        int enter = -1;
        for (int j = 0; j < m; ++j)
            if (T[k][j] > EPS && (enter == -1 || N[j] < N[enter])) enter = j;
        if (enter == -1) break;
        int leave = -1; double best_ratio = 1e300;
        for (int i = 0; i < k; ++i) {
            if (T[i][enter] > EPS) {
                double ratio = T[i][m] / T[i][enter];
                if (ratio < best_ratio - EPS || (fabs(ratio - best_ratio) <= EPS && (leave == -1 || B[i] < B[leave]))) {
                    best_ratio = ratio; leave = i;
                }
            }
        }
        if (leave == -1) return 0.0;
        double inv_piv = 1.0 / T[leave][enter];
        for (int j = 0; j <= m; ++j) if (j != enter) T[leave][j] *= inv_piv;
        T[leave][enter] = inv_piv;
        for (int i = 0; i <= k; ++i) {
            if (i == leave) continue;
            double factor = T[i][enter];
            if (fabs(factor) < 1e-15) continue;
            for (int j = 0; j <= m; ++j) if (j != enter) T[i][j] -= factor * T[leave][j];
            T[i][enter] = -factor * inv_piv;
        }
        swap(B[leave], N[enter]);
    }
    double opt = -T[k][m];
    return (opt <= EPS) ? 1.0 : 1.0 / opt;
}

Digraph make_circulant(int n, uint64_t S) {
    Digraph D(n);
    for (int i = 0; i < n; ++i)
        for (int s = 1; s < n; ++s)
            if ((S >> s) & 1ULL) D.add_arc(i, (i + s) % n);
    return D;
}

struct CircRes {
    double val, val_t1, val_t2;
    int m, nqks, nbad, nt1, nt2;
};

CircRes eval_circ0(const Digraph& D, bool verbose = false) {
    uint64_t all = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1ULL);
    uint64_t np = D.out[0] | 1ULL;
    uint64_t mv = all & ~(np | D.in[0]);
    int m = __builtin_popcountll(mv);
    if (m == 0) {
        bool ok_qk = D.is_qk_of_D(1ULL);
        bool ok_wt = __builtin_popcountll(np) * 2 >= D.n;
        double v = (ok_qk && ok_wt) ? 0.0 : 1.0;
        return {v, ok_qk ? 0.0 : 1.0, ok_wt ? 0.0 : 1.0, 0, 1, (v > 0), !ok_qk, !ok_wt};
    }
    int mv_idx[64], idx = 0;
    for (int u = 0; u < D.n; ++u) mv_idx[u] = ((mv >> u) & 1ULL) ? idx++ : -1;
    vector<uint64_t> qks;
    D.enum_qks(mv, qks);
    vector<uint64_t> bt, b1, b2;
    for (uint64_t qp : qks) {
        uint64_t q = qp | 1ULL;
        bool ok_qk = D.is_qk_of_D(q);
        int cov_sz = __builtin_popcountll(D.closed_out(q));
        bool ok_wt = (cov_sz * 2 >= D.n);
        if (!ok_qk || !ok_wt) {
            uint64_t cov_mv = D.closed_out(qp) & mv;
            uint64_t comp = 0;
            for (uint64_t c = cov_mv; c; c &= c - 1) comp |= (1ULL << mv_idx[__builtin_ctzll(c)]);
            bt.push_back(comp);
            if (!ok_qk) b1.push_back(comp);
            if (!ok_wt) b2.push_back(comp);
            if (verbose) {
                cout << "  BAD Q'={";
                for (int u = 0; u < D.n; ++u) if ((qp >> u) & 1ULL) cout << u << ",";
                cout << "} ok_qk=" << ok_qk << " cov_sz=" << cov_sz << "/" << D.n
                     << " N^+_M(Q')={";
                for (int u = 0; u < D.n; ++u) if ((cov_mv >> u) & 1ULL) cout << u << ",";
                cout << "}\n";
            }
        }
    }
    return {compute_val(m, bt), compute_val(m, b1), compute_val(m, b2),
            m, (int)qks.size(), (int)bt.size(), (int)b1.size(), (int)b2.size()};
}

int main() {
    cout << "=== 1. INSPECT n=17 ORIENTED CIRCULANTS WITH val > 0 ===\n";
    {
        int n = 17, pairs = 8;
        int total = 1; for (int i = 0; i < pairs; ++i) total *= 3;
        int printed = 0;
        for (int code = 0; code < total; ++code) {
            uint64_t S = 0; int x = code;
            for (int s = 1; s <= pairs; ++s) {
                int r = x % 3; x /= 3;
                if (r == 1) S |= (1ULL << s);
                else if (r == 2) S |= (1ULL << (n - s));
            }
            Digraph D = make_circulant(n, S);
            auto r = eval_circ0(D, false);
            if (r.val > 1e-9) {
                if (printed < 3) {
                    cout << "S={";
                    for (int s = 1; s < n; ++s) if ((S >> s) & 1ULL) cout << s << ",";
                    cout << "} m=" << r.m << " qks=" << r.nqks
                         << " bad=" << r.nbad << "(t1=" << r.nt1 << ",t2=" << r.nt2 << ")"
                         << " val=" << fixed << setprecision(6) << r.val
                         << " val_t1=" << r.val_t1 << " val_t2=" << r.val_t2 << "\n";
                    if (printed == 0) eval_circ0(D, true);
                }
                printed++;
            }
        }
        cout << "Total pos at n=17: " << printed << "\n";
    }

    cout << "\n=== 2. ORIENTED CIRCULANTS n=18, 19, 20, 21 ===\n";
    for (int n : {18, 19}) {
        int pairs = (n - 1) / 2;
        int total = 1; for (int i = 0; i < pairs; ++i) total *= 3;
        double max_val = 0.0, max_t1 = 0.0;
        uint64_t worst_S = 0;
        int pos = 0, ge_half = 0;
        for (int code = 0; code < total; ++code) {
            uint64_t S = 0; int x = code;
            for (int s = 1; s <= pairs; ++s) {
                int r = x % 3; x /= 3;
                if (r == 1) S |= (1ULL << s);
                else if (r == 2) S |= (1ULL << (n - s));
            }
            Digraph D = make_circulant(n, S);
            // Skip very sparse where M(0) is huge (e.g. d+ <= 1)
            if (__builtin_popcountll(S) <= 1) continue;
            auto r = eval_circ0(D, false);
            if (r.val > 1e-9) pos++;
            if (r.val >= 0.5 - 1e-9) ge_half++;
            if (r.val > max_val) { max_val = r.val; max_t1 = r.val_t1; worst_S = S; }
        }
        cout << "Oriented circulants n=" << n << " (d+>=2): pos=" << pos << " ge_half=" << ge_half
             << " max_val=" << fixed << setprecision(6) << max_val << " max_t1=" << max_t1 << " S={";
        for (int s = 1; s < n; ++s) if ((worst_S >> s) & 1ULL) cout << s << ",";
        cout << "}\n";
    }

    cout << "\n=== 3. SAMPLED ORIENTED CIRCULANTS n=21, 23, 25, 27 ===\n";
    mt19937_64 rng(999);
    for (int n : {21, 23, 25, 27}) {
        int pairs = (n - 1) / 2;
        double max_val = 0.0;
        uint64_t worst_S = 0;
        int pos = 0, ge_half = 0, tested = 0;
        for (int trial = 0; trial < 2000; ++trial) {
            uint64_t S = 0;
            // Choose density so M(0) has size ~ 6..13 (fast to enumerate QKs!)
            int deg = (n - 1) / 2 - (1 + (trial % 4));
            if (deg < 3) deg = 3;
            vector<int> p(pairs); iota(p.begin(), p.end(), 1);
            shuffle(p.begin(), p.end(), rng);
            for (int i = 0; i < deg && i < pairs; ++i) {
                int s = p[i];
                if (rng() & 1) S |= (1ULL << s);
                else S |= (1ULL << (n - s));
            }
            Digraph D = make_circulant(n, S);
            auto r = eval_circ0(D, false);
            tested++;
            if (r.val > 1e-9) pos++;
            if (r.val >= 0.5 - 1e-9) ge_half++;
            if (r.val > max_val) { max_val = r.val; worst_S = S; }
        }
        cout << "Sampled oriented circulants n=" << n << " (" << tested << "): pos=" << pos
             << " ge_half=" << ge_half << " max_val=" << fixed << setprecision(6) << max_val << " S={";
        for (int s = 1; s < n; ++s) if ((worst_S >> s) & 1ULL) cout << s << ",";
        cout << "}\n";
    }
    return 0;
}
