#include <iostream>
#include <vector>
#include <cmath>
#include <algorithm>
#include <random>
#include <map>
#include <iomanip>
#include <cassert>

using namespace std;

vector<double> solve_skew_game(const vector<vector<double>>& M) {
    int n = (int)M.size();
    if (n == 0) return {};
    if (n == 1) return {1.0};
    int cols = 2 * n;
    vector<vector<double>> tab(n + 1, vector<double>(cols + 1, 0.0));
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < n; j++) tab[i][j] = M[i][j] + 2.0;
        tab[i][n + i] = 1.0;
        tab[i][cols] = 1.0;
    }
    for (int j = 0; j < n; j++) tab[n][j] = -1.0;
    vector<int> basis(n);
    for (int i = 0; i < n; i++) basis[i] = n + i;
    const double EPS = 1e-11;
    for (int iter = 0; iter < 5000; iter++) {
        int enter = -1;
        if (iter < 200) {
            double best_rc = -1e-9;
            for (int j = 0; j < cols; j++) if (tab[n][j] < best_rc) { best_rc = tab[n][j]; enter = j; }
        } else {
            for (int j = 0; j < cols; j++) if (tab[n][j] < -1e-9) { enter = j; break; }
        }
        if (enter == -1) break;
        int leave = -1;
        double best_ratio = 1e100;
        for (int i = 0; i < n; i++) {
            if (tab[i][enter] > 1e-7) {
                double ratio = max(0.0, tab[i][cols]) / tab[i][enter];
                if (leave == -1 || ratio < best_ratio - 1e-11 || (fabs(ratio - best_ratio) <= 1e-11 && basis[i] < basis[leave])) {
                    best_ratio = ratio; leave = i;
                }
            }
        }
        if (leave == -1) break;
        double pv = tab[leave][enter];
        for (int j = 0; j <= cols; j++) {
            tab[leave][j] /= pv;
            if (fabs(tab[leave][j]) < 1e-13) tab[leave][j] = 0.0;
        }
        for (int i = 0; i <= n; i++) {
            if (i != leave && fabs(tab[i][enter]) > 1e-13) {
                double f = tab[i][enter];
                for (int j = 0; j <= cols; j++) {
                    tab[i][j] -= f * tab[leave][j];
                    if (fabs(tab[i][j]) < 1e-13) tab[i][j] = 0.0;
                }
            }
        }
        basis[leave] = enter;
    }
    vector<double> pi(n, 0.0);
    double s = 0.0;
    for (int i = 0; i < n; i++) if (basis[i] < n) { pi[basis[i]] = max(0.0, tab[i][cols]); s += pi[basis[i]]; }
    if (!isfinite(s) || s <= 1e-9) {
        cerr << "BAD s=" << s << " n=" << n << "\nM:\n";
        for (int i = 0; i < n; i++) { for (int j = 0; j < n; j++) cerr << M[i][j] << " "; cerr << "\n"; }
        cerr << "basis: "; for (int i = 0; i < n; i++) cerr << basis[i] << "(" << tab[i][cols] << ") "; cerr << "\n";
        assert(false);
    }
    for (double& v : pi) v /= s;
    double sum_pi = 0.0;
    for (double v : pi) sum_pi += v;
    assert(fabs(sum_pi - 1.0) < 1e-6);
    for (int b = 0; b < n; b++) {
        double val = 0.0;
        for (int a = 0; a < n; a++) val += pi[a] * M[a][b];
        if (val < -1e-6) {
            cerr << "SOLVE_SKEW_GAME BUG! b=" << b << " val=" << val << " n=" << n << " s=" << s << "\n";
            assert(false);
        }
    }
    return pi;
}

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    uint32_t npp_closed(int v, uint32_t mask) const {
        uint32_t r = (1u << v) | (out[v] & mask);
        uint32_t tmp = out[v] & mask;
        while (tmp) { int u = __builtin_ctz(tmp); r |= (out[u] & mask); tmp &= tmp - 1; }
        return r & mask;
    }
    bool is_local_inking(int a, uint32_t mask) const {
        uint32_t n_in_strict = (in[a] & ~out[a]) & mask;
        uint32_t npp = npp_closed(a, mask);
        return (n_in_strict & ~npp) == 0;
    }
};

struct Memo {
    const Digraph& D;
    map<uint32_t, map<uint32_t, double>> cache;
    int non_local_king_hits = 0;

    const map<uint32_t, double>& solve(uint32_t mask) {
        auto it = cache.find(mask);
        if (it != cache.end()) return it->second;
        map<uint32_t, double> dist;
        if (mask == 0) { dist[0] = 1.0; return cache[mask] = move(dist); }
        vector<int> verts;
        for (int v = 0; v < D.n; v++) if (mask & (1u << v)) verts.push_back(v);
        int k = (int)verts.size();
        if (k == 1) { dist[mask] = 1.0; return cache[mask] = move(dist); }
        vector<vector<double>> M(k, vector<double>(k, 0.0));
        for (int i = 0; i < k; i++)
            for (int j = 0; j < k; j++)
                M[i][j] = (double)((int)((D.out[verts[i]] >> verts[j]) & 1) - (int)((D.out[verts[j]] >> verts[i]) & 1));
        vector<double> pi = solve_skew_game(M);
        for (int i = 0; i < k; i++) {
            if (pi[i] < 1e-12) continue;
            int a = verts[i];
            if (D.is_local_inking(a, mask)) {
                uint32_t Ma = mask & ~((1u << a) | D.out[a] | D.in[a]);
                const auto& sub = solve(Ma);
                for (auto& [Q, p] : sub) dist[Q | (1u << a)] += pi[i] * p;
            } else {
                non_local_king_hits++;
                uint32_t rem = mask & ~((1u << a) | D.out[a]);
                const auto& sub = solve(rem);
                for (auto& [Q, p] : sub) {
                    uint32_t Qf = ((Q & D.in[a]) == 0) ? (Q | (1u << a)) : Q;
                    dist[Qf] += pi[i] * p;
                }
            }
        }
        return cache[mask] = move(dist);
    }
};

double eval_wlqk(const Digraph& D, int& nlk_hits) {
    Memo memo{D, {}, 0};
    const auto& dist = memo.solve((1u << D.n) - 1);
    nlk_hits = memo.non_local_king_hits;
    vector<double> p_inNp(D.n, 0.0);
    double sum_p = 0.0;
    for (auto& [Q, prob] : dist) sum_p += prob;
    if (fabs(sum_p - 1.0) >= 1e-6) {
        cerr << "BAD sum_p=" << sum_p << " dist.size=" << dist.size() << " n=" << D.n << "\n";
        for (auto& [Q, prob] : dist) cerr << "  Q=" << Q << " p=" << prob << "\n";
        assert(false);
    }
    for (auto& [Q, prob] : dist) {
        uint32_t npQ = Q, tmp = Q;
        while (tmp) { int u = __builtin_ctz(tmp); npQ |= D.out[u]; tmp &= tmp - 1; }
        for (int v = 0; v < D.n; v++) if (npQ & (1u << v)) p_inNp[v] += prob;
    }
    return *min_element(p_inNp.begin(), p_inNp.end());
}

int main() {
    mt19937 rng(777);
    cout << "=== Bipartisan Local-King Extension (Hybrid) on General & Co-Bipartite Digraphs ===\n";
    int gen_tot = 0, gen_fail = 0, gen_nlk = 0;
    double gen_min = 1.0;
    Digraph worst_gen;
    for (int n = 4; n <= 9; n++) {
        int trials = (n <= 7) ? 400 : 150;
        for (int t = 0; t < trials; t++) {
            double p = uniform_real_distribution<double>(0.15, 0.8)(rng);
            Digraph D(n);
            for (int u = 0; u < n; u++)
                for (int v = 0; v < n; v++)
                    if (u != v && uniform_real_distribution<double>(0, 1)(rng) < p)
                        D.add_arc(u, v);
            int hits = 0;
            double w = eval_wlqk(D, hits);
            gen_tot++;
            if (hits > 0) gen_nlk++;
            if (w < gen_min) { gen_min = w; worst_gen = D; }
            if (w < 0.5 - 1e-9) gen_fail++;
        }
    }
    cout << "General (n=4..9): fails=" << gen_fail << "/" << gen_tot
         << ", non-local-king-hit graphs=" << gen_nlk << "/" << gen_tot
         << ", min WLQK=" << fixed << setprecision(5) << gen_min << " (n=" << worst_gen.n << ")\n";
    if (gen_fail > 0) {
        cout << "  Worst arcs: ";
        for (int u = 0; u < worst_gen.n; u++)
            for (int v = 0; v < worst_gen.n; v++)
                if ((worst_gen.out[u] >> v) & 1) cout << "(" << u << "," << v << ") ";
        cout << "\n";
    }

    int cb_tot = 0, cb_fail = 0, cb_nlk = 0;
    double cb_min = 1.0;
    Digraph worst_cb;
    for (int n = 4; n <= 9; n++) {
        int half = n / 2;
        for (int t = 0; t < 400; t++) {
            Digraph D(n);
            for (int u = 0; u < half; u++)
                for (int v = u + 1; v < half; v++) {
                    int r = rng() % 3;
                    if (r == 0) D.add_arc(u, v);
                    else if (r == 1) D.add_arc(v, u);
                    else { D.add_arc(u, v); D.add_arc(v, u); }
                }
            for (int u = half; u < n; u++)
                for (int v = u + 1; v < n; v++) {
                    int r = rng() % 3;
                    if (r == 0) D.add_arc(u, v);
                    else if (r == 1) D.add_arc(v, u);
                    else { D.add_arc(u, v); D.add_arc(v, u); }
                }
            double p = uniform_real_distribution<double>(0.1, 0.7)(rng);
            for (int u = 0; u < half; u++)
                for (int v = half; v < n; v++) {
                    if (uniform_real_distribution<double>(0, 1)(rng) < p) D.add_arc(u, v);
                    if (uniform_real_distribution<double>(0, 1)(rng) < p) D.add_arc(v, u);
                }
            int hits = 0;
            double w = eval_wlqk(D, hits);
            cb_tot++;
            if (hits > 0) cb_nlk++;
            if (w < cb_min) { cb_min = w; worst_cb = D; }
            if (w < 0.5 - 1e-9) cb_fail++;
        }
    }
    cout << "Co-bipartite (n=4..9): fails=" << cb_fail << "/" << cb_tot
         << ", non-local-king-hit graphs=" << cb_nlk << "/" << cb_tot
         << ", min WLQK=" << fixed << setprecision(5) << cb_min << " (n=" << worst_cb.n << ")\n";
    if (cb_fail > 0) {
        cout << "  Worst co-bip arcs: ";
        for (int u = 0; u < worst_cb.n; u++)
            for (int v = 0; v < worst_cb.n; v++)
                if ((worst_cb.out[u] >> v) & 1) cout << "(" << u << "," << v << ") ";
        cout << "\n";
    }
    return 0;
}
