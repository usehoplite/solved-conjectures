#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

using namespace std;
using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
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
};

struct QKEnum {
    int n;
    u64 full;
    vector<u64> out, in, nb, cov1_v, cov2_v;
    vector<u64> cov_masks;
    int max_qks;
    bool hit_limit;

    void init(const Digraph& D, int limit = 200000) {
        n = D.n;
        full = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
        out = D.out; in = D.in;
        nb.resize(n); cov1_v.resize(n); cov2_v.resize(n);
        for (int v = 0; v < n; ++v) {
            nb[v] = (1ULL << v) | out[v] | in[v];
            u64 c1 = (1ULL << v) | out[v];
            u64 c2 = c1, o = out[v];
            while (o) { int w = __builtin_ctzll(o); c2 |= out[w]; o &= o - 1; }
            cov1_v[v] = c1; cov2_v[v] = c2;
        }
        cov_masks.clear(); max_qks = limit; hit_limit = false;
    }

    void bk(u64 R, u64 P, u64 X, u64 cov1, u64 cov2) {
        if (hit_limit) return;
        if (P == 0 && X == 0) {
            if (cov2 == full) {
                cov_masks.push_back(cov1);
                if ((int)cov_masks.size() >= max_qks) hit_limit = true;
            }
            return;
        }
        if (cov2 != full) {
            u64 reach = cov2, tmp = P;
            while (tmp) { int u = __builtin_ctzll(tmp); reach |= cov2_v[u]; tmp &= tmp - 1; }
            if (reach != full) return;
        }
        u64 px = P | X;
        int pivot = __builtin_ctzll(px), best_nonnb = -1;
        u64 tmp = px;
        while (tmp) {
            int u = __builtin_ctzll(tmp);
            int cnt = __builtin_popcountll(P & ~nb[u]);
            if (cnt > best_nonnb) { best_nonnb = cnt; pivot = u; }
            tmp &= tmp - 1;
        }
        u64 cands = P & nb[pivot];
        while (cands) {
            int v = __builtin_ctzll(cands);
            u64 bit = 1ULL << v;
            cands &= cands - 1;
            bk(R | bit, P & ~nb[v], X & ~nb[v], cov1 | cov1_v[v], cov2 | cov2_v[v]);
            P &= ~bit; X |= bit;
            if (hit_limit) return;
        }
    }

    vector<u64> maximal_coverages() {
        bk(0, full, 0, 0, 0);
        if (cov_masks.empty()) return {};
        sort(cov_masks.begin(), cov_masks.end());
        cov_masks.erase(unique(cov_masks.begin(), cov_masks.end()), cov_masks.end());
        sort(cov_masks.begin(), cov_masks.end(), [](u64 a, u64 b) {
            int pa = __builtin_popcountll(a), pb = __builtin_popcountll(b);
            return (pa != pb) ? (pa > pb) : (a > b);
        });
        vector<u64> maximal;
        for (u64 m : cov_masks) {
            bool sub = false;
            for (u64 k : maximal) if ((m & k) == m) { sub = true; break; }
            if (!sub) maximal.push_back(m);
        }
        return maximal;
    }
};

void project_simplex(vector<double>& x) {
    int n = (int)x.size();
    vector<double> u = x;
    sort(u.begin(), u.end(), greater<double>());
    double cssv = 0.0; int rho = -1;
    for (int i = 0; i < n; ++i) {
        cssv += u[i];
        if (u[i] - (cssv - 1.0) / (i + 1) > 0) rho = i;
    }
    double theta = (accumulate(u.begin(), u.begin() + rho + 1, 0.0) - 1.0) / (rho + 1);
    for (int i = 0; i < n; ++i) x[i] = max(0.0, x[i] - theta);
}

double eval_psi(int n, const vector<u64>& masks, const vector<double>& f, int* argmax_idx = nullptr, double* out_phi = nullptr) {
    double best = -1e18; int bi = -1;
    for (int i = 0; i < (int)masks.size(); ++i) {
        u64 m = masks[i]; double s = 0.0;
        while (m) { int v = __builtin_ctzll(m); s += f[v]; m &= m - 1; }
        if (s > best) { best = s; bi = i; }
    }
    double l2 = 0.0;
    for (int v = 0; v < n; ++v) l2 += f[v] * f[v];
    double phi = best - 0.5 - 0.5 * l2;
    if (argmax_idx) *argmax_idx = bi;
    if (out_phi) *out_phi = phi;
    double denom = 1.0 - l2;
    if (denom < 1e-8) return 1e9;
    return phi / denom;
}

struct OptResult { double min_psi, min_phi; vector<double> best_f; };

OptResult minimize_psi(int n, const vector<u64>& masks, mt19937_64& rng, int restarts = 16, int iters = 250, bool strict_pos = false) {
    OptResult res{1e18, 1e18, vector<double>(n, 1.0 / n)};
    u64 full = (1ULL << n) - 1ULL;
    for (u64 m : masks) if (m == full) return {0.5, 0.5 * (1.0 - 1.0 / n), res.best_f};
    uniform_real_distribution<double> U(0, 1);
    vector<double> g(n);
    double floor_w = strict_pos ? (0.3 / n) : 0.0;

    auto project_bounded = [&](vector<double>& x) {
        if (!strict_pos) { project_simplex(x); return; }
        for (double& v : x) v -= floor_w;
        double rem = 1.0 - n * floor_w;
        for (double& v : x) v /= rem;
        project_simplex(x);
        for (double& v : x) v = floor_w + rem * v;
    };

    auto run_from = [&](vector<double> f) {
        project_bounded(f);
        double best_psi = 1e18; vector<double> best_f = f;
        for (int t = 0; t < iters; ++t) {
            int bi = 0; double phi = 0;
            double psi = eval_psi(n, masks, f, &bi, &phi);
            if (psi < best_psi) { best_psi = psi; best_f = f; }
            double l2 = 0; for (double x : f) l2 += x * x;
            double denom = max(1e-6, 1.0 - l2);
            double S = phi + 0.5 + 0.5 * l2;
            u64 m = masks[bi]; double gn = 0;
            for (int v = 0; v < n; ++v) {
                double iv = ((m >> v) & 1ULL) ? 1.0 : 0.0;
                g[v] = (iv * denom + 2.0 * f[v] * (S - 1.0)) / (denom * denom);
                gn += g[v] * g[v];
            }
            gn = sqrt(max(1e-12, gn));
            double step = 0.25 / sqrt(t + 4.0);
            for (int v = 0; v < n; ++v) f[v] -= step * (g[v] / gn);
            project_bounded(f);
        }
        double fphi = 0, fpsi = eval_psi(n, masks, best_f, nullptr, &fphi);
        if (fpsi < res.min_psi) { res.min_psi = fpsi; res.min_phi = fphi; res.best_f = best_f; }
    };

    run_from(vector<double>(n, 1.0 / n));
    for (int r = 1; r < restarts; ++r) {
        vector<double> f(n, 0.0); double s = 0;
        for (int i = 0; i < n; ++i) { f[i] = -log(max(1e-12, U(rng))); s += f[i]; }
        for (int i = 0; i < n; ++i) f[i] /= s;
        run_from(f);
    }
    return res;
}

Digraph blowup(const Digraph& base, int k) {
    Digraph D(base.n * k);
    for (int u = 0; u < base.n; ++u)
        for (int v = 0; v < base.n; ++v)
            if (base.has_arc(u, v))
                for (int a = 0; a < k; ++a)
                    for (int b = 0; b < k; ++b)
                        D.add_arc(u * k + a, v * k + b);
    return D;
}

int main() {
    mt19937_64 rng(77777ULL);
    uniform_real_distribution<double> U(0, 1);

    // 1. Random orientations of K_{2,2,2,2} (500), K_{2,2,2,2,1} (300), K_{3,3,3,3} (100)
    cout << "=== 1. Complete multipartite orientations (K_{2,2,2,2}, K_{2,2,2,2,1}, K_{3,3,3,3}) ===\n";
    auto test_multipartite = [&](string name, vector<int> sizes, int trials) {
        int n = 0; vector<int> col;
        for (int c = 0; c < (int)sizes.size(); ++c)
            for (int j = 0; j < sizes[c]; ++j) { col.push_back(c); n++; }
        double min_psi = 1e18, min_psi_pos = 1e18;
        int viol = 0;
        for (int t = 0; t < trials; ++t) {
            Digraph D(n);
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v)
                    if (col[u] != col[v]) {
                        if (U(rng) < 0.5) D.add_arc(u, v); else D.add_arc(v, u);
                    }
            QKEnum qk; qk.init(D);
            auto masks = qk.maximal_coverages();
            auto r1 = minimize_psi(n, masks, rng, 10, 160, false);
            auto r2 = minimize_psi(n, masks, rng, 8, 140, true);
            if (r1.min_psi < -1e-5 || r2.min_psi < -1e-5) viol++;
            min_psi = min(min_psi, r1.min_psi);
            min_psi_pos = min(min_psi_pos, r2.min_psi);
        }
        cout << name << " (" << trials << " orientations): violations=" << viol
             << ", min_psi=" << fixed << setprecision(6) << min_psi
             << ", min_psi(f>0)=" << min_psi_pos << "\n";
    };
    test_multipartite("K_{2,2,2,2}", {2, 2, 2, 2}, 500);
    test_multipartite("K_{2,2,2,2,1}", {2, 2, 2, 2, 1}, 300);
    test_multipartite("K_{3,3,3,3}", {3, 3, 3, 3}, 100);

    // 2. T4 blow-ups and C4 + chords
    cout << "\n=== 2. T4 blow-ups (k=2,3) and C4+chords ===\n";
    {
        // Regular-ish T4: 0->1,2; 1->2,3; 2->3; 3->0
        Digraph T4(4);
        T4.add_arc(0, 1); T4.add_arc(0, 2); T4.add_arc(1, 2); T4.add_arc(1, 3); T4.add_arc(2, 3); T4.add_arc(3, 0);
        for (int k : {2, 3}) {
            Digraph D = blowup(T4, k);
            QKEnum qk; qk.init(D);
            auto masks = qk.maximal_coverages();
            auto r1 = minimize_psi(D.n, masks, rng, 20, 300, false);
            auto r2 = minimize_psi(D.n, masks, rng, 15, 250, true);
            cout << "T4[E_" << k << "] (n=" << D.n << "): min_psi=" << fixed << setprecision(6)
                 << r1.min_psi << ", min_psi(f>0)=" << r2.min_psi << "\n";
        }
    }

    // 3. Triangle-free digraphs (n=8, 10, 12, Petersen, Grotzsch, Chvatal) with strictly positive f AND general f
    cout << "\n=== 3. Triangle-free digraphs (Petersen, Grotzsch, Chvatal, random TF) ===\n";
    auto test_undir = [&](string name, int n, vector<pair<int,int>> edges, int trials) {
        double min_psi = 1e18, min_psi_pos = 1e18;
        int viol = 0;
        for (int t = 0; t < trials; ++t) {
            Digraph D(n);
            for (auto [u, v] : edges) {
                if (U(rng) < 0.5) D.add_arc(u, v); else D.add_arc(v, u);
            }
            QKEnum qk; qk.init(D);
            auto masks = qk.maximal_coverages();
            auto r1 = minimize_psi(n, masks, rng, 12, 180, false);
            auto r2 = minimize_psi(n, masks, rng, 10, 160, true);
            if (r1.min_psi < -1e-5 || r2.min_psi < -1e-5) viol++;
            min_psi = min(min_psi, r1.min_psi);
            min_psi_pos = min(min_psi_pos, r2.min_psi);
        }
        cout << name << " (" << trials << " orientations): violations=" << viol
             << ", min_psi=" << fixed << setprecision(6) << min_psi
             << ", min_psi(f>0)=" << min_psi_pos << "\n";
    };
    {
        vector<pair<int,int>> pet;
        for (int i = 0; i < 5; ++i) {
            pet.push_back({i, (i + 1) % 5});
            pet.push_back({5 + i, 5 + (i + 2) % 5});
            pet.push_back({i, 5 + i});
        }
        test_undir("Petersen (n=10, chi=3)", 10, pet, 100);

        vector<pair<int,int>> grot;
        for (int i = 0; i < 5; ++i) {
            grot.push_back({i, (i + 1) % 5});
            grot.push_back({5 + i, (i + 1) % 5});
            grot.push_back({5 + i, (i + 4) % 5});
            grot.push_back({10, 5 + i});
        }
        test_undir("Grotzsch (n=11, chi=4, TF)", 11, grot, 100);

        vector<pair<int,int>> chv = {
            {0,1},{0,4},{0,6},{0,9},{1,2},{1,5},{1,7},{2,3},{2,6},{2,8},
            {3,4},{3,7},{3,9},{4,5},{4,8},{5,10},{5,11},{6,10},{6,11},
            {7,8},{7,11},{8,10},{9,10},{9,11}
        };
        test_undir("Chvatal (n=12, chi=4, TF)", 12, chv, 100);
    }

    // 4. 4-colorable digraphs with strictly positive f (f_v >= 0.3/n) via SA
    cout << "\n=== 4. 4-colorable digraphs with strictly positive f (Psi-SA) ===\n";
    for (int n : {8, 10, 12}) {
        vector<int> col(n);
        for (int i = 0; i < n; ++i) col[i] = i % 4;
        vector<pair<int,int>> edges;
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if (col[u] != col[v]) edges.push_back({u, v});
        Digraph curD(n);
        for (auto [u, v] : edges)
            if (U(rng) < 0.75) { if (U(rng) < 0.5) curD.add_arc(u, v); else curD.add_arc(v, u); }
        QKEnum qk; qk.init(curD, 50000);
        auto curR = minimize_psi(n, qk.maximal_coverages(), rng, 10, 160, true);
        double cur_psi = curR.min_psi, best_psi = cur_psi;
        int viol = 0;
        for (int step = 0; step < 600; ++step) {
            Digraph cand = curD;
            auto [u, v] = edges[rng() % edges.size()];
            int nst = rng() % 3;
            cand.del_arc(u, v); cand.del_arc(v, u);
            if (nst == 1) cand.add_arc(u, v);
            else if (nst == 2) cand.add_arc(v, u);
            qk.init(cand, 50000);
            auto masks = qk.maximal_coverages();
            if (qk.hit_limit) continue;
            auto r = minimize_psi(n, masks, rng, 8, 140, true);
            if (r.min_psi < -1e-5) viol++;
            double temp = 0.03 * pow(0.01, step / 600.0);
            if (r.min_psi < cur_psi || U(rng) < exp((cur_psi - r.min_psi) / temp)) {
                curD = cand; cur_psi = r.min_psi;
                best_psi = min(best_psi, r.min_psi);
            }
        }
        cout << "4-col (f>0) n=" << n << ": violations=" << viol << ", best_psi=" << fixed << setprecision(6) << best_psi << "\n";
    }

    return 0;
}
