#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[20], in[20];
    Digraph(int n_ = 0) : n(n_) { for (int i = 0; i < 20; ++i) out[i] = in[i] = 0; }
    inline void add_arc(int u, int v) { if (u == v) return; out[u] |= (1u << v); in[v] |= (1u << u); }
    inline void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    inline bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_sc() const {
        uint32_t all = (1u << n) - 1u;
        for (int s = 0; s < n; ++s) {
            uint32_t vis = 1u << s, q = 1u << s;
            while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = out[u] & ~vis; vis |= nxt; q |= nxt; }
            if (vis != all) return false;
        }
        return true;
    }
    bool alpha_le_2() const {
        uint32_t all = (1u << n) - 1u;
        for (int u = 0; u < n; ++u) {
            uint32_t non_u = all & ~(out[u] | in[u] | (1u << u)), m = non_u;
            while (m) {
                int v = __builtin_ctz(m); m &= m - 1;
                if (v <= u) continue;
                if (non_u & ~(out[v] | in[v] | (1u << v))) return false;
            }
        }
        return true;
    }
};

struct Constraint { double c[20]; };

// Evaluate B(I*)-heavy-QK for a given (D, w) with alpha(D)<=2
double eval_B_heavy_qk(const Digraph& D, const vector<double>& w) {
    int n = D.n;
    uint32_t all = (1u << n) - 1u;
    uint32_t reach2[20];
    for (int u = 0; u < n; ++u) {
        uint32_t r = (1u << u) | D.out[u], m = D.out[u];
        while (m) { int x = __builtin_ctz(m); m &= m - 1; r |= D.out[x]; }
        reach2[u] = r;
    }
    // Find v* maximizing Phi(v)
    int vstar = -1; double best_phi = -1.0;
    for (int v = 0; v < n; ++v) {
        uint32_t Mv = all & ~(D.out[v] | D.in[v] | (1u << v));
        double val = w[v];
        uint32_t m = D.out[v]; while (m) { int x = __builtin_ctz(m); m &= m - 1; val += w[x]; }
        m = Mv; while (m) { int x = __builtin_ctz(m); m &= m - 1; val += 0.5 * w[x]; }
        if (val > best_phi) { best_phi = val; vstar = v; }
    }
    uint32_t Mv = all & ~(D.out[vstar] | D.in[vstar] | (1u << vstar));
    if (Mv == 0) return 1.0; // v* is a 1-QK
    // Find u* = k(v*) maximizing (w(N^+_M[u]), |N^+_M[u]|)
    int ustar = -1; double best_uw = -1.0; int best_uc = -1;
    uint32_t m = Mv;
    while (m) {
        int u = __builtin_ctz(m); m &= m - 1;
        uint32_t np = ((1u << u) | D.out[u]) & Mv;
        double sw = 0.0; int sc = __builtin_popcount(np);
        uint32_t k = np; while (k) { int x = __builtin_ctz(k); k &= k - 1; sw += w[x]; }
        if (sw > best_uw + 1e-12 || (fabs(sw - best_uw) <= 1e-12 && sc > best_uc)) {
            best_uw = sw; best_uc = sc; ustar = u;
        }
    }
    uint32_t B = all & ~(reach2[vstar] | reach2[ustar]);
    if (B == 0) return 1.0; // I* is already a heavy QK!
    // Check max w(N^+[Q]) over all QKs Q intersecting B
    double best_bqk = 0.0;
    for (int b = 0; b < n; ++b) {
        if (!((B >> b) & 1u)) continue;
        if (reach2[b] == all) {
            double s = w[b];
            uint32_t k = D.out[b]; while (k) { int x = __builtin_ctz(k); k &= k - 1; s += w[x]; }
            best_bqk = max(best_bqk, s);
        }
        uint32_t Mb = all & ~(D.out[b] | D.in[b] | (1u << b));
        uint32_t k = Mb;
        while (k) {
            int y = __builtin_ctz(k); k &= k - 1;
            if ((reach2[b] | reach2[y]) == all) {
                uint32_t np = (1u << b) | (1u << y) | D.out[b] | D.out[y];
                double s = 0.0; uint32_t t = np;
                while (t) { int x = __builtin_ctz(t); t &= t - 1; s += w[x]; }
                best_bqk = max(best_bqk, s);
            }
        }
    }
    return best_bqk;
}

int main() {
    auto t0 = chrono::steady_clock::now();
    mt19937 rng(202612047);

    // First test W7_HIS_PhiQK for B(I*)-heavy-QK
    {
        Digraph D(7);
        vector<pair<int,int>> arcs = {{0,1},{0,2},{1,5},{1,6},{2,1},{2,6},{3,4},{4,1},{4,2},{4,5},{5,0},{5,2},{5,6},{6,3},{6,4}};
        for (auto [u,v] : arcs) D.add_arc(u, v);
        vector<double> w = {1, 40, 40, 1, 64, 25, 32};
        double W = 203.0; for (double& x : w) x /= W;
        cout << "W7_HIS_PhiQK B(I*)-heavy-QK = " << fixed << setprecision(5) << eval_B_heavy_qk(D, w) << "\n";
    }

    // Search for Heavy-IS-surviving witness with max_{v in V} Phi_QK(v) < 0.5 (n=9..12)
    // AND test B(I*)-heavy-QK under Heavy-IS!
    double min_his_all = 1e9, min_his_bqk = 1e9, min_his_vqk_sok0 = 1e9;
    Digraph D_all, D_sok0, D_bqk;
    vector<double> w_all, w_sok0, w_bqk;

    for (int n : {8, 9, 10, 11}) {
        for (int r = 0; r < 18; ++r) {
            Digraph D(n);
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
            for (int t = 0; t < 2 * n * n; ++t) {
                int u = rng() % n, v = rng() % n;
                if (u == v || !D.has_arc(u, v)) continue;
                D.del_arc(u, v);
                if (!D.alpha_le_2() || !D.is_sc()) D.add_arc(u, v);
            }
            if (!D.is_sc() || !D.alpha_le_2()) continue;

            auto eval_his = [&](const Digraph& G, bool min_all, vector<double>& out_w, int& out_1qks) -> double {
                uint32_t all = (1u << n) - 1u;
                uint32_t reach2[20];
                for (int u = 0; u < n; ++u) {
                    uint32_t rr = (1u << u) | G.out[u], m = G.out[u];
                    while (m) { int x = __builtin_ctz(m); m &= m - 1; rr |= G.out[x]; }
                    reach2[u] = rr;
                }
                uint32_t mqk[20] = {0}, vqk = 0;
                out_1qks = 0;
                vector<uint32_t> indep;
                for (int u = 0; u < n; ++u) {
                    indep.push_back(1u << u);
                    if (reach2[u] == all) { out_1qks++; vqk |= (1u << u); }
                }
                for (int u = 0; u < n; ++u) {
                    uint32_t non_u = all & ~(G.out[u] | G.in[u] | (1u << u)), m = non_u;
                    while (m) {
                        int v = __builtin_ctz(m); m &= m - 1; if (v <= u) continue;
                        indep.push_back((1u << u) | (1u << v));
                        if ((reach2[u] | reach2[v]) == all) {
                            mqk[u] |= (1u << v); mqk[v] |= (1u << u); vqk |= (1u << u) | (1u << v);
                        }
                    }
                }
                if (vqk == 0) return 2.0;
                vector<Constraint> cons;
                for (uint32_t S : indep) {
                    uint32_t np = 0, m = S;
                    while (m) { int u = __builtin_ctz(m); m &= m - 1; np |= G.out[u]; }
                    np &= ~S;
                    Constraint C; for (int i = 0; i < n; ++i) C.c[i] = 0.0;
                    for (int i = 0; i < n; ++i) { if ((S >> i) & 1u) C.c[i] += 1.0; if ((np >> i) & 1u) C.c[i] -= 1.0; }
                    cons.push_back(C);
                }
                double best = 2.0;
                vector<double> cur(n, 1.0 / n);
                for (int it = 0; it < 140; ++it) {
                    double step = 0.28 / sqrt(1.0 + 0.12 * it);
                    double wv = -1e9; int wi = -1;
                    for (int c = 0; c < (int)cons.size(); ++c) {
                        double v = 0.0; for (int i = 0; i < n; ++i) v += cons[c].c[i] * cur[i];
                        if (v > wv) { wv = v; wi = c; }
                    }
                    double mp = -1.0; int mv = -1;
                    for (int v = 0; v < n; ++v) {
                        if (!min_all && !((vqk >> v) & 1u)) continue;
                        double val = cur[v];
                        uint32_t m = G.out[v]; while (m) { int x = __builtin_ctz(m); m &= m - 1; val += cur[x]; }
                        m = mqk[v]; while (m) { int x = __builtin_ctz(m); m &= m - 1; val += 0.5 * cur[x]; }
                        if (val > mp) { mp = val; mv = v; }
                    }
                    if (wv < -1e-5 && mp < best) { best = mp; out_w = cur; }
                    vector<double> g(n, 0.0);
                    if (wv >= -1e-4) for (int i = 0; i < n; ++i) g[i] += cons[wi].c[i];
                    if (wv < 0.01 && mv >= 0) {
                        g[mv] += 1.2;
                        uint32_t m = G.out[mv]; while (m) { int x = __builtin_ctz(m); m &= m - 1; g[x] += 1.2; }
                        m = mqk[mv]; while (m) { int x = __builtin_ctz(m); m &= m - 1; g[x] += 0.6; }
                    }
                    double mx = -1e18;
                    for (int i = 0; i < n; ++i) { cur[i] = log(max(cur[i], 1e-12)) - step * g[i]; mx = max(mx, cur[i]); }
                    double s = 0.0; for (int i = 0; i < n; ++i) { cur[i] = exp(cur[i] - mx); s += cur[i]; }
                    for (int i = 0; i < n; ++i) cur[i] /= s;
                }
                return best;
            };

            vector<double> cur_w; int c1 = 0;
            double cur_sc = eval_his(D, (r % 2 == 0), cur_w, c1);
            for (int st = 0; st < 200; ++st) {
                Digraph cand = D;
                int u = rng() % n, v = rng() % (n - 1); if (v >= u) v++;
                if (rng() & 1) {
                    if (cand.has_arc(u, v)) { cand.del_arc(u, v); cand.add_arc(v, u); }
                    else if (cand.has_arc(v, u)) { cand.del_arc(v, u); cand.add_arc(u, v); }
                    else cand.add_arc(u, v);
                } else {
                    if (cand.has_arc(u, v) || cand.has_arc(v, u)) { cand.del_arc(u, v); cand.del_arc(v, u); }
                    else cand.add_arc(u, v);
                }
                if (!cand.is_sc() || !cand.alpha_le_2()) continue;
                vector<double> cw; int q1 = 0;
                double val = eval_his(cand, (r % 2 == 0), cw, q1);
                if (val < 1.5) {
                    double bq = eval_B_heavy_qk(cand, cw);
                    if (bq < min_his_bqk) { min_his_bqk = bq; D_bqk = cand; w_bqk = cw; }
                    if (r % 2 == 0 && val < min_his_all) { min_his_all = val; D_all = cand; w_all = cw; }
                    if (r % 2 == 1 && q1 == 0 && val < min_his_vqk_sok0) { min_his_vqk_sok0 = val; D_sok0 = cand; w_sok0 = cw; }
                }
                double temp = 0.03 * (1.0 - (double)st / 200) + 0.002;
                if (val < cur_sc || exp((cur_sc - val) / temp) > (double)(rng() % 10000) / 10000.0) {
                    D = cand; cur_sc = val;
                }
            }
        }
    }
    cout << "min_HIS_all=" << fixed << setprecision(5) << min_his_all
         << " | min_HIS_vqk_sok0=" << min_his_vqk_sok0
         << " | min_HIS_B_heavy_QK=" << min_his_bqk
         << " | elapsed=" << setprecision(2) << chrono::duration<double>(chrono::steady_clock::now() - t0).count() << "s\n";

    auto dump = [](const string& tag, const Digraph& D, const vector<double>& w) {
        if (D.n == 0) return;
        cout << tag << " n=" << D.n << "\n  ARCS:";
        for (int u = 0; u < D.n; ++u) for (int v = 0; v < D.n; ++v) if (D.has_arc(u, v)) cout << " (" << u << "," << v << ")";
        cout << "\n  W:"; for (double x : w) cout << " " << fixed << setprecision(6) << x; cout << "\n";
    };
    if (min_his_all < 0.5) dump("WITNESS_HIS_ALL", D_all, w_all);
    if (min_his_vqk_sok0 < 0.5) dump("WITNESS_HIS_SOK0", D_sok0, w_sok0);
    if (min_his_bqk < 0.6) dump("WITNESS_HIS_BQK", D_bqk, w_bqk);
    return 0;
}
