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
            uint32_t non_u = all & ~(out[u] | in[u] | (1u << u));
            uint32_t m = non_u;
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

struct Res {
    bool surv_his = false;
    bool surv_all3 = false;
    int one_qks = 0;
    int vqk_cnt = 0;
    double min_phi_vqk_his = 1e9;
    double min_phi_all_his = 1e9;
    double min_phi_vqk_all3 = 1e9;
    vector<double> best_w;
};

Res eval_both(const Digraph& D, int iters = 150) {
    Res res;
    int n = D.n;
    uint32_t all = (1u << n) - 1u;
    uint32_t reach2[20];
    for (int u = 0; u < n; ++u) {
        uint32_t r = (1u << u) | D.out[u], m = D.out[u];
        while (m) { int x = __builtin_ctz(m); m &= m - 1; r |= D.out[x]; }
        reach2[u] = r;
    }
    uint32_t mqk[20] = {0}, vqk_mask = 0;
    vector<uint32_t> indep;
    for (int u = 0; u < n; ++u) {
        indep.push_back(1u << u);
        if (reach2[u] == all) { res.one_qks++; vqk_mask |= (1u << u); }
    }
    for (int u = 0; u < n; ++u) {
        uint32_t non_u = all & ~(D.out[u] | D.in[u] | (1u << u)), m = non_u;
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            if (v <= u) continue;
            indep.push_back((1u << u) | (1u << v));
            if ((reach2[u] | reach2[v]) == all) {
                mqk[u] |= (1u << v); mqk[v] |= (1u << u);
                vqk_mask |= (1u << u) | (1u << v);
            }
        }
    }
    res.vqk_cnt = __builtin_popcount(vqk_mask);
    if (vqk_mask == 0) return res;

    vector<Constraint> cons_his, cons_all3;
    for (uint32_t S : indep) {
        uint32_t nplus = 0, r2S = 0, inS = 0, m = S;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; nplus |= D.out[u]; r2S |= reach2[u]; inS |= D.in[u]; }
        nplus &= ~S;
        uint32_t np_cl = S | nplus;
        Constraint C; for (int i = 0; i < n; ++i) C.c[i] = 0.0;
        for (int i = 0; i < n; ++i) { if ((S >> i) & 1u) C.c[i] += 1.0; if ((nplus >> i) & 1u) C.c[i] -= 1.0; }
        cons_his.push_back(C);
        cons_all3.push_back(C);

        uint32_t usafe = 0, um = nplus;
        while (um) { int u = __builtin_ctz(um); um &= um - 1; if ((D.in[u] & ~np_cl) == 0) usafe |= (1u << u); }
        uint32_t urisk = nplus & ~usafe;
        if (usafe) {
            Constraint C2; for (int i = 0; i < n; ++i) C2.c[i] = 0.0;
            for (int i = 0; i < n; ++i) { if (((S | usafe) >> i) & 1u) C2.c[i] += 1.0; if ((urisk >> i) & 1u) C2.c[i] -= 1.0; }
            cons_all3.push_back(C2);
        }
        uint32_t B = all & ~r2S;
        if ((inS & B) == 0 && B != 0) {
            uint32_t n2o = r2S & ~np_cl;
            Constraint C3; for (int i = 0; i < n; ++i) C3.c[i] = 0.0;
            for (int i = 0; i < n; ++i) { if ((np_cl >> i) & 1u) C3.c[i] += 1.0; if ((n2o >> i) & 1u) C3.c[i] -= 1.0; }
            cons_all3.push_back(C3);
        }
    }

    auto solve = [&](const vector<Constraint>& cons, bool min_all, double& out_val, vector<double>* out_w) -> bool {
        bool ok = false;
        double best = 1e9;
        for (double lam : {0.7, 1.4}) {
            vector<double> cur(n, 1.0 / n);
            for (int it = 0; it < iters; ++it) {
                double step = 0.28 / sqrt(1.0 + 0.12 * it);
                double wv = -1e9; int wi = -1;
                for (int c = 0; c < (int)cons.size(); ++c) {
                    double v = 0.0; for (int i = 0; i < n; ++i) v += cons[c].c[i] * cur[i];
                    if (v > wv) { wv = v; wi = c; }
                }
                double mp = -1.0; int mv = -1;
                for (int v = 0; v < n; ++v) {
                    if (!min_all && !((vqk_mask >> v) & 1u)) continue;
                    double val = cur[v];
                    uint32_t m = D.out[v]; while (m) { int x = __builtin_ctz(m); m &= m - 1; val += cur[x]; }
                    m = mqk[v]; while (m) { int x = __builtin_ctz(m); m &= m - 1; val += 0.5 * cur[x]; }
                    if (val > mp) { mp = val; mv = v; }
                }
                if (wv < -1e-6) {
                    ok = true;
                    if (mp < best) { best = mp; if (out_w) *out_w = cur; }
                }
                vector<double> g(n, 0.0);
                if (wv >= -1e-4) for (int i = 0; i < n; ++i) g[i] += cons[wi].c[i];
                if (wv < 0.01 && mv >= 0) {
                    g[mv] += lam;
                    uint32_t m = D.out[mv]; while (m) { int x = __builtin_ctz(m); m &= m - 1; g[x] += lam; }
                    m = mqk[mv]; while (m) { int x = __builtin_ctz(m); m &= m - 1; g[x] += 0.5 * lam; }
                }
                double mx = -1e18;
                for (int i = 0; i < n; ++i) { cur[i] = log(max(cur[i], 1e-12)) - step * g[i]; mx = max(mx, cur[i]); }
                double s = 0.0; for (int i = 0; i < n; ++i) { cur[i] = exp(cur[i] - mx); s += cur[i]; }
                for (int i = 0; i < n; ++i) cur[i] /= s;
            }
        }
        out_val = best;
        return ok;
    };

    res.surv_his = solve(cons_his, false, res.min_phi_vqk_his, nullptr);
    if (res.surv_his) solve(cons_his, true, res.min_phi_all_his, nullptr);
    res.surv_all3 = solve(cons_all3, false, res.min_phi_vqk_all3, &res.best_w);
    return res;
}

int main() {
    mt19937 rng(202612044);
    for (int n : {8, 9, 10, 11}) {
        int sok0_found = 0, sok0_his = 0, sok0_all3 = 0;
        double min_all3_sok0 = 1e9, min_his_all = 1e9, min_his_vqk_sok0 = 1e9;
        Digraph bD(n); Res bR;
        for (int r = 0; r < 25; ++r) {
            // Start with sparse alpha=2 SC digraph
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
            Res cur = eval_both(D, 100);
            double cur_sc = cur.one_qks * 2.0 + (cur.surv_all3 ? cur.min_phi_vqk_all3 : (cur.surv_his ? 1.0 + cur.min_phi_vqk_his : 3.0));
            for (int st = 0; st < 220; ++st) {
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
                Res er = eval_both(cand, 100);
                if (er.surv_his && er.min_phi_all_his < min_his_all) min_his_all = er.min_phi_all_his;
                if (er.one_qks == 0) {
                    sok0_found++;
                    if (er.surv_his) {
                        sok0_his++;
                        if (er.min_phi_vqk_his < min_his_vqk_sok0) min_his_vqk_sok0 = er.min_phi_vqk_his;
                    }
                    if (er.surv_all3) {
                        sok0_all3++;
                        if (er.min_phi_vqk_all3 < min_all3_sok0) { min_all3_sok0 = er.min_phi_vqk_all3; bD = cand; bR = er; }
                    }
                }
                double cand_sc = er.one_qks * 2.0 + (er.surv_all3 ? er.min_phi_vqk_all3 : (er.surv_his ? 1.0 + er.min_phi_vqk_his : 3.0));
                double temp = 0.08 * (1.0 - (double)st / 220) + 0.005;
                if (cand_sc < cur_sc || exp((cur_sc - cand_sc) / temp) > (double)(rng() % 10000) / 10000.0) {
                    D = cand; cur = er; cur_sc = cand_sc;
                }
            }
        }
        cout << "n=" << setw(2) << n
             << " | sok0=" << setw(4) << sok0_found
             << " | sok0_HIS=" << setw(4) << sok0_his
             << " | sok0_ALL3=" << setw(4) << sok0_all3
             << " | min_HIS_all=" << fixed << setprecision(5) << (min_his_all < 10 ? min_his_all : -1.0)
             << " | min_HIS_vqk_sok0=" << (min_his_vqk_sok0 < 10 ? min_his_vqk_sok0 : -1.0)
             << " | min_ALL3_vqk_sok0=" << (min_all3_sok0 < 10 ? min_all3_sok0 : -1.0) << "\n";
        if (min_all3_sok0 < 0.51) {
            cout << "  ALL3 SOK0 WITNESS n=" << bD.n << " PhiVQK=" << min_all3_sok0 << " vqk=" << bR.vqk_cnt << "\n  ARCS:";
            for (int u = 0; u < bD.n; ++u) for (int v = 0; v < bD.n; ++v) if (bD.has_arc(u, v)) cout << " (" << u << "," << v << ")";
            cout << "\n  W:"; for (double x : bR.best_w) cout << " " << setprecision(6) << x; cout << "\n";
        }
    }
    return 0;
}
