#include "lp_common.hpp"
#include <iostream>
#include <iomanip>
#include <random>

using namespace std;

// Return max lifted gap for a specific pivot v, or -1e9 if no >=1/2 QK of H_v exists.
static double pivot_best_gap(int n, const vector<uint32_t>& out, const vector<double>& w, int v) {
    double Wtot = 0.0;
    for (double x : w) Wtot += x;
    if (Wtot <= 1e-12) return 1.0;
    uint32_t full = (1u << n) - 1u;
    uint32_t rem = full & ~((1u << v) | out[v]);
    vector<int> verts;
    for (int i = 0; i < n; ++i) if ((rem >> i) & 1u) verts.push_back(i);
    int k = (int)verts.size();
    if (k == 0) return 0.5;
    double Wh = 0.0;
    for (int u : verts) Wh += w[u];
    vector<uint32_t> hout(k, 0);
    for (int a = 0; a < k; ++a)
        for (int b = 0; b < k; ++b)
            if ((out[verts[a]] >> verts[b]) & 1u) hout[a] |= (1u << b);
    auto hqks = all_qks(k, hout);
    double best_gap = -1e9;
    for (uint32_t hq : hqks) {
        uint32_t hcov = hq, qq = hq;
        while (qq) { int a = __builtin_ctz(qq); qq &= qq - 1; hcov |= hout[a]; }
        double wh = 0.0;
        for (int a = 0; a < k; ++a) if ((hcov >> a) & 1u) wh += w[verts[a]];
        if (wh + 1e-11 < 0.5 * Wh) continue;
        uint32_t qD = 0; bool hit_v = false;
        qq = hq;
        while (qq) {
            int a = __builtin_ctz(qq); qq &= qq - 1;
            int u = verts[a]; qD |= (1u << u);
            if ((out[u] >> v) & 1u) hit_v = true;
        }
        if (!hit_v) qD |= (1u << v);
        uint32_t dcov = qD; qq = qD;
        while (qq) { int u = __builtin_ctz(qq); qq &= qq - 1; dcov |= out[u]; }
        double wd = 0.0;
        for (int i = 0; i < n; ++i) if ((dcov >> i) & 1u) wd += w[i];
        double gap = (wd - 0.5 * Wtot) / Wtot;
        if (gap > best_gap) best_gap = gap;
    }
    return best_gap;
}

static int pick_pivot(int n, const vector<uint32_t>& out, const vector<double>& w, int rule) {
    auto w_mask = [&](uint32_t m) {
        double s = 0;
        for (int i = 0; i < n; ++i) if ((m >> i) & 1u) s += w[i];
        return s;
    };
    int best_v = 0;
    double best_val = 1e18;
    for (int v = 0; v < n; ++v) {
        double val = 0;
        if (rule == 0) val = w_mask((1u << v) | out[v]);       // min w(N^+[v])
        else if (rule == 1) val = w_mask(out[v]) - w[v];       // min w(N^+(v)) - w(v)
        else val = w_mask(out[v]);                             // min w(N^+(v))
        if (val < best_val) { best_val = val; best_v = v; }
    }
    return best_v;
}

int main() {
    mt19937 rng(202612);
    const char* rnames[3] = {"min w(N^+[v])", "min w(N^+(v))-w(v)", "min w(N^+(v))"};

    for (int cls = 0; cls < 2; ++cls) {
        cout << (cls == 0 ? "=== ADVERSARIAL SA: SEMICOMPLETE ===" : "=== ADVERSARIAL SA: GENERAL ===") << endl;
        for (int rule = 0; rule < 3; ++rule) {
            double global_min = 1.0;
            int fails = 0;
            int ex_n = 0;
            vector<uint32_t> ex_out;
            vector<double> ex_w;
            for (int n : {6, 7, 8}) {
                int restarts = (n <= 7) ? 40 : 25;
                for (int rep = 0; rep < restarts; ++rep) {
                    vector<uint32_t> out(n, 0);
                    for (int i = 0; i < n; ++i)
                        for (int j = i + 1; j < n; ++j) {
                            if (cls == 0) {
                                int r = rng() % 10;
                                if (r < 5) out[i] |= (1u << j);
                                else if (r < 9) out[j] |= (1u << i);
                                else { out[i] |= (1u << j); out[j] |= (1u << i); }
                            } else {
                                int r = rng() % 10;
                                if (r < 4) out[i] |= (1u << j);
                                else if (r < 8) out[j] |= (1u << i);
                                else if (r == 8) { out[i] |= (1u << j); out[j] |= (1u << i); }
                            }
                        }
                    vector<double> w(n);
                    for (int i = 0; i < n; ++i) w[i] = (double)(rng() % 100 + 1);
                    int pv = pick_pivot(n, out, w, rule);
                    double cg = pivot_best_gap(n, out, w, pv);
                    for (int st = 0; st < 300; ++st) {
                        if (st % 2 == 0) {
                            int idx = rng() % n;
                            double ow = w[idx];
                            if (rng() % 5 == 0) w[idx] = 0.0;
                            else w[idx] = max(0.0, w[idx] + uniform_real_distribution<double>(-40.0, 40.0)(rng));
                            int npv = pick_pivot(n, out, w, rule);
                            double ng = pivot_best_gap(n, out, w, npv);
                            if (ng <= cg || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cg - ng) / (0.03 * pow(0.02, (double)st/300.0)))) {
                                cg = ng;
                            } else w[idx] = ow;
                        } else {
                            int i = rng() % n, j = rng() % n;
                            if (i == j) continue;
                            if (i > j) swap(i, j);
                            uint32_t oi = out[i], oj = out[j];
                            int ns = (cls == 0) ? (1 + rng() % 3) : (rng() % 4);
                            out[i] = (out[i] & ~(1u << j)) | (((ns >> 1) & 1u) << j);
                            out[j] = (out[j] & ~(1u << i)) | ((ns & 1u) << i);
                            int npv = pick_pivot(n, out, w, rule);
                            double ng = pivot_best_gap(n, out, w, npv);
                            if (ng <= cg || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cg - ng) / (0.03 * pow(0.02, (double)st/300.0)))) {
                                cg = ng;
                            } else { out[i] = oi; out[j] = oj; }
                        }
                        if (cg < global_min) {
                            global_min = cg;
                            ex_n = n; ex_out = out; ex_w = w;
                        }
                        if (cg < -1e-7) fails++;
                    }
                }
            }
            cout << "  Rule " << setw(20) << rnames[rule] << ": fails=" << fails
                 << " global_min=" << fixed << setprecision(6) << global_min;
            if (global_min < -1e-7) {
                cout << " (n=" << ex_n << ", w=";
                for (double x : ex_w) cout << setprecision(1) << x << " ";
                cout << ")";
            }
            cout << endl;
        }
    }
    return 0;
}
