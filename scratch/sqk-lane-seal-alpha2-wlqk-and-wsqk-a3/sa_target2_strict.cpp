#include <algorithm>
#include <chrono>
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
    uint32_t out[20];
    uint32_t in[20];

    Digraph(int n_ = 0) : n(n_) {
        for (int i = 0; i < 20; ++i) out[i] = in[i] = 0;
    }
    inline void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    inline void del_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    inline bool has_arc(int u, int v) const {
        return (out[u] >> v) & 1u;
    }
    bool is_sc() const {
        uint32_t all = (1u << n) - 1u;
        for (int s = 0; s < n; ++s) {
            uint32_t vis = 1u << s, q = 1u << s;
            while (q) {
                int u = __builtin_ctz(q);
                q &= q - 1;
                uint32_t nxt = out[u] & ~vis;
                vis |= nxt;
                q |= nxt;
            }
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
                int v = __builtin_ctz(m);
                m &= m - 1;
                if (v <= u) continue;
                if (non_u & ~(out[v] | in[v] | (1u << v))) return false;
            }
        }
        return true;
    }
};

struct Constraint {
    // sum c[i]*w[i] < 0 required for survival
    double c[20];
};

struct EvalRes {
    bool survives_all = false;
    bool sok_empty = false;
    double min_phi_vqk = 1e9;
    double min_phi_all = 1e9;
    double min_margin = -1.0;
    double max_qk_at_best = 1.0;
    int vqk_cnt = 0;
    int one_qks = 0;
    int nonqk_e = 0;
    vector<double> best_w;
};

EvalRes eval_strict(const Digraph& D, bool require_safe_locked, int iters = 160) {
    EvalRes res;
    int n = D.n;
    uint32_t all = (1u << n) - 1u;

    uint32_t reach2[20];
    for (int u = 0; u < n; ++u) {
        uint32_t r = (1u << u) | D.out[u];
        uint32_t m = D.out[u];
        while (m) { int x = __builtin_ctz(m); m &= m - 1; r |= D.out[x]; }
        reach2[u] = r;
    }

    uint32_t mqk[20] = {0};
    bool is_1qk[20] = {false};
    uint32_t vqk_mask = 0;
    vector<uint32_t> indep_masks;
    for (int u = 0; u < n; ++u) {
        indep_masks.push_back(1u << u);
        if (reach2[u] == all) { is_1qk[u] = true; res.one_qks++; vqk_mask |= (1u << u); }
    }
    for (int u = 0; u < n; ++u) {
        uint32_t non_u = all & ~(D.out[u] | D.in[u] | (1u << u));
        uint32_t m = non_u;
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            if (v <= u) continue;
            indep_masks.push_back((1u << u) | (1u << v));
            if ((reach2[u] | reach2[v]) == all) {
                mqk[u] |= (1u << v);
                mqk[v] |= (1u << u);
                vqk_mask |= (1u << u) | (1u << v);
            } else {
                res.nonqk_e++;
            }
        }
    }
    res.vqk_cnt = __builtin_popcount(vqk_mask);
    res.sok_empty = (res.one_qks == 0);
    if (vqk_mask == 0) return res;

    // Build survival constraints: sum c[i]*w[i] < 0
    vector<Constraint> cons;
    for (uint32_t S : indep_masks) {
        uint32_t nplus = 0, r2S = 0, inS = 0;
        uint32_t m = S;
        while (m) {
            int u = __builtin_ctz(m); m &= m - 1;
            nplus |= D.out[u];
            r2S |= reach2[u];
            inS |= D.in[u];
        }
        nplus &= ~S;
        uint32_t np_closed = S | nplus;

        // 1. Heavy-IS: w(S) - w(N+(S)) < 0
        {
            Constraint C;
            for (int i = 0; i < n; ++i) C.c[i] = 0.0;
            for (int i = 0; i < n; ++i) {
                if ((S >> i) & 1u) C.c[i] += 1.0;
                if ((nplus >> i) & 1u) C.c[i] -= 1.0;
            }
            cons.push_back(C);
        }
        if (require_safe_locked) {
            // 2. Safe-Out-Heavy-IS: w(S) + w(U_safe) - w(U_risk) < 0
            uint32_t usafe = 0;
            uint32_t um = nplus;
            while (um) {
                int u = __builtin_ctz(um); um &= um - 1;
                if ((D.in[u] & ~np_closed) == 0) usafe |= (1u << u);
            }
            uint32_t urisk = nplus & ~usafe;
            if (usafe != 0) {
                Constraint C;
                for (int i = 0; i < n; ++i) C.c[i] = 0.0;
                for (int i = 0; i < n; ++i) {
                    if (((S | usafe) >> i) & 1u) C.c[i] += 1.0;
                    if ((urisk >> i) & 1u) C.c[i] -= 1.0;
                }
                cons.push_back(C);
            }
            // 3. Locked-2-Reach: if N-(S) cap B(S) == 0, need w(N+[S]) - w(N2_only(S)) < 0
            uint32_t B = all & ~r2S;
            if ((inS & B) == 0 && B != 0) {
                uint32_t n2_only = r2S & ~np_closed;
                Constraint C;
                for (int i = 0; i < n; ++i) C.c[i] = 0.0;
                for (int i = 0; i < n; ++i) {
                    if ((np_closed >> i) & 1u) C.c[i] += 1.0;
                    if ((n2_only >> i) & 1u) C.c[i] -= 1.0;
                }
                cons.push_back(C);
            }
        }
    }

    vector<uint32_t> qk_nplus;
    for (int u = 0; u < n; ++u) {
        if (is_1qk[u]) qk_nplus.push_back((1u << u) | D.out[u]);
        uint32_t m = mqk[u];
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            if (v > u) qk_nplus.push_back((1u << u) | (1u << v) | D.out[u] | D.out[v]);
        }
    }

    double best_phi = 1e9;
    double best_phi_all = 1e9;
    bool found = false;
    vector<double> best_w;

    auto run_opt = [&](double lambda_phi, bool minimize_all) {
        vector<double> cur(n, 1.0 / n);
        for (int it = 0; it < iters; ++it) {
            double step = 0.28 / sqrt(1.0 + 0.12 * it);
            double worst_viol = -1e9;
            int worst_idx = -1;
            for (int c = 0; c < (int)cons.size(); ++c) {
                double val = 0.0;
                for (int i = 0; i < n; ++i) val += cons[c].c[i] * cur[i];
                if (val > worst_viol) { worst_viol = val; worst_idx = c; }
            }
            double max_phi_vqk = -1.0, max_phi_all = -1.0;
            int max_v = -1;
            for (int v = 0; v < n; ++v) {
                double val = cur[v];
                uint32_t m = D.out[v];
                while (m) { int x = __builtin_ctz(m); m &= m - 1; val += cur[x]; }
                m = mqk[v];
                while (m) { int x = __builtin_ctz(m); m &= m - 1; val += 0.5 * cur[x]; }
                if (val > max_phi_all) {
                    max_phi_all = val;
                    if (minimize_all) max_v = v;
                }
                if (((vqk_mask >> v) & 1u) && val > max_phi_vqk) {
                    max_phi_vqk = val;
                    if (!minimize_all) max_v = v;
                }
            }
            if (worst_viol < -1e-6) {
                found = true;
                if (max_phi_all < best_phi_all) best_phi_all = max_phi_all;
                if (max_phi_vqk < best_phi) {
                    best_phi = max_phi_vqk;
                    best_w = cur;
                    res.min_margin = -worst_viol;
                }
            }
            vector<double> g(n, 0.0);
            if (worst_viol >= -1e-4) {
                for (int i = 0; i < n; ++i) g[i] += cons[worst_idx].c[i];
            }
            if (worst_viol < 0.01 && max_v >= 0) {
                g[max_v] += lambda_phi;
                uint32_t m = D.out[max_v];
                while (m) { int x = __builtin_ctz(m); m &= m - 1; g[x] += lambda_phi; }
                m = mqk[max_v];
                while (m) { int x = __builtin_ctz(m); m &= m - 1; g[x] += 0.5 * lambda_phi; }
            }
            double mx = -1e18;
            for (int i = 0; i < n; ++i) {
                double z = log(max(cur[i], 1e-12)) - step * g[i];
                if (z > mx) mx = z;
                cur[i] = z;
            }
            double sum = 0.0;
            for (int i = 0; i < n; ++i) { cur[i] = exp(cur[i] - mx); sum += cur[i]; }
            for (int i = 0; i < n; ++i) cur[i] /= sum;
        }
    };

    run_opt(0.7, false);
    run_opt(1.5, false);
    run_opt(1.0, true);

    if (found) {
        res.survives_all = true;
        res.min_phi_vqk = best_phi;
        res.min_phi_all = best_phi_all;
        res.best_w = best_w;
        double mxq = 0.0;
        for (uint32_t mask : qk_nplus) {
            double s = 0.0;
            uint32_t m = mask;
            while (m) { int x = __builtin_ctz(m); m &= m - 1; s += best_w[x]; }
            if (s > mxq) mxq = s;
        }
        res.max_qk_at_best = mxq;
    }
    return res;
}

Digraph random_a2(int n, bool oriented, mt19937& rng) {
    Digraph D(n);
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j) {
            if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
            if (!oriented && (rng() % 8 == 0)) { D.add_arc(i, j); D.add_arc(j, i); }
        }
    for (int t = 0; t < n * n; ++t) {
        int u = rng() % n, v = rng() % n;
        if (u == v || !D.has_arc(u, v)) continue;
        bool rev = D.has_arc(v, u);
        D.del_arc(u, v); if (rev) D.del_arc(v, u);
        if (!D.alpha_le_2() || !D.is_sc()) { D.add_arc(u, v); if (rev) D.add_arc(v, u); }
    }
    return D;
}

int main() {
    auto t0 = chrono::steady_clock::now();
    mt19937 rng(202612042);

    cout << "=== Target 2 Strict Survival (Heavy-IS + Safe-Out-Heavy-IS + Locked-2-Reach) ===\n";
    vector<pair<int,bool>> cfgs = {
        {7, true}, {8, true}, {9, true}, {10, true}, {11, true}, {12, true},
        {8, false}, {10, false}
    };

    double global_best_vqk = 1e9, global_best_all = 1e9;
    Digraph best_D_vqk;
    EvalRes best_R_vqk;

    for (auto [n, ori] : cfgs) {
        double best_vqk = 1e9, best_all = 1e9, best_sok0_vqk = 1e9;
        int surv = 0, sok0_surv = 0, vqk_lt_n = 0;
        Digraph bD(n); EvalRes bR;

        int restarts = (n <= 9) ? 16 : 10;
        int steps = (n <= 9) ? 240 : 140;

        for (int r = 0; r < restarts; ++r) {
            Digraph D = random_a2(n, ori, rng);
            if (!D.is_sc() || !D.alpha_le_2()) continue;
            EvalRes cur = eval_strict(D, true, 120);
            double cur_sc = cur.survives_all ? cur.min_phi_vqk : (2.0 - 0.02 * cur.nonqk_e);

            for (int st = 0; st < steps; ++st) {
                Digraph cand = D;
                int u = rng() % n, v = rng() % (n - 1);
                if (v >= u) v++;
                int op = rng() % 3;
                if (op == 0) {
                    if (cand.has_arc(u, v) && !cand.has_arc(v, u)) { cand.del_arc(u, v); cand.add_arc(v, u); }
                    else if (cand.has_arc(v, u) && !cand.has_arc(u, v)) { cand.del_arc(v, u); cand.add_arc(u, v); }
                    else cand.add_arc(u, v);
                } else if (op == 1) {
                    if (cand.has_arc(u, v) || cand.has_arc(v, u)) { cand.del_arc(u, v); cand.del_arc(v, u); }
                    else cand.add_arc(u, v);
                } else {
                    if (!ori) { if (cand.has_arc(u, v)) cand.del_arc(u, v); else cand.add_arc(u, v); }
                    else { if (cand.has_arc(u, v)) { cand.del_arc(u, v); cand.add_arc(v, u); } else { cand.del_arc(v, u); cand.add_arc(u, v); } }
                }
                if (!cand.is_sc() || !cand.alpha_le_2()) continue;
                EvalRes er = eval_strict(cand, true, 120);
                if (er.survives_all) {
                    surv++;
                    if (er.vqk_cnt < n) vqk_lt_n++;
                    if (er.min_phi_all < best_all) best_all = er.min_phi_all;
                    if (er.min_phi_vqk < best_vqk) { best_vqk = er.min_phi_vqk; bD = cand; bR = er; }
                    if (er.sok_empty) {
                        sok0_surv++;
                        if (er.min_phi_vqk < best_sok0_vqk) best_sok0_vqk = er.min_phi_vqk;
                    }
                }
                double cand_sc = er.survives_all ? er.min_phi_vqk : (2.0 - 0.02 * er.nonqk_e);
                double temp = 0.03 * (1.0 - (double)st / steps) + 0.002;
                if (cand_sc < cur_sc || exp((cur_sc - cand_sc) / temp) > (double)(rng() % 10000) / 10000.0) {
                    D = cand; cur = er; cur_sc = cand_sc;
                }
            }
        }
        if (best_vqk < global_best_vqk) { global_best_vqk = best_vqk; best_D_vqk = bD; best_R_vqk = bR; }
        if (best_all < global_best_all) global_best_all = best_all;

        cout << "n=" << setw(2) << n << (ori ? " ori" : " dig")
             << " | surv=" << setw(4) << surv
             << " | sok0=" << setw(4) << sok0_surv
             << " | vqk<n=" << setw(4) << vqk_lt_n
             << " | min_PhiVQK=" << fixed << setprecision(5) << (best_vqk < 10 ? best_vqk : -1.0)
             << " | min_PhiAll=" << setprecision(5) << (best_all < 10 ? best_all : -1.0)
             << " | min_sok0=" << setprecision(5) << (best_sok0_vqk < 10 ? best_sok0_vqk : -1.0) << "\n";
    }

    auto t1 = chrono::steady_clock::now();
    cout << "GLOBAL min_PhiVQK=" << fixed << setprecision(6) << global_best_vqk
         << " min_PhiAll=" << global_best_all
         << " elapsed=" << setprecision(2) << chrono::duration<double>(t1 - t0).count() << "s\n";
    if (global_best_vqk < 0.51) {
        cout << "STRICT WITNESS n=" << best_D_vqk.n << " PhiVQK=" << global_best_vqk
             << " PhiAll=" << best_R_vqk.min_phi_all << " vqk=" << best_R_vqk.vqk_cnt
             << " 1qks=" << best_R_vqk.one_qks << " margin=" << best_R_vqk.min_margin << "\nARCS:";
        for (int u = 0; u < best_D_vqk.n; ++u)
            for (int v = 0; v < best_D_vqk.n; ++v)
                if (best_D_vqk.has_arc(u, v)) cout << " (" << u << "," << v << ")";
        cout << "\nW:";
        for (double x : best_R_vqk.best_w) cout << " " << setprecision(6) << x;
        cout << "\n";
    }
    return 0;
}
