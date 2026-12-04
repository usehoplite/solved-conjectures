#include "lp_common.hpp"
#include <iostream>
#include <iomanip>
#include <random>

using namespace std;

int main() {
    mt19937 rng(12345);
    double min_qsok_lp = 1.0, min_vsok_lp = 1.0;
    int total_evals = 0, irred_evals = 0, qsok_fails = 0, vsok_fails = 0;
    int best_n = 0, best_k1 = 0;
    vector<uint32_t> best_out;

    for (auto [k1, k2] : vector<pair<int,int>>{{4,4},{5,4},{5,5},{6,5},{6,6},{7,6},{7,7}}) {
        int n = k1 + k2;
        int restarts = (n <= 11) ? 40 : 20;
        for (int rep = 0; rep < restarts; ++rep) {
            vector<uint32_t> out(n, 0);
            for (int i = 0; i < k1; ++i)
                for (int j = i + 1; j < k1; ++j) {
                    int r = rng() % 5;
                    if (r < 2) out[i] |= (1u << j);
                    else if (r < 4) out[j] |= (1u << i);
                    else { out[i] |= (1u << j); out[j] |= (1u << i); }
                }
            for (int i = k1; i < n; ++i)
                for (int j = i + 1; j < n; ++j) {
                    int r = rng() % 5;
                    if (r < 2) out[i] |= (1u << j);
                    else if (r < 4) out[j] |= (1u << i);
                    else { out[i] |= (1u << j); out[j] |= (1u << i); }
                }
            for (int i = 0; i < k1; ++i)
                for (int j = k1; j < n; ++j) {
                    int r = rng() % 4;
                    if (r == 1) out[i] |= (1u << j);
                    else if (r == 2) out[j] |= (1u << i);
                    else if (r == 3 && (rng() % 3 == 0)) { out[i] |= (1u << j); out[j] |= (1u << i); }
                }

            auto eval = [&](const vector<uint32_t>& g, double& qsok_val) -> double {
                auto info = analyze_alpha2(n, g);
                total_evals++;
                if (info.num_bcov == 0) irred_evals++;
                uint32_t full = (1u << n) - 1u;
                vector<uint32_t> n2(n, 0);
                for (int i = 0; i < n; ++i) {
                    uint32_t reach = (1u << i) | g[i];
                    uint32_t o = g[i];
                    while (o) { int j = __builtin_ctz(o); reach |= g[j]; o &= o - 1; }
                    n2[i] = reach;
                }
                vector<vector<double>> M_qsok;
                for (int u = 0; u < n; ++u) {
                    if (info.B[u] == 0) {
                        vector<double> row(n, 0.0);
                        uint32_t cov = (1u << u) | g[u];
                        for (int x = 0; x < n; ++x) if ((cov >> x) & 1u) row[x] = 1.0;
                        M_qsok.push_back(move(row));
                    }
                    uint32_t mu = info.M[u];
                    while (mu) {
                        int v = __builtin_ctz(mu);
                        mu &= mu - 1;
                        if (v <= u) continue;
                        if (!info.is_sok[u] && !info.is_sok[v]) continue;
                        if ((n2[u] | n2[v]) == full) {
                            vector<double> row(n, 0.0);
                            uint32_t cov = (1u << u) | g[u] | (1u << v) | g[v];
                            for (int x = 0; x < n; ++x) if ((cov >> x) & 1u) row[x] = 1.0;
                            M_qsok.push_back(move(row));
                        }
                    }
                }
                auto lp = solve_minimax_lp(M_qsok, n);
                qsok_val = lp.val;
                if (qsok_val < min_qsok_lp) {
                    min_qsok_lp = qsok_val;
                    best_n = n; best_k1 = k1; best_out = g;
                    cout << "[COBIP NEW MIN Q_Sok] n=" << n << " (" << k1 << "+" << k2 << ") bcov=" << info.num_bcov
                         << " |T|=" << info.num_T << " qsok_lp=" << fixed << setprecision(6) << qsok_val << endl;
                }
                if (qsok_val < 0.5 - 1e-7) qsok_fails++;
                if (info.num_bcov == 0) {
                    auto vlp = solve_vsok_lp(n, g, info);
                    if (vlp.val < min_vsok_lp) min_vsok_lp = vlp.val;
                    if (vlp.val < 0.5 - 1e-7) vsok_fails++;
                }
                return qsok_val + 0.03 * info.num_bcov - 0.01 * info.num_T;
            };

            double cur_q = 1.0;
            double cur_s = eval(out, cur_q);
            int steps = (n <= 11) ? 350 : 200;
            for (int st = 0; st < steps; ++st) {
                int i = rng() % n, j = rng() % n;
                if (i == j) continue;
                if (i > j) swap(i, j);
                bool same_part = ((i < k1) == (j < k1));
                uint32_t old_i = out[i], old_j = out[j];
                int ns = same_part ? (1 + rng() % 3) : (rng() % 4);
                out[i] = (out[i] & ~(1u << j)) | (((ns >> 1) & 1u) << j);
                out[j] = (out[j] & ~(1u << i)) | ((ns & 1u) << i);
                double nxt_q = 1.0;
                double nxt_s = eval(out, nxt_q);
                double temp = 0.05 * pow(0.05, (double)st / steps);
                if (nxt_s <= cur_s || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cur_s - nxt_s) / temp)) {
                    cur_s = nxt_s; cur_q = nxt_q;
                } else {
                    out[i] = old_i; out[j] = old_j;
                }
            }
        }
    }
    cout << "=== Co-Bipartite Q_Sok Summary ===" << endl;
    cout << "total_evals=" << total_evals << " irred_evals=" << irred_evals
         << " qsok_fails=" << qsok_fails << " vsok_fails=" << vsok_fails << endl;
    cout << "min_qsok_lp=" << fixed << setprecision(8) << min_qsok_lp
         << " min_vsok_lp=" << min_vsok_lp << endl;
    return 0;
}
