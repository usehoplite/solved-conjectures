#include "lp_common.hpp"
#include <iostream>
#include <iomanip>
#include <random>

using namespace std;

// Plant two-sided co-bipartite digraphs where BOTH K1 and K2 have vertices in T (M(u) = C3 or larger)!
// Specifically, take a co-bipartite graph with K1 (size k1) and K2 (size k2):
//   In K1: vertex 0 has M(0) = {k1, k1+1, k1+2} (C3 in K2) and blockers in K1!
//   In K2: vertex k1+3 has M(k1+3) = {1, 2, 3} (C3 in K1) and blockers in K2!
// Also test Q_{S_ok}(D) LP vs V x S_ok LP vs full Plain WLQK LP!
int main() {
    mt19937 rng(54321);
    double min_qsok = 1.0, min_vsok = 1.0, min_full = 1.0;
    int total_irred = 0, total_twosided_T = 0;
    int qsok_fails = 0, vsok_fails = 0, full_fails = 0;

    for (auto [k1, k2] : vector<pair<int,int>>{{5,5},{6,6},{7,7},{8,8}}) {
        int n = k1 + k2;
        int restarts = (n <= 12) ? 50 : 25;
        for (int rep = 0; rep < restarts; ++rep) {
            vector<uint32_t> out(n, 0);
            // Random tournaments/digons inside K1 and K2, planting C3s on {1,2,3} and {k1,k1+1,k1+2}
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
            // Cross edges: make 0 non-adjacent to {k1, k1+1, k1+2} and k1+3 non-adjacent to {1,2,3}
            for (int i = 0; i < k1; ++i)
                for (int j = k1; j < n; ++j) {
                    if (i == 0 && j < k1 + 3) continue;
                    if (j == k1 + 3 && i >= 1 && i <= 3) continue;
                    int r = rng() % 4;
                    if (r == 1) out[i] |= (1u << j);
                    else if (r == 2) out[j] |= (1u << i);
                    else if (r == 3 && (rng() % 4 == 0)) { out[i] |= (1u << j); out[j] |= (1u << i); }
                }
            // Force C3s
            auto set_c3 = [&](int a, int b, int c) {
                uint32_t m = (1u<<a)|(1u<<b)|(1u<<c);
                out[a] = (out[a] & ~m) | (1u<<b);
                out[b] = (out[b] & ~m) | (1u<<c);
                out[c] = (out[c] & ~m) | (1u<<a);
            };
            set_c3(1, 2, 3);
            set_c3(k1, k1+1, k1+2);

            auto eval = [&](const vector<uint32_t>& g) -> double {
                auto info = analyze_alpha2(n, g);
                if (info.num_bcov > 0) return 3.0 + 0.2 * info.num_bcov;
                total_irred++;
                int t1 = 0, t2 = 0;
                for (int i = 0; i < k1; ++i) if (!info.is_sok[i]) t1++;
                for (int i = k1; i < n; ++i) if (!info.is_sok[i]) t2++;
                if (t1 > 0 && t2 > 0) total_twosided_T++;

                uint32_t full = (1u << n) - 1u;
                vector<uint32_t> n2(n, 0);
                for (int i = 0; i < n; ++i) {
                    uint32_t reach = (1u << i) | g[i], o = g[i];
                    while (o) { int j = __builtin_ctz(o); reach |= g[j]; o &= o - 1; }
                    n2[i] = reach;
                }
                vector<vector<double>> M_qsok, M_full;
                for (int u = 0; u < n; ++u) {
                    if (info.B[u] == 0) {
                        vector<double> row(n, 0.0);
                        uint32_t cov = (1u << u) | g[u];
                        for (int x = 0; x < n; ++x) if ((cov >> x) & 1u) row[x] = 1.0;
                        M_qsok.push_back(row);
                        M_full.push_back(move(row));
                    }
                    uint32_t mu = info.M[u];
                    while (mu) {
                        int v = __builtin_ctz(mu); mu &= mu - 1;
                        if (v <= u) continue;
                        if ((n2[u] | n2[v]) == full) {
                            vector<double> row(n, 0.0);
                            uint32_t cov = (1u << u) | g[u] | (1u << v) | g[v];
                            for (int x = 0; x < n; ++x) if ((cov >> x) & 1u) row[x] = 1.0;
                            if (info.is_sok[u] || info.is_sok[v]) M_qsok.push_back(row);
                            M_full.push_back(move(row));
                        }
                    }
                }
                auto qlp = solve_minimax_lp(M_qsok, n);
                auto vlp = solve_vsok_lp(n, g, info);
                if (qlp.val < min_qsok) {
                    min_qsok = qlp.val;
                    cout << "[COBIP Q_Sok NEW MIN] n=" << n << " t1=" << t1 << " t2=" << t2
                         << " qsok=" << fixed << setprecision(6) << qlp.val
                         << " vsok=" << vlp.val << endl;
                }
                if (vlp.val < min_vsok) {
                    min_vsok = vlp.val;
                    cout << "[COBIP V_Sok NEW MIN] n=" << n << " t1=" << t1 << " t2=" << t2
                         << " vsok=" << fixed << setprecision(6) << vlp.val
                         << " qsok=" << qlp.val << endl;
                }
                if (qlp.val < 0.5 - 1e-7) {
                    qsok_fails++;
                    auto flp = solve_minimax_lp(M_full, n);
                    cout << "  !!! Q_Sok FAIL! n=" << n << " qsok=" << qlp.val << " full=" << flp.val << endl;
                    if (flp.val < min_full) min_full = flp.val;
                    if (flp.val < 0.5 - 1e-7) full_fails++;
                }
                if (vlp.val < 0.5 - 1e-7) vsok_fails++;
                return qlp.val - 0.02 * (t1 > 0) - 0.02 * (t2 > 0) - 0.005 * (t1 + t2);
            };

            double cs = eval(out);
            int steps = (n <= 12) ? 450 : 250;
            for (int st = 0; st < steps; ++st) {
                int i = rng() % n, j = rng() % n;
                if (i == j) continue;
                if (i > j) swap(i, j);
                bool same = ((i < k1) == (j < k1));
                uint32_t oi = out[i], oj = out[j];
                int ns = same ? (1 + rng() % 3) : (rng() % 4);
                out[i] = (out[i] & ~(1u << j)) | (((ns >> 1) & 1u) << j);
                out[j] = (out[j] & ~(1u << i)) | ((ns & 1u) << i);
                double nsv = eval(out);
                double temp = 0.04 * pow(0.05, (double)st / steps);
                if (nsv <= cs || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cs - nsv) / temp)) {
                    cs = nsv;
                } else { out[i] = oi; out[j] = oj; }
            }
        }
    }
    cout << "=== Two-Sided Co-Bipartite Summary ===" << endl;
    cout << "total_irred=" << total_irred << " total_twosided_T=" << total_twosided_T << endl;
    cout << "qsok_fails=" << qsok_fails << " vsok_fails=" << vsok_fails << " full_fails=" << full_fails << endl;
    cout << "min_qsok=" << fixed << setprecision(8) << min_qsok << " min_vsok=" << min_vsok << endl;
    return 0;
}
