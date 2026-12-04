#include "lp_common.hpp"
#include <iostream>
#include <iomanip>
#include <random>

using namespace std;

static bool is_valid_d3_alpha2(int n, const vector<uint32_t>& out) {
    uint32_t full = (1u << n) - 1u;
    vector<uint32_t> M(n, 0);
    for (int i = 0; i < n; ++i) {
        uint32_t adj = (1u << i) | out[i];
        for (int j = 0; j < n; ++j) if ((out[j] >> i) & 1u) adj |= (1u << j);
        M[i] = full ^ adj;
        if (__builtin_popcount(M[i]) > 3) return false;
    }
    for (int i = 0; i < n; ++i) {
        uint32_t mi = M[i];
        while (mi) {
            int j = __builtin_ctz(mi);
            mi &= mi - 1;
            if (j <= i) continue;
            if (M[i] & M[j]) return false;
        }
    }
    return true;
}

int main() {
    mt19937 rng(42);
    double global_min_lp = 1.0;
    int global_max_T = 0;
    int total_irred = 0;
    int total_evals = 0;
    int count_B_in_T = 0;
    int count_M_in_T = 0;
    int count_T_nonedge = 0;
    int best_n = 0;
    vector<uint32_t> best_out;
    vector<double> best_w;

    for (int n : {8, 9, 10, 11, 12, 13, 14, 15, 16}) {
        int restarts = (n <= 12) ? 60 : 30;
        for (int rep = 0; rep < restarts; ++rep) {
            vector<uint32_t> out(n, 0);
            vector<uint32_t> nonedge(n, 0);
            int mode = rep % 3;
            if (mode == 0 && n >= 9) {
                for (int i = 0; i < 3; ++i)
                    for (int j = 3; j < 6; ++j) {
                        nonedge[i] |= (1u << j);
                        nonedge[j] |= (1u << i);
                    }
                if (n >= 10) {
                    for (int j = 7; j < 10; ++j) {
                        nonedge[6] |= (1u << j);
                        nonedge[j] |= (1u << 6);
                    }
                }
            } else if (mode == 1) {
                int stars = min(n / 4, 4);
                for (int s = 0; s < stars; ++s) {
                    int u = 4 * s;
                    for (int k = 1; k <= 3; ++k) {
                        nonedge[u] |= (1u << (u + k));
                        nonedge[u + k] |= (1u << u);
                    }
                }
            } else {
                vector<pair<int,int>> pairs;
                for (int i = 0; i < n; ++i)
                    for (int j = i + 1; j < n; ++j) pairs.push_back({i, j});
                shuffle(pairs.begin(), pairs.end(), rng);
                for (auto [i, j] : pairs) {
                    if (__builtin_popcount(nonedge[i]) < 3 && __builtin_popcount(nonedge[j]) < 3 && (nonedge[i] & nonedge[j]) == 0) {
                        if (rng() % 3 != 0) {
                            nonedge[i] |= (1u << j);
                            nonedge[j] |= (1u << i);
                        }
                    }
                }
            }

            for (int i = 0; i < n; ++i) {
                for (int j = i + 1; j < n; ++j) {
                    if ((nonedge[i] >> j) & 1u) continue;
                    int r = rng() % 10;
                    if (r < 4) out[i] |= (1u << j);
                    else if (r < 8) out[j] |= (1u << i);
                    else { out[i] |= (1u << j); out[j] |= (1u << i); }
                }
            }
            if (mode == 0 && n >= 9) {
                out[0] = (out[0] & ~7u) | (1u << 1);
                out[1] = (out[1] & ~7u) | (1u << 2);
                out[2] = (out[2] & ~7u) | (1u << 0);
                out[3] = (out[3] & ~56u) | (1u << 4);
                out[4] = (out[4] & ~56u) | (1u << 5);
                out[5] = (out[5] & ~56u) | (1u << 3);
            }

            auto eval = [&](const vector<uint32_t>& g, Alpha2Info& info, double& lpval, vector<double>& wvec) -> double {
                info = analyze_alpha2(n, g);
                total_evals++;
                if (info.num_bcov > 0) {
                    lpval = 1.0;
                    return 2.0 + 0.2 * info.num_bcov - 0.05 * info.num_T;
                }
                total_irred++;
                auto lp = solve_vsok_lp(n, g, info);
                lpval = lp.val;
                wvec = lp.w;
                if (info.num_T > global_max_T) global_max_T = info.num_T;
                uint32_t Tmask = 0;
                for (int u = 0; u < n; ++u) if (!info.is_sok[u]) Tmask |= (1u << u);
                for (int u = 0; u < n; ++u) {
                    if (!info.is_sok[u]) {
                        if ((info.B[u] & Tmask) == info.B[u] && info.B[u] != 0) count_B_in_T++;
                        if (info.M[u] & Tmask) count_M_in_T++;
                    }
                }
                if (info.num_T >= 2) {
                    for (int u = 0; u < n; ++u) if (!info.is_sok[u])
                        if (info.M[u] & Tmask) { count_T_nonedge++; break; }
                }
                if (lpval < global_min_lp) {
                    global_min_lp = lpval;
                    best_n = n;
                    best_out = g;
                    best_w = wvec;
                    cout << "[NEW MIN] n=" << n << " |T|=" << info.num_T
                         << " lp=" << fixed << setprecision(6) << lpval << endl;
                }
                return lpval - 0.015 * info.num_T;
            };

            Alpha2Info cur_info;
            double cur_lp = 1.0;
            vector<double> cur_w;
            double cur_score = eval(out, cur_info, cur_lp, cur_w);

            int steps = (n <= 12) ? 600 : 350;
            for (int st = 0; st < steps; ++st) {
                int i = rng() % n, j = rng() % n;
                if (i == j) continue;
                if (i > j) swap(i, j);
                uint32_t old_i = out[i], old_j = out[j];
                int cur_state = (((out[i] >> j) & 1u) << 1) | ((out[j] >> i) & 1u);
                int new_state = rng() % 4;
                if (new_state == cur_state) continue;
                out[i] = (out[i] & ~(1u << j)) | (((new_state >> 1) & 1u) << j);
                out[j] = (out[j] & ~(1u << i)) | ((new_state & 1u) << i);

                if (new_state == 0 && !is_valid_d3_alpha2(n, out)) {
                    out[i] = old_i; out[j] = old_j;
                    continue;
                }
                Alpha2Info nxt_info;
                double nxt_lp = 1.0;
                vector<double> nxt_w;
                double nxt_score = eval(out, nxt_info, nxt_lp, nxt_w);
                double temp = 0.08 * pow(0.05, (double)st / steps);
                if (nxt_score <= cur_score || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cur_score - nxt_score) / temp)) {
                    cur_score = nxt_score;
                    cur_info = nxt_info;
                    cur_lp = nxt_lp;
                } else {
                    out[i] = old_i; out[j] = old_j;
                }
            }
        }
    }

    cout << "=== SA Delta(D_bar)<=3 All-T Summary ===" << endl;
    cout << "total_evals=" << total_evals << " total_irred=" << total_irred << endl;
    cout << "global_max_T=" << global_max_T << " global_min_lp=" << fixed << setprecision(8) << global_min_lp << endl;
    cout << "count_B_in_T=" << count_B_in_T << " count_M_in_T=" << count_M_in_T << " count_T_nonedge=" << count_T_nonedge << endl;
    if (!best_out.empty()) {
        cout << "Best graph n=" << best_n << ":" << endl;
        for (int i = 0; i < best_n; ++i) {
            cout << "  " << i << " ->";
            for (int j = 0; j < best_n; ++j) if ((best_out[i] >> j) & 1u) cout << " " << j;
            cout << "  (w=" << setprecision(5) << (i < (int)best_w.size() ? best_w[i] : 0.0) << ")" << endl;
        }
    }
    return 0;
}
