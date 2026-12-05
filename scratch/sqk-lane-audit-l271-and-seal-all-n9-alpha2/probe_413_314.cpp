#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <cstdint>
#include <cmath>

static inline int get_q0_covs(int n, const int adj[10], int covs[64]) {
    int all_v = (1 << n) - 1;
    int cnt = 0;
    for (int u = 0; u < n; ++u) {
        if (u == 1) continue;
        int n1 = (1 << u) | adj[u];
        int n2 = n1;
        int tmp = n1;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            n2 |= adj[v];
            tmp &= tmp - 1;
        }
        if (n2 == all_v) covs[cnt++] = n1;
    }
    for (int u = 0; u < n; ++u) {
        if (u == 1) continue;
        for (int v = u + 1; v < n; ++v) {
            if (v == 1) continue;
            if (((adj[u] >> v) & 1) || ((adj[v] >> u) & 1)) continue;
            int n1 = (1 << u) | (1 << v) | adj[u] | adj[v];
            int n2 = n1;
            int tmp = n1;
            while (tmp) {
                int w = __builtin_ctz(tmp);
                n2 |= adj[w];
                tmp &= tmp - 1;
            }
            if (n2 == all_v) covs[cnt++] = n1;
        }
    }
    return cnt;
}

static inline bool has_strong_p(int n, const int covs[64], int cnt) {
    int all_v = (1 << n) - 1;
    for (int i = 0; i < cnt; ++i) {
        if (covs[i] == all_v) return true;
        for (int j = i + 1; j < cnt; ++j) {
            if ((covs[i] | covs[j]) == all_v) return true;
        }
    }
    return false;
}

static inline double approx_wlqk(int n, const int covs[64], int cnt, int iters = 100) {
    if (cnt == 0) return 0.0;
    double w[10];
    for (int i = 0; i < n; ++i) w[i] = 1.0 / n;
    double best_min = 0.0;
    double avg_cov[10] = {0};
    for (int it = 1; it <= iters; ++it) {
        int best_q = 0;
        double best_val = -1.0;
        for (int q = 0; q < cnt; ++q) {
            double val = 0.0;
            int cm = covs[q];
            while (cm) {
                int v = __builtin_ctz(cm);
                val += w[v];
                cm &= cm - 1;
            }
            if (val > best_val) { best_val = val; best_q = q; }
        }
        int cm = covs[best_q];
        double eta = 0.5 / std::sqrt((double)it);
        double sumw = 0.0;
        for (int v = 0; v < n; ++v) {
            if ((cm >> v) & 1) {
                avg_cov[v] += 1.0;
                w[v] *= std::exp(-eta);
            }
            sumw += w[v];
        }
        for (int v = 0; v < n; ++v) w[v] /= sumw;
        double cur_min = 1e9;
        for (int v = 0; v < n; ++v) cur_min = std::min(cur_min, avg_cov[v] / it);
        if (cur_min > best_min) best_min = cur_min;
        if (best_min >= 0.5 - 1e-9) return best_min;
    }
    return best_min;
}

void get_4tournaments(std::vector<std::array<int, 4>>& res) {
    res.push_back({(1<<1)|(1<<2)|(1<<3), (1<<2)|(1<<3), (1<<3), 0});
    res.push_back({(1<<1)|(1<<2)|(1<<3), (1<<2), (1<<3), (1<<1)});
    res.push_back({(1<<1)|(1<<3), (1<<2)|(1<<3), (1<<0)|(1<<3), 0});
    res.push_back({(1<<1)|(1<<3), (1<<2)|(1<<3), (1<<0), (1<<2)});
}

void get_3alpha2(std::vector<std::array<int, 3>>& res, std::vector<std::string>& names) {
    res.push_back({(1<<1)|(1<<2), (1<<2), 0}); names.push_back("T3");
    res.push_back({(1<<1), (1<<2), (1<<0)}); names.push_back("C3");
    res.push_back({(1<<1), (1<<2), 0}); names.push_back("P3");
    res.push_back({0, (1<<0)|(1<<2), 0}); names.push_back("OutStar");
    res.push_back({(1<<1), 0, (1<<1)}); names.push_back("InStar");
}

void test_H43() {
    std::vector<std::array<int, 4>> T4s;
    get_4tournaments(T4s);
    const char* bnames[4] = {"T4", "s->C3", "C3->s", "ST4"};
    std::vector<std::array<int, 3>> M3s;
    std::vector<std::string> mnames;
    get_3alpha2(M3s, mnames);

    long long dmin2_total = 0, dmin2_sp = 0, dmin2_lp = 0, dmin2_fail = 0;

    for (int bi = 0; bi < 4; ++bi) {
        for (int mi = 0; mi < (int)M3s.size(); ++mi) {
            bool has_ne02 = (mi >= 2);
            struct BState { int b_to_m; int m_to_b; };
            std::vector<BState> states;
            for (int t0 = 0; t0 < 3; ++t0)
            for (int t1 = 0; t1 < 3; ++t1)
            for (int t2 = 0; t2 < 3; ++t2) {
                if (has_ne02 && t0 == 0 && t2 == 0) continue;
                int bm = (t0==1 ? 1 : 0) | (t1==1 ? 2 : 0) | (t2==1 ? 4 : 0);
                int mb = (t0==2 ? 1 : 0) | (t1==2 ? 2 : 0) | (t2==2 ? 4 : 0);
                states.push_back({bm, mb});
            }
            int S = (int)states.size();
            int min_in[3] = {0, 0, 0};
            for (int u = 0; u < 3; ++u)
                for (int v = 0; v < 3; ++v)
                    if ((M3s[mi][u] >> v) & 1) min_in[v]++;

            long long loc_d2 = 0, loc_d2_fail = 0;
            int adj[10];
            adj[0] = (1 << 1);
            adj[1] = 0;

            for (int s0 = 0; s0 < S; ++s0)
            for (int s1 = 0; s1 < S; ++s1)
            for (int s2 = 0; s2 < S; ++s2)
            for (int s3 = 0; s3 < S; ++s3) {
                int bm0 = states[s0].b_to_m, bm1 = states[s1].b_to_m, bm2 = states[s2].b_to_m, bm3 = states[s3].b_to_m;
                int in0 = min_in[0] + (bm0&1) + (bm1&1) + (bm2&1) + (bm3&1);
                int in1 = min_in[1] + ((bm0>>1)&1) + ((bm1>>1)&1) + ((bm2>>1)&1) + ((bm3>>1)&1);
                int in2 = min_in[2] + ((bm0>>2)&1) + ((bm1>>2)&1) + ((bm2>>2)&1) + ((bm3>>2)&1);
                if (in0 < 2 || in1 < 2 || in2 < 2) continue;

                dmin2_total++;
                loc_d2++;

                adj[2] = (T4s[bi][0] << 2) | (bm0 << 6);
                adj[3] = (T4s[bi][1] << 2) | (bm1 << 6);
                adj[4] = (T4s[bi][2] << 2) | (bm2 << 6);
                adj[5] = (T4s[bi][3] << 2) | (bm3 << 6);

                int mb0 = states[s0].m_to_b, mb1 = states[s1].m_to_b, mb2 = states[s2].m_to_b, mb3 = states[s3].m_to_b;
                adj[6] = 1 | (M3s[mi][0] << 6) | ((mb0&1)<<2) | ((mb1&1)<<3) | ((mb2&1)<<4) | ((mb3&1)<<5);
                adj[7] = 1 | (M3s[mi][1] << 6) | (((mb0>>1)&1)<<2) | (((mb1>>1)&1)<<3) | (((mb2>>1)&1)<<4) | (((mb3>>1)&1)<<5);
                adj[8] = 1 | (M3s[mi][2] << 6) | (((mb0>>2)&1)<<2) | (((mb1>>2)&1)<<3) | (((mb2>>2)&1)<<4) | (((mb3>>2)&1)<<5);

                int covs[64];
                int cnt = get_q0_covs(9, adj, covs);
                if (has_strong_p(9, covs, cnt)) {
                    dmin2_sp++;
                } else {
                    double v = approx_wlqk(9, covs, cnt, 100);
                    if (v >= 0.495) {
                        dmin2_lp++;
                    } else {
                        dmin2_fail++;
                        loc_d2_fail++;
                    }
                }
            }
            std::cout << "  H_tilde(4,3) " << bnames[bi] << " x " << mnames[mi]
                      << ": d2=" << loc_d2 << " fails=" << loc_d2_fail << "\n";
        }
    }
    std::cout << "H_tilde(4,3) aM=000 (d^-_{BuM}(m)>=2): total=" << dmin2_total
              << " SP=" << dmin2_sp << " LP~pass=" << dmin2_lp << " fail=" << dmin2_fail << "\n";
}

int main() {
    test_H43();
    return 0;
}
