#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    uint32_t out[16];
    uint32_t in[16];
};

static bool is_strongly_connected(const Digraph& g) {
    int n = g.n;
    uint32_t full = (1u << n) - 1u;
    uint32_t vis = 1u, q = 1u;
    while (q) {
        int u = __builtin_ctz(q);
        q &= q - 1;
        uint32_t nxt = g.out[u] & ~vis;
        vis |= nxt;
        q |= nxt;
    }
    if (vis != full) return false;
    vis = 1u; q = 1u;
    while (q) {
        int u = __builtin_ctz(q);
        q &= q - 1;
        uint32_t nxt = g.in[u] & ~vis;
        vis |= nxt;
        q |= nxt;
    }
    return vis == full;
}

static void find_all_qks(const Digraph& g, vector<uint32_t>& qks, vector<uint32_t>& nplus) {
    qks.clear();
    nplus.clear();
    int n = g.n;
    uint32_t full = (1u << n) - 1u;
    auto dfs = [&](auto& self, int idx, uint32_t cur, uint32_t forbidden, uint32_t out1) -> void {
        if (idx == n) {
            if (cur == 0) return;
            uint32_t reach = cur | out1;
            if (reach != full) {
                uint32_t r = out1;
                while (r) {
                    int u = __builtin_ctz(r);
                    r &= r - 1;
                    reach |= g.out[u];
                }
            }
            if (reach == full) {
                qks.push_back(cur);
                nplus.push_back(out1);
            }
            return;
        }
        self(self, idx + 1, cur, forbidden, out1);
        if (!((forbidden >> idx) & 1u)) {
            uint32_t nf = forbidden | g.out[idx] | g.in[idx] | (1u << idx);
            self(self, idx + 1, cur | (1u << idx), nf, out1 | g.out[idx]);
        }
    };
    dfs(dfs, 0, 0, 0, 0);
}

static bool has_strong_p(int n, const vector<uint32_t>& qks, const vector<uint32_t>& nplus) {
    uint32_t full = (1u << n) - 1u;
    int m = (int)qks.size();
    for (int i = 0; i < m; ++i) {
        uint32_t c1 = qks[i] | nplus[i];
        for (int j = i + 1; j < m; ++j) {
            if ((qks[i] & qks[j]) == 0 && (c1 | qks[j] | nplus[j]) == full) {
                return true;
            }
        }
    }
    return false;
}

static bool has_open_strong_p(int n, const vector<uint32_t>& qks, const vector<uint32_t>& nplus) {
    uint32_t full = (1u << n) - 1u;
    int m = (int)qks.size();
    for (int i = 0; i < m; ++i) {
        for (int j = i + 1; j < m; ++j) {
            if ((qks[i] & qks[j]) == 0 && (nplus[i] | nplus[j]) == full) {
                return true;
            }
        }
    }
    return false;
}

static double estimate_hdlottery(int n, const vector<uint32_t>& qks, const vector<uint32_t>& nplus, int iters = 800) {
    int m = (int)qks.size();
    if (m == 0) return 0.0;
    int R = 2 * n;
    vector<double> w(R, 1.0 / R);
    vector<double> avg(R, 0.0);
    double eta = 0.25;
    for (int t = 1; t <= iters; ++t) {
        int best_q = 0;
        double best_val = -1e18;
        for (int q = 0; q < m; ++q) {
            uint32_t mq = qks[q], np = nplus[q];
            double val = 0.0;
            for (int v = 0; v < n; ++v) {
                int inq = (mq >> v) & 1;
                int innp = (np >> v) & 1;
                val += w[v] * (1.0 - inq);
                val += w[n + v] * (0.5 * inq + innp);
            }
            if (val > best_val) {
                best_val = val;
                best_q = q;
            }
        }
        uint32_t mq = qks[best_q], np = nplus[best_q];
        double sumw = 0.0;
        for (int v = 0; v < n; ++v) {
            double c1 = 1.0 - ((mq >> v) & 1);
            double c2 = 0.5 * ((mq >> v) & 1) + ((np >> v) & 1);
            avg[v] += c1;
            avg[n + v] += c2;
            w[v] *= exp(-eta * c1);
            w[n + v] *= exp(-eta * c2);
            sumw += w[v] + w[n + v];
        }
        for (int r = 0; r < R; ++r) w[r] /= sumw;
        if (t % 200 == 0) eta *= 0.7;
    }
    double mn = 1e18;
    for (int r = 0; r < R; ++r) mn = min(mn, avg[r] / iters);
    return mn;
}

static void print_graph(const char* label, const Digraph& g) {
    cout << label << " n=" << g.n << " arcs=[";
    bool first = true;
    for (int u = 0; u < g.n; ++u) {
        for (int v = 0; v < g.n; ++v) {
            if ((g.out[u] >> v) & 1u) {
                if (!first) cout << ",";
                cout << "(" << u << "," << v << ")";
                first = false;
            }
        }
    }
    cout << "]\n";
}

int main() {
    mt19937_64 rng(20261205ULL);
    vector<uint32_t> qks, nplus;

    cout << "=== Part 1: Search smallest SC HDLottery counterexample ===\n";
    for (int n = 4; n <= 10; ++n) {
        int trials = (n <= 7) ? 30000 : 10000;
        int ce_cnt = 0;
        int sp_ce_cnt = 0;
        double worst_val = 1.0;
        Digraph worst_g{};
        bool found_worst = false;
        Digraph worst_ori{};
        double worst_ori_val = 1.0;
        bool found_worst_ori = false;

        for (int tr = 0; tr < trials; ++tr) {
            Digraph g{};
            g.n = n;
            bool oriented = (tr % 2 == 0);
            double p_edge = 0.15 + 0.65 * (double)(rng() % 1000) / 1000.0;
            for (int u = 0; u < n; ++u) {
                for (int v = u + 1; v < n; ++v) {
                    if (oriented) {
                        double r = (double)(rng() % 10000) / 10000.0;
                        if (r < p_edge) {
                            if (rng() & 1) { g.out[u] |= (1u << v); g.in[v] |= (1u << u); }
                            else           { g.out[v] |= (1u << u); g.in[u] |= (1u << v); }
                        }
                    } else {
                        if ((double)(rng() % 10000) / 10000.0 < p_edge) { g.out[u] |= (1u << v); g.in[v] |= (1u << u); }
                        if ((double)(rng() % 10000) / 10000.0 < p_edge) { g.out[v] |= (1u << u); g.in[u] |= (1u << v); }
                    }
                }
            }
            if (!is_strongly_connected(g)) continue;
            find_all_qks(g, qks, nplus);
            double val = estimate_hdlottery(n, qks, nplus, 400);
            if (val < 0.495) {
                val = estimate_hdlottery(n, qks, nplus, 2000);
                if (val < 0.495) {
                    ce_cnt++;
                    bool sp = has_strong_p(n, qks, nplus);
                    if (sp) sp_ce_cnt++;
                    if (val < worst_val) {
                        worst_val = val;
                        worst_g = g;
                        found_worst = true;
                    }
                    if (oriented && val < worst_ori_val) {
                        worst_ori_val = val;
                        worst_ori = g;
                        found_worst_ori = true;
                    }
                }
            }
        }
        cout << "n=" << n << " trials=" << trials << " HD_CE=" << ce_cnt
             << " (StrongP_and_HD_CE=" << sp_ce_cnt << ") worst_val=" << worst_val << "\n";
        if (found_worst) {
            find_all_qks(worst_g, qks, nplus);
            cout << "  worst_g StrongP=" << has_strong_p(n, qks, nplus)
                 << " OpenStrongP=" << has_open_strong_p(n, qks, nplus)
                 << " |QKs|=" << qks.size() << "\n";
            print_graph("  WORST_HD", worst_g);
        }
        if (found_worst_ori) {
            find_all_qks(worst_ori, qks, nplus);
            cout << "  worst_ori StrongP=" << has_strong_p(n, qks, nplus)
                 << " |QKs|=" << qks.size() << "\n";
            print_graph("  WORST_HD_ORI", worst_ori);
        }
    }

    cout << "\n=== Part 2: Search kernel-bearing SC digraphs failing Strong P ===\n";
    int k_tested = 0, k_no_disj = 0, k_non_sp = 0;
    for (int n = 6; n <= 12; ++n) {
        int trials = (n <= 10) ? 25000 : 8000;
        int n_tested = 0, n_no_disj = 0, n_non_sp = 0;
        for (int tr = 0; tr < trials; ++tr) {
            int ksz = 2 + (int)(rng() % (n - 3));
            int hsz = n - ksz;
            Digraph g{};
            g.n = n;
            bool oriented = (tr % 3 != 0);
            double pH = 0.2 + 0.75 * (double)(rng() % 1000) / 1000.0;
            for (int u = 0; u < hsz; ++u) {
                for (int v = u + 1; v < hsz; ++v) {
                    if (oriented) {
                        if ((double)(rng() % 10000) / 10000.0 < pH) {
                            if (rng() & 1) { g.out[u] |= (1u << v); g.in[v] |= (1u << u); }
                            else           { g.out[v] |= (1u << u); g.in[u] |= (1u << v); }
                        }
                    } else {
                        if ((double)(rng() % 10000) / 10000.0 < pH) { g.out[u] |= (1u << v); g.in[v] |= (1u << u); }
                        if ((double)(rng() % 10000) / 10000.0 < pH) { g.out[v] |= (1u << u); g.in[u] |= (1u << v); }
                    }
                }
            }
            for (int u = 0; u < hsz; ++u) {
                int k = hsz + (int)(rng() % ksz);
                g.out[k] |= (1u << u); g.in[u] |= (1u << k);
            }
            for (int k = hsz; k < n; ++k) {
                int u = (int)(rng() % hsz);
                if (oriented && ((g.out[k] >> u) & 1u)) {
                    for (int tries = 0; tries < 5; ++tries) {
                        int u2 = (int)(rng() % hsz);
                        if (!((g.out[k] >> u2) & 1u)) { u = u2; break; }
                    }
                }
                if (!oriented || !((g.out[k] >> u) & 1u)) {
                    g.out[u] |= (1u << k); g.in[k] |= (1u << u);
                }
            }
            double pKH = 0.05 + 0.5 * (double)(rng() % 1000) / 1000.0;
            double pHK = 0.02 + 0.25 * (double)(rng() % 1000) / 1000.0;
            for (int k = hsz; k < n; ++k) {
                for (int u = 0; u < hsz; ++u) {
                    if (!((g.out[k] >> u) & 1u) && (!oriented || !((g.out[u] >> k) & 1u))) {
                        if ((double)(rng() % 10000) / 10000.0 < pKH) {
                            g.out[k] |= (1u << u); g.in[u] |= (1u << k);
                        }
                    }
                    if (!((g.out[u] >> k) & 1u) && (!oriented || !((g.out[k] >> u) & 1u))) {
                        if ((double)(rng() % 10000) / 10000.0 < pHK) {
                            g.out[u] |= (1u << k); g.in[k] |= (1u << u);
                        }
                    }
                }
            }
            if (!is_strongly_connected(g)) continue;
            uint32_t kmask = ((1u << n) - 1u) ^ ((1u << hsz) - 1u);
            uint32_t kreach = kmask;
            for (int k = hsz; k < n; ++k) kreach |= g.out[k];
            if (kreach != ((1u << n) - 1u)) continue;

            n_tested++;
            k_tested++;
            find_all_qks(g, qks, nplus);
            bool has_disj = false;
            for (uint32_t q : qks) if ((q & kmask) == 0) { has_disj = true; break; }
            if (!has_disj) {
                n_no_disj++;
                k_no_disj++;
                if (!has_strong_p(n, qks, nplus)) {
                    n_non_sp++;
                    k_non_sp++;
                    if (n_non_sp <= 2) {
                        cout << "  FOUND KERNEL NON-SP! n=" << n << " |K|=" << ksz << " |QKs|=" << qks.size() << "\n";
                        print_graph("  KERNEL_NON_SP", g);
                    }
                }
            }
        }
        cout << "n=" << n << " kernel_SC_tested=" << n_tested
             << " no_disj_QK=" << n_no_disj << " non_StrongP=" << n_non_sp << "\n";
    }
    cout << "TOTAL kernel_SC_tested=" << k_tested << " no_disj_QK=" << k_no_disj << " non_StrongP=" << k_non_sp << "\n";
    return 0;
}
