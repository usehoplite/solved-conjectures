#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    uint16_t out[16];
    uint16_t in[16];
};

static inline void compute_in(Digraph &g) {
    for (int i = 0; i < g.n; ++i) g.in[i] = 0;
    for (int i = 0; i < g.n; ++i) {
        uint16_t m = g.out[i];
        while (m) {
            int j = __builtin_ctz(m);
            m &= m - 1;
            g.in[j] |= (1u << i);
        }
    }
}

static inline bool is_source_free(const Digraph &g) {
    for (int i = 0; i < g.n; ++i)
        if (g.in[i] == 0) return false;
    return true;
}

static inline void compute_r2(const Digraph &g, uint16_t r2[16], uint16_t r2_inv[16]) {
    for (int i = 0; i < g.n; ++i) r2_inv[i] = 0;
    for (int i = 0; i < g.n; ++i) {
        uint16_t cov = (1u << i) | g.out[i];
        uint16_t m = g.out[i];
        while (m) {
            int j = __builtin_ctz(m);
            m &= m - 1;
            cov |= g.out[j];
        }
        r2[i] = cov;
        uint16_t c = cov;
        while (c) {
            int j = __builtin_ctz(c);
            c &= c - 1;
            r2_inv[j] |= (1u << i);
        }
    }
}

static bool dfs_qk(int n, const uint16_t out[16], const uint16_t in[16],
                   const uint16_t r2[16], const uint16_t r2_inv[16],
                   uint16_t all_mask, int k, uint16_t covered, uint16_t avail,
                   uint16_t &chosen_out, uint16_t cur_chosen) {
    uint16_t uncov = all_mask & ~covered;
    if (uncov == 0) {
        chosen_out = cur_chosen;
        return true;
    }
    if (k == 0) return false;

    int best_cnt = 100;
    uint16_t best_cands = 0;
    uint16_t tmp = uncov;
    while (tmp) {
        int u = __builtin_ctz(tmp);
        tmp &= tmp - 1;
        uint16_t cands = r2_inv[u] & avail;
        int cnt = __builtin_popcount(cands);
        if (cnt == 0) return false;
        if (cnt < best_cnt) {
            best_cnt = cnt;
            best_cands = cands;
            if (cnt == 1) break;
        }
    }

    uint16_t c = best_cands;
    while (c) {
        int v = __builtin_ctz(c);
        c &= c - 1;
        uint16_t next_avail = avail & ~((1u << v) | out[v] | in[v]);
        if (dfs_qk(n, out, in, r2, r2_inv, all_mask, k - 1,
                   covered | r2[v], next_avail, chosen_out, cur_chosen | (1u << v))) {
            return true;
        }
    }
    return false;
}

static bool has_qk_le(const Digraph &g, int k, uint16_t *witness = nullptr) {
    uint16_t r2[16], r2_inv[16];
    compute_r2(g, r2, r2_inv);
    uint16_t all_mask = (1u << g.n) - 1;
    uint16_t w = 0;
    bool ok = dfs_qk(g.n, g.out, g.in, r2, r2_inv, all_mask, k, 0, all_mask, w, 0);
    if (ok && witness) *witness = w;
    return ok;
}

static int gamma_qk(const Digraph &g) {
    uint16_t r2[16], r2_inv[16];
    compute_r2(g, r2, r2_inv);
    uint16_t all_mask = (1u << g.n) - 1;
    uint16_t w = 0;
    for (int k = 1; k <= g.n; ++k) {
        if (dfs_qk(g.n, g.out, g.in, r2, r2_inv, all_mask, k, 0, all_mask, w, 0))
            return k;
    }
    return g.n + 1;
}

struct CritInfo {
    int gamma;
    int deletable;
    int non_critical;
    bool has_outdeg1_indeg2;
    bool has_trans_tri;
    bool has_digon;
    bool is_weakly_conn;
};

static bool is_weakly_connected(const Digraph &g) {
    uint16_t vis = 1;
    uint16_t q = 1;
    while (q) {
        int u = __builtin_ctz(q);
        q &= q - 1;
        uint16_t nb = (g.out[u] | g.in[u]) & ~vis;
        vis |= nb;
        q |= nb;
    }
    return vis == ((1u << g.n) - 1);
}

static CritInfo analyze_crit(const Digraph &g, int target_gamma = -1) {
    CritInfo info{};
    info.gamma = (target_gamma >= 0) ? target_gamma : gamma_qk(g);
    info.deletable = 0;
    info.non_critical = 0;
    info.has_outdeg1_indeg2 = false;
    info.has_trans_tri = false;
    info.has_digon = false;
    info.is_weakly_conn = is_weakly_connected(g);

    for (int v = 0; v < g.n; ++v) {
        int din = __builtin_popcount(g.in[v]);
        int dout = __builtin_popcount(g.out[v]);
        if (din >= 2 && dout == 1) info.has_outdeg1_indeg2 = true;
        if (g.out[v] & g.in[v]) info.has_digon = true;
    }
    for (int u = 0; u < g.n; ++u) {
        uint16_t m = g.out[u];
        while (m) {
            int w = __builtin_ctz(m);
            m &= m - 1;
            if (g.out[u] & g.out[w]) info.has_trans_tri = true;
        }
    }

    Digraph h = g;
    for (int v = 0; v < g.n; ++v) {
        if (__builtin_popcount(g.in[v]) < 2) continue;
        uint16_t m = g.in[v];
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            info.deletable++;
            h.out[u] ^= (1u << v);
            h.in[v] ^= (1u << u);
            if (!has_qk_le(h, info.gamma - 1)) {
                info.non_critical++;
            }
            h.out[u] ^= (1u << v);
            h.in[v] ^= (1u << u);
        }
    }
    return info;
}

static string canonical_form(const Digraph &g) {
    int n = g.n;
    if (n <= 7) {
        vector<pair<int,int>> sig(n);
        for (int i = 0; i < n; ++i)
            sig[i] = {__builtin_popcount(g.in[i]), __builtin_popcount(g.out[i])};
        map<pair<int,int>, vector<int>> groups;
        for (int i = 0; i < n; ++i) groups[sig[i]].push_back(i);
        vector<vector<int>> gvec;
        for (auto &kv : groups) gvec.push_back(kv.second);

        vector<int> best_adj;
        vector<int> cur_perm;
        cur_perm.reserve(n);

        auto rec = [&](auto &&self, size_t gi) -> void {
            if (gi == gvec.size()) {
                int inv[16];
                for (int i = 0; i < n; ++i) inv[cur_perm[i]] = i;
                vector<int> adj(n, 0);
                for (int i = 0; i < n; ++i) {
                    uint16_t m = g.out[cur_perm[i]];
                    int mask = 0;
                    while (m) {
                        int j = __builtin_ctz(m);
                        m &= m - 1;
                        mask |= (1 << inv[j]);
                    }
                    adj[i] = mask;
                }
                if (best_adj.empty() || adj < best_adj) best_adj = adj;
                return;
            }
            auto v = gvec[gi];
            sort(v.begin(), v.end());
            do {
                for (int x : v) cur_perm.push_back(x);
                self(self, gi + 1);
                for (size_t k = 0; k < v.size(); ++k) cur_perm.pop_back();
            } while (next_permutation(v.begin(), v.end()));
        };
        rec(rec, 0);
        ostringstream oss;
        for (int i = 0; i < n; ++i) {
            if (i) oss << ",";
            oss << best_adj[i];
        }
        return oss.str();
    } else {
        vector<tuple<int,int,int>> sig(n);
        uint16_t r2[16], r2_inv[16];
        compute_r2(g, r2, r2_inv);
        for (int i = 0; i < n; ++i)
            sig[i] = {__builtin_popcount(g.in[i]), __builtin_popcount(g.out[i]), __builtin_popcount(r2[i])};
        sort(sig.begin(), sig.end());
        ostringstream oss;
        for (auto &[a, b, c] : sig) oss << a << "." << b << "." << c << ";";
        return oss.str();
    }
}

static void print_digraph(const Digraph &g, const CritInfo &info) {
    int arcs = 0;
    for (int i = 0; i < g.n; ++i) arcs += __builtin_popcount(g.out[i]);
    cout << "  n=" << g.n << " m=" << arcs << " gamma=" << info.gamma
         << " del=" << info.deletable << " conn=" << info.is_weakly_conn
         << " out1_in2=" << info.has_outdeg1_indeg2
         << " trans=" << info.has_trans_tri
         << " digon=" << info.has_digon << " | arcs:";
    for (int u = 0; u < g.n; ++u) {
        uint16_t m = g.out[u];
        while (m) {
            int v = __builtin_ctz(m);
            m &= m - 1;
            cout << " " << u << "->" << v;
        }
    }
    cout << "\n";
}

static void exhaustive_small(int n) {
    int h = n / 2;
    uint16_t all_mask = (1u << n) - 1;
    vector<uint16_t> masks[16];
    for (int v = 0; v < n; ++v) {
        for (uint16_t m = 1; m <= all_mask; ++m) {
            if (m & (1u << v)) continue;
            masks[v].push_back(m);
        }
    }
    Digraph g{};
    g.n = n;
    set<string> seen;
    vector<pair<Digraph, CritInfo>> found;
    uint64_t tested = 0;

    auto rec = [&](auto &&self, int v, bool has_indeg2) -> void {
        if (v == n) {
            if (!has_indeg2) return;
            tested++;
            for (int i = 0; i < n; ++i) g.out[i] = 0;
            for (int i = 0; i < n; ++i) {
                uint16_t m = g.in[i];
                while (m) {
                    int u = __builtin_ctz(m);
                    m &= m - 1;
                    g.out[u] |= (1u << i);
                }
            }
            for (int i = 0; i < n; ++i) {
                if (__builtin_popcount(g.in[i]) >= 2 && (g.in[i] & g.out[i])) return;
            }
            if (has_qk_le(g, h - 1)) return;
            if (!has_qk_le(g, h)) return;
            CritInfo info = analyze_crit(g, h);
            if (info.non_critical == 0) {
                string cf = canonical_form(g);
                if (seen.insert(cf).second) {
                    found.push_back({g, info});
                }
            }
            return;
        }
        for (uint16_t m : masks[v]) {
            g.in[v] = m;
            self(self, v + 1, has_indeg2 || (__builtin_popcount(m) >= 2));
        }
    };
    rec(rec, 0, false);
    cout << "=== Exhaustive n=" << n << " (h=" << h << ") ===\n";
    cout << "Tested non-functional sf digraphs: " << tested
         << ", unique non-isomorphic tight arc-critical: " << found.size() << "\n";
    for (auto &[dg, inf] : found) print_digraph(dg, inf);
}

static void exhaustive_n6() {
    const int n = 6, h = 3;
    const uint16_t all_mask = 63;
    Digraph g{};
    g.n = n;
    set<string> seen;
    vector<pair<Digraph, CritInfo>> found;
    uint64_t tested = 0;

    for (int s0 = 0; s0 < 4; ++s0) {
        uint16_t o0 = (1u << 1);
        if (s0 & 1) o0 |= (1u << 4);
        if (s0 & 2) o0 |= (1u << 5);
        g.out[0] = o0;

        for (int s1 = 0; s1 < 4; ++s1) {
            uint16_t o1 = (1u << 2);
            if (s1 & 1) o1 |= (1u << 4);
            if (s1 & 2) o1 |= (1u << 5);
            g.out[1] = o1;

            for (int s2 = 0; s2 < 8; ++s2) {
                uint16_t o2 = (1u << 3);
                if (s2 & 1) o2 |= (1u << 0);
                if (s2 & 2) o2 |= (1u << 4);
                if (s2 & 4) o2 |= (1u << 5);
                g.out[2] = o2;

                vector<uint16_t> c3, c4, c5;
                for (uint16_t m = 0; m < 64; ++m) {
                    if (!(m & (1u << 3))) c3.push_back(m);
                    if (!(m & (1u << 4))) {
                        if ((o0 & (1u << 4)) && (m & (1u << 3))) continue;
                        if ((o1 & (1u << 4)) && (m & (1u << 1))) continue;
                        c4.push_back(m);
                    }
                    if (!(m & (1u << 5))) {
                        if ((o0 & (1u << 5)) && (m & (1u << 3))) continue;
                        if ((o1 & (1u << 5)) && (m & (1u << 1))) continue;
                        c5.push_back(m);
                    }
                }
                for (uint16_t o4 : c4) {
                    g.out[4] = o4;
                    for (uint16_t o5 : c5) {
                        g.out[5] = o5;
                        for (uint16_t o3 : c3) {
                            g.out[3] = o3;
                            if (!((o3 | o4 | o5) & (1u << 1))) continue;
                            uint16_t has_in = o0 | o1 | o2 | o3 | o4 | o5;
                            if (has_in != all_mask) continue;
                            uint16_t r2_0_no01 = (1u << 0) | (o0 & ~(1u << 1));
                            if (o0 & (1u << 4)) r2_0_no01 |= o4;
                            if (o0 & (1u << 5)) r2_0_no01 |= o5;
                            uint16_t r2_1 = (1u << 1) | o1 | o2;
                            if (o1 & (1u << 4)) r2_1 |= o4;
                            if (o1 & (1u << 5)) r2_1 |= o5;
                            if (((r2_0_no01 | r2_1) & all_mask) != all_mask) continue;

                            compute_in(g);
                            bool bad_digon = false;
                            for (int i = 0; i < n; ++i) {
                                if (__builtin_popcount(g.in[i]) >= 2 && (g.in[i] & g.out[i])) {
                                    bad_digon = true; break;
                                }
                            }
                            if (bad_digon) continue;

                            tested++;
                            if (has_qk_le(g, h - 1)) continue;
                            if (!has_qk_le(g, h)) {
                                cout << "!!! SQK COUNTEREXAMPLE AT n=6 !!!\n";
                                continue;
                            }
                            CritInfo info = analyze_crit(g, h);
                            if (info.non_critical == 0) {
                                string cf = canonical_form(g);
                                if (seen.insert(cf).second) {
                                    found.push_back({g, info});
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    cout << "=== Exhaustive n=6 (h=" << h << ", via Pinning Lemma) ===\n";
    cout << "Tested candidates: " << tested
         << ", unique non-isomorphic tight arc-critical: " << found.size() << "\n";
    for (auto &[dg, inf] : found) print_digraph(dg, inf);
}

static void sa_search(int n, int restarts, int steps_per_restart, bool target_out1 = false, bool target_trans = false) {
    int h = n / 2;
    mt19937 rng(20261204 + n * 1009 + (target_out1 ? 77 : 0) + (target_trans ? 133 : 0));
    set<string> seen;
    vector<pair<Digraph, CritInfo>> found;

    auto energy = [&](const Digraph &g, CritInfo &out_info) -> int {
        if (!is_source_free(g)) return 10000;
        int gam = gamma_qk(g);
        if (gam > h) {
            cout << "!!! SQK COUNTEREXAMPLE AT n=" << n << " gamma=" << gam << " !!!\n";
            out_info = analyze_crit(g, gam);
            print_digraph(g, out_info);
            return -1000;
        }
        int e = (h - gam) * 50;
        int del = 0;
        for (int v = 0; v < n; ++v) {
            int din = __builtin_popcount(g.in[v]);
            if (din >= 2) del += din;
        }
        if (del == 0) e += 30;
        if (gam == h && del > 0) {
            out_info = analyze_crit(g, gam);
            e += out_info.non_critical * 10;
            if (!out_info.is_weakly_conn) e += 2;
            if (target_out1 && !out_info.has_outdeg1_indeg2) e += 15;
            if (target_trans && !out_info.has_trans_tri) e += 15;
        } else {
            out_info.gamma = gam;
            out_info.deletable = del;
            out_info.non_critical = del;
        }
        return e;
    };

    for (int r = 0; r < restarts; ++r) {
        Digraph g{};
        g.n = n;
        for (int v = 0; v < n; ++v) {
            int u = (v + n - 1) % n;
            if (r % 2 == 0) {
                do { u = rng() % n; } while (u == v);
            }
            g.out[u] |= (1u << v);
        }
        int extra = 1 + (rng() % (n / 2 + 1));
        for (int k = 0; k < extra; ++k) {
            int u = rng() % n, v = rng() % n;
            if (u != v) g.out[u] |= (1u << v);
        }
        compute_in(g);

        CritInfo cur_info{};
        int cur_e = energy(g, cur_info);

        for (int step = 0; step < steps_per_restart; ++step) {
            if (cur_info.gamma == h && cur_info.deletable > 0 && cur_info.non_critical == 0 &&
                (!target_out1 || cur_info.has_outdeg1_indeg2) &&
                (!target_trans || cur_info.has_trans_tri)) {
                string cf = canonical_form(g);
                if (seen.insert(cf).second) {
                    found.push_back({g, cur_info});
                }
                if (found.size() >= 10) break;
                int u = rng() % n, v = rng() % n;
                if (u != v) {
                    g.out[u] ^= (1u << v);
                    compute_in(g);
                    if (!is_source_free(g)) {
                        g.out[u] ^= (1u << v);
                        compute_in(g);
                    } else {
                        cur_e = energy(g, cur_info);
                    }
                }
                continue;
            }

            Digraph ng = g;
            int mv = rng() % 3;
            if (mv == 0) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                ng.out[u] ^= (1u << v);
            } else if (mv == 1) {
                int v = rng() % n;
                int din = __builtin_popcount(ng.in[v]);
                if (din == 0) continue;
                int pick = rng() % din;
                int u_old = -1;
                uint16_t m = ng.in[v];
                while (m) {
                    int x = __builtin_ctz(m);
                    m &= m - 1;
                    if (pick-- == 0) { u_old = x; break; }
                }
                int u_new = rng() % n;
                if (u_new == v || u_new == u_old) continue;
                ng.out[u_old] &= ~(1u << v);
                ng.out[u_new] |= (1u << v);
            } else {
                vector<pair<int,int>> dels;
                for (int v = 0; v < n; ++v) {
                    if (__builtin_popcount(ng.in[v]) >= 2) {
                        uint16_t m = ng.in[v];
                        while (m) {
                            int u = __builtin_ctz(m);
                            m &= m - 1;
                            dels.push_back({u, v});
                        }
                    }
                }
                if (dels.empty()) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    ng.out[u] |= (1u << v);
                } else {
                    auto [u, v] = dels[rng() % dels.size()];
                    ng.out[u] &= ~(1u << v);
                }
            }
            compute_in(ng);
            if (!is_source_free(ng)) continue;

            CritInfo next_info{};
            int next_e = energy(ng, next_info);
            double temp = 15.0 * pow(0.05, (double)step / steps_per_restart);
            if (next_e <= cur_e || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cur_e - next_e) / temp)) {
                g = ng;
                cur_e = next_e;
                cur_info = next_info;
            }
        }
        if (found.size() >= 10) break;
    }

    string tag = target_out1 ? " [target: out1_in2]" : (target_trans ? " [target: trans_tri]" : "");
    cout << "=== SA n=" << n << " (h=" << h << ")" << tag << " ===\n";
    cout << "Found " << found.size() << " distinct tight arc-critical non-functional digraphs:\n";
    for (auto &[dg, inf] : found) print_digraph(dg, inf);
}

int main() {
    auto t0 = chrono::steady_clock::now();
    exhaustive_small(4);
    exhaustive_small(5);
    exhaustive_n6();

    for (int n = 7; n <= 14; ++n) {
        int restarts = (n <= 10) ? 80 : ((n <= 12) ? 40 : 25);
        int steps = (n <= 10) ? 1500 : ((n <= 12) ? 1000 : 800);
        sa_search(n, restarts, steps, false, false);
    }
    for (int n : {7, 8, 9, 10, 11, 12}) {
        sa_search(n, 60, 1500, true, false);
    }
    for (int n : {7, 8, 9, 10}) {
        sa_search(n, 40, 1200, false, true);
    }

    auto t1 = chrono::steady_clock::now();
    cout << "Total elapsed: "
         << chrono::duration_cast<chrono::milliseconds>(t1 - t0).count() << " ms\n";
    return 0;
}
