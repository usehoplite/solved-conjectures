#include <algorithm>
#include <cstdint>
#include <iostream>
#include <random>
#include <set>
#include <vector>

using namespace std;

inline bool has_cycle_through(const uint16_t out[10], uint16_t S, int v) {
    uint16_t reach = out[v] & S;
    uint16_t frontier = reach;
    while (frontier) {
        if ((reach >> v) & 1) return true;
        uint16_t nxt = 0;
        while (frontier) {
            int u = __builtin_ctz(frontier);
            frontier &= frontier - 1;
            nxt |= out[u];
        }
        nxt &= S & ~reach;
        reach |= nxt;
        frontier = nxt;
    }
    return ((reach >> v) & 1) != 0;
}

bool is_2_acyclic_mask(const uint16_t out[10], uint16_t Vm) {
    int verts[10], k = 0;
    uint16_t t = Vm;
    while (t) { verts[k++] = __builtin_ctz(t); t &= t - 1; }
    if (k <= 2) return true;
    auto dfs = [&](auto&& self, int idx, uint16_t c0, uint16_t c1) -> bool {
        if (idx == k) return true;
        int v = verts[idx];
        if (!has_cycle_through(out, c0 | (1U << v), v) && self(self, idx + 1, c0 | (1U << v), c1)) return true;
        if (!has_cycle_through(out, c1 | (1U << v), v) && self(self, idx + 1, c0, c1 | (1U << v))) return true;
        return false;
    };
    return dfs(dfs, 1, (1U << verts[0]), 0);
}

bool is_3_acyclic(const uint16_t out[10], int n) {
    auto dfs = [&](auto&& self, int idx, uint16_t c0, uint16_t c1, uint16_t c2) -> bool {
        if (idx == n) return true;
        if (!has_cycle_through(out, c0 | (1U << idx), idx) && self(self, idx + 1, c0 | (1U << idx), c1, c2)) return true;
        if (!has_cycle_through(out, c1 | (1U << idx), idx) && self(self, idx + 1, c0, c1 | (1U << idx), c2)) return true;
        if (!has_cycle_through(out, c2 | (1U << idx), idx) && self(self, idx + 1, c0, c1, c2 | (1U << idx))) return true;
        return false;
    };
    return dfs(dfs, 1, 1U, 0, 0);
}

bool is_sc(const uint16_t out[10], int n) {
    uint16_t full = (1U << n) - 1;
    for (int s = 0; s < n; ++s) {
        uint16_t reach = 1U << s, frontier = reach;
        while (frontier) {
            uint16_t nxt = 0;
            while (frontier) {
                int u = __builtin_ctz(frontier);
                frontier &= frontier - 1;
                nxt |= out[u];
            }
            nxt &= ~reach;
            reach |= nxt;
            frontier = nxt;
        }
        if (reach != full) return false;
    }
    return true;
}

int count_2_disjoint_qk_covers(const uint16_t out[10], int n, int& qk_count, int& min_qk_sz) {
    uint16_t full = (1U << n) - 1;
    uint16_t n1[10], n2[10];
    for (int i = 0; i < n; ++i) {
        n1[i] = (1U << i) | out[i];
        uint16_t r2 = n1[i], m = out[i];
        while (m) { int u = __builtin_ctz(m); m &= m - 1; r2 |= out[u]; }
        n2[i] = r2;
    }
    vector<pair<uint16_t, uint16_t>> qks;
    min_qk_sz = n;
    for (uint16_t mask = 1; mask < (1U << n); ++mask) {
        bool ind = true;
        uint16_t cov1 = 0, cov2 = 0, m = mask;
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            if (out[v] & mask) { ind = false; break; }
            cov1 |= n1[v]; cov2 |= n2[v];
        }
        if (ind && cov2 == full) {
            qks.push_back({mask, cov1});
            min_qk_sz = min(min_qk_sz, __builtin_popcount(mask));
        }
    }
    qk_count = (int)qks.size();
    int pairs = 0;
    for (size_t i = 0; i < qks.size(); ++i)
        for (size_t j = i + 1; j < qks.size(); ++j)
            if ((qks[i].first & qks[j].first) == 0 && (qks[i].second | qks[j].second) == full)
                ++pairs;
    return pairs;
}

int main() {
    mt19937_64 rng(20261204);
    const int n = 10;
    uint16_t full = (1U << n) - 1;

    // All 10 9-vertex-critical oriented Delta^-<=3 cores from audit_n9_indep
    const uint16_t cores9[10][9] = {
        {88,168,304,196,322,385,38,21,11},
        {88,168,304,196,386,321,22,37,11},
        {152,104,304,324,386,81,133,14,35},
        {296,224,138,400,35,324,13,81,22},
        {296,112,138,400,161,324,13,67,22},
        {104,304,386,148,161,324,14,67,25},
        {296,112,386,148,161,324,13,67,26},
        {272,100,88,178,416,321,137,7,14},
        {96,12,200,304,385,212,274,11,39},
        {126,160,264,272,260,192,130,29,99}
    };

    // Part 1: Exhaustive / massive extensions of the 10 9v-critical cores to n=10 oriented SC Delta^-<=3
    // (vertex 9 has 1..3 in-neighbors from 0..8, and out-neighbors into 0..8 where din<3 OR by rerouting 1..2 arcs)
    long long ext_tested = 0, ext_non2 = 0, ext_vcrit10 = 0, ext_fail2cov = 0, ext_fail3 = 0;
    int min_pairs = 1e9, worst_qkc = 0, worst_minqk = 0;
    uint16_t worst_out[10]{};

    // For each core, do 2000 random valid extensions + arc-rewirings keeping Delta^-<=3, oriented, SC
    for (int c = 0; c < 10; ++c) {
        for (int rep = 0; rep < 3000; ++rep) {
            uint16_t out[10]{};
            int din[10]{};
            for (int i = 0; i < 9; ++i) {
                out[i] = cores9[c][i];
                for (int j = 0; j < 9; ++j) if ((out[i] >> j) & 1) din[j]++;
            }
            // Delete 1..4 random arcs in core9 so vertex 9 can send arcs into 0..8
            int del_cnt = 1 + (rng() % 4);
            for (int d = 0; d < del_cnt; ++d) {
                int u = rng() % 9;
                if (!out[u]) continue;
                int v = __builtin_ctz(out[u]);
                // Pick random out-neighbor
                int k = rng() % __builtin_popcount(out[u]);
                uint16_t m = out[u];
                while (k--) m &= m - 1;
                v = __builtin_ctz(m);
                out[u] &= ~(1U << v);
                din[v]--;
            }
            // Connect vertex 9: send arcs from 9 to all v with din[v] < 3 (randomly subset, at least 1),
            // and 1..3 in-arcs to 9 from non-adjacent vertices
            vector<int> low;
            for (int v = 0; v < 9; ++v) if (din[v] < 3) low.push_back(v);
            shuffle(low.begin(), low.end(), rng);
            int out9 = 1 + (rng() % (int)low.size());
            for (int i = 0; i < out9; ++i) {
                out[9] |= (1U << low[i]);
                din[low[i]]++;
            }
            vector<int> free9;
            for (int v = 0; v < 9; ++v) if (!((out[9] >> v) & 1)) free9.push_back(v);
            if (free9.empty()) continue;
            shuffle(free9.begin(), free9.end(), rng);
            int in9 = 1 + (rng() % min(3, (int)free9.size()));
            for (int i = 0; i < in9; ++i) {
                out[free9[i]] |= (1U << 9);
                din[9]++;
            }
            // Top up remaining din < 3 randomly to maximize density (hardness for 2-acyclicity)
            for (int v = 0; v < 10; ++v) {
                while (din[v] < 3) {
                    vector<int> cands;
                    for (int u = 0; u < 10; ++u) {
                        if (u == v) continue;
                        if (((out[u] >> v) & 1) || ((out[v] >> u) & 1)) continue;
                        cands.push_back(u);
                    }
                    if (cands.empty()) break;
                    int u = cands[rng() % cands.size()];
                    out[u] |= (1U << v);
                    din[v]++;
                }
            }
            ++ext_tested;
            if (!is_sc(out, n)) continue;
            if (is_2_acyclic_mask(out, full)) continue;
            ++ext_non2;
            if (!is_3_acyclic(out, n)) ++ext_fail3;
            bool vc = true;
            for (int v = 0; v < n && vc; ++v) {
                if (!is_2_acyclic_mask(out, full ^ (1U << v))) vc = false;
            }
            if (vc) ++ext_vcrit10;
            int qkc = 0, mqk = 0;
            int pc = count_2_disjoint_qk_covers(out, n, qkc, mqk);
            if (pc == 0) ++ext_fail2cov;
            if (pc < min_pairs) {
                min_pairs = pc; worst_qkc = qkc; worst_minqk = mqk;
                for (int i = 0; i < n; ++i) worst_out[i] = out[i];
            }
        }
    }

    // Part 2: SA specifically hunting for non-2-acyclic n=10 oriented SC Delta^-<=3 with MIN 2-Cover pairs
    // Start from random 3-in-regular oriented n=10, hill-climb to minimize (is_2_acyc * 1000 + pair_count)
    long long sa_non2 = 0, sa_vcrit10 = 0, sa_fail2cov = 0, sa_fail3 = 0;
    for (int restart = 0; restart < 200; ++restart) {
        // Start from a known non-2-acyclic graph (core9[restart%10] + vertex 9)
        uint16_t out[10]{};
        int din[10]{};
        int c = restart % 10;
        for (int i = 0; i < 9; ++i) {
            out[i] = cores9[c][i];
            for (int j = 0; j < 9; ++j) if ((out[i] >> j) & 1) din[j]++;
        }
        // Add 3 in-arcs to 9, 1 out-arc from 9 by removing 1 arc into target
        int tgt = rng() % 9;
        for (int u = 0; u < 9; ++u) if ((out[u] >> tgt) & 1) { out[u] &= ~(1U << tgt); din[tgt]--; break; }
        out[9] |= (1U << tgt); din[tgt]++;
        for (int u = 0; u < 9 && din[9] < 3; ++u) if (u != tgt) { out[u] |= (1U << 9); din[9]++; }

        int cur_score = 10000;
        for (int step = 0; step < 300; ++step) {
            // Arc-swap move preserving din<=3 and oriented:
            // pick v, delete one in-arc u1->v, add one in-arc u2->v
            int v = rng() % n;
            vector<int> ins, non_adj;
            for (int u = 0; u < n; ++u) {
                if (u == v) continue;
                if ((out[u] >> v) & 1) ins.push_back(u);
                else if (!((out[v] >> u) & 1)) non_adj.push_back(u);
            }
            if (ins.empty() || non_adj.empty()) continue;
            int u1 = ins[rng() % ins.size()];
            int u2 = non_adj[rng() % non_adj.size()];
            out[u1] &= ~(1U << v);
            out[u2] |= (1U << v);
            if (!is_sc(out, n) || is_2_acyclic_mask(out, full)) {
                out[u2] &= ~(1U << v);
                out[u1] |= (1U << v);
                continue;
            }
            ++sa_non2;
            if (!is_3_acyclic(out, n)) ++sa_fail3;
            bool vc = true;
            for (int w = 0; w < n && vc; ++w) if (!is_2_acyclic_mask(out, full ^ (1U << w))) vc = false;
            if (vc) ++sa_vcrit10;
            int qkc = 0, mqk = 0;
            int pc = count_2_disjoint_qk_covers(out, n, qkc, mqk);
            if (pc == 0) ++sa_fail2cov;
            if (pc <= cur_score || (rng() % 10 == 0)) {
                cur_score = pc;
                if (pc < min_pairs) {
                    min_pairs = pc; worst_qkc = qkc; worst_minqk = mqk;
                    for (int i = 0; i < n; ++i) worst_out[i] = out[i];
                }
            } else {
                out[u2] &= ~(1U << v);
                out[u1] |= (1U << v);
            }
        }
    }

    cout << "Part 1 (core9 extensions): tested=" << ext_tested << " non_2acyc=" << ext_non2
         << " vcrit10=" << ext_vcrit10 << " fail3=" << ext_fail3 << " fail2Cov=" << ext_fail2cov << "\n";
    cout << "Part 2 (SA arc-swap on non-2acyc n=10): non_2acyc_steps=" << sa_non2
         << " vcrit10=" << sa_vcrit10 << " fail3=" << sa_fail3 << " fail2Cov=" << sa_fail2cov << "\n";
    cout << "Global min 2-Disjoint-QK N^+-Cover pairs found: " << min_pairs
         << " (qk_count=" << worst_qkc << ", min_qk_sz=" << worst_minqk << ")\n";
    cout << "  Worst witness masks=[";
    for (int i = 0; i < n; ++i) cout << (i ? "," : "") << worst_out[i];
    cout << "]\n";
    return 0;
}
