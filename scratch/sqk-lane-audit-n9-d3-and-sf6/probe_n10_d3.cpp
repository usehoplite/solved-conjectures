#include <algorithm>
#include <cstdint>
#include <iostream>
#include <random>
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

bool is_2_acyclic(const uint16_t out[10], int n) {
    auto dfs = [&](auto&& self, int idx, uint16_t c0, uint16_t c1) -> bool {
        if (idx == n) return true;
        uint16_t nc0 = c0 | (1U << idx);
        if (!has_cycle_through(out, nc0, idx)) {
            if (self(self, idx + 1, nc0, c1)) return true;
        }
        uint16_t nc1 = c1 | (1U << idx);
        if (!has_cycle_through(out, nc1, idx)) {
            if (self(self, idx + 1, c0, nc1)) return true;
        }
        return false;
    };
    return dfs(dfs, 1, 1U, 0);
}

bool is_3_acyclic(const uint16_t out[10], int n) {
    auto dfs = [&](auto&& self, int idx, uint16_t c0, uint16_t c1, uint16_t c2) -> bool {
        if (idx == n) return true;
        uint16_t nc0 = c0 | (1U << idx);
        if (!has_cycle_through(out, nc0, idx) && self(self, idx + 1, nc0, c1, c2)) return true;
        uint16_t nc1 = c1 | (1U << idx);
        if (!has_cycle_through(out, nc1, idx) && self(self, idx + 1, c0, nc1, c2)) return true;
        uint16_t nc2 = c2 | (1U << idx);
        if (!has_cycle_through(out, nc2, idx) && self(self, idx + 1, c0, c1, nc2)) return true;
        return false;
    };
    return dfs(dfs, 1, 1U, 0, 0);
}

bool is_strongly_connected(const uint16_t out[10], int n) {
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

// Check 2-Disjoint-QK N^+-Cover: exists disjoint Q1, Q2 (both QKs) with N^+[Q1] | N^+[Q2] == full
bool has_2_disjoint_qk_cover(const uint16_t out[10], int n, int& qk_count, int& pair_count) {
    uint16_t full = (1U << n) - 1;
    uint16_t n1[10], n2[10];
    for (int i = 0; i < n; ++i) {
        n1[i] = (1U << i) | out[i];
        uint16_t r2 = n1[i];
        uint16_t m = out[i];
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            r2 |= out[u];
        }
        n2[i] = r2;
    }
    vector<pair<uint16_t, uint16_t>> qks; // (Q, N^+[Q])
    for (uint16_t mask = 1; mask < (1U << n); ++mask) {
        // Check independent
        bool ind = true;
        uint16_t cov1 = 0, cov2 = 0;
        uint16_t m = mask;
        while (m) {
            int v = __builtin_ctz(m);
            m &= m - 1;
            if (out[v] & mask) { ind = false; break; }
            cov1 |= n1[v];
            cov2 |= n2[v];
        }
        if (ind && cov2 == full) {
            qks.push_back({mask, cov1});
        }
    }
    qk_count = (int)qks.size();
    pair_count = 0;
    for (size_t i = 0; i < qks.size(); ++i) {
        for (size_t j = i + 1; j < qks.size(); ++j) {
            if ((qks[i].first & qks[j].first) == 0 && (qks[i].second | qks[j].second) == full) {
                ++pair_count;
            }
        }
    }
    return pair_count > 0;
}

// Generate random oriented n=10 digraph with exact d^- <= 3 (trying 3-in-regular and mixed)
int main() {
    mt19937_64 rng(20261204);
    const int n = 10;
    long long trials = 0, sc_cnt = 0, non2_cnt = 0, fail3_cnt = 0, fail2cov_cnt = 0;
    int min_pairs = 1e9, min_qks = 1e9;
    int vcrit10_cnt = 0;
    uint16_t worst_out[10]{};
    bool have_worst = false;

    // Mix of random 3-in-regular oriented digraphs and targeted mutations from 9v-critical + 1 vertex
    for (int t = 0; t < 200000; ++t) {
        uint16_t out[10]{};
        int din[10]{};
        bool ok = true;
        // Pick 3 in-neighbors for each vertex (or 2 for vertex 0 in 20% of trials)
        int order[10] = {0,1,2,3,4,5,6,7,8,9};
        shuffle(order, order + n, rng);
        for (int idx = 0; idx < n && ok; ++idx) {
            int v = order[idx];
            int target = (t % 5 == 0 && idx == 0) ? 2 : 3;
            int cand[10], cc = 0;
            for (int u = 0; u < n; ++u) {
                if (u == v) continue;
                if ((out[v] >> u) & 1) continue; // oriented!
                if ((out[u] >> v) & 1) continue;
                cand[cc++] = u;
            }
            if (cc < target) { ok = false; break; }
            shuffle(cand, cand + cc, rng);
            for (int k = 0; k < target; ++k) {
                out[cand[k]] |= (1U << v);
                din[v]++;
            }
        }
        if (!ok) continue;
        ++trials;
        // Require delta^+ >= 1 (actually SC checks it)
        if (!is_strongly_connected(out, n)) continue;
        ++sc_cnt;
        if (is_2_acyclic(out, n)) continue;
        ++non2_cnt;
        if (!is_3_acyclic(out, n)) ++fail3_cnt;
        // Check 10-vertex-criticality
        bool vc = true;
        for (int v = 0; v < n && vc; ++v) {
            uint16_t sub[10];
            for (int i = 0; i < n; ++i) sub[i] = out[i] & ~(1U << v);
            sub[v] = 0;
            // Check 2-acyclic on V\{v}
            uint16_t Vm = ((1U << n) - 1) ^ (1U << v);
            int verts[10], k = 0;
            for (int i = 0; i < n; ++i) if ((Vm >> i) & 1) verts[k++] = i;
            auto dfs = [&](auto&& self, int ii, uint16_t c0, uint16_t c1) -> bool {
                if (ii == k) return true;
                int u = verts[ii];
                if (!has_cycle_through(sub, c0 | (1U << u), u) && self(self, ii + 1, c0 | (1U << u), c1)) return true;
                if (!has_cycle_through(sub, c1 | (1U << u), u) && self(self, ii + 1, c0, c1 | (1U << u))) return true;
                return false;
            };
            if (!dfs(dfs, 1, 1U << verts[0], 0)) vc = false;
        }
        if (vc) ++vcrit10_cnt;

        int qkc = 0, pc = 0;
        bool cov = has_2_disjoint_qk_cover(out, n, qkc, pc);
        if (!cov) ++fail2cov_cnt;
        if (pc < min_pairs) {
            min_pairs = pc;
            min_qks = qkc;
            for (int i = 0; i < n; ++i) worst_out[i] = out[i];
            have_worst = true;
        }
    }

    cout << "n=10 Delta^-<=3 random probe: valid=" << trials
         << " SC=" << sc_cnt << " non_2acyc=" << non2_cnt
         << " vcrit10=" << vcrit10_cnt
         << " fail_3acyc=" << fail3_cnt
         << " fail_2Cover=" << fail2cov_cnt
         << " min_disjoint_cover_pairs=" << min_pairs
         << " (at qk_count=" << min_qks << ")\n";
    if (have_worst) {
        cout << "  Min-pair witness masks=[";
        for (int i = 0; i < n; ++i) cout << (i ? "," : "") << worst_out[i];
        cout << "]\n";
    }
    return 0;
}
