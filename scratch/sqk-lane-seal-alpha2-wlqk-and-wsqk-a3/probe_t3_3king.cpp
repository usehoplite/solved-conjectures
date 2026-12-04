#include <algorithm>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>
using namespace std;

// Search for a tournament T on n vertices where there exists a subset S of size s_sz
// such that no two 2-kings of T jointly dominate S (i.e. for all distinct 2-kings x, y,
// there exists z in S with z -> x and z -> y).
int main() {
    mt19937 rng(202612045);
    for (int n = 6; n <= 12; ++n) {
        int found3 = 0, found4 = 0, found5 = 0, found6 = 0;
        int trials = (n <= 9) ? 80000 : 30000;
        for (int t = 0; t < trials; ++t) {
            uint32_t out[16] = {0}, in[16] = {0};
            // Bias: create a 3-cycle of kings 0->1->2->0 and try to make others non-kings
            if (t % 2 == 0) {
                for (int i = 0; i < n; ++i)
                    for (int j = i + 1; j < n; ++j)
                        if (rng() & 1) { out[i] |= 1u << j; in[j] |= 1u << i; }
                        else { out[j] |= 1u << i; in[i] |= 1u << j; }
            } else {
                // Plant 0->1->2->0, and 3,4,5 beating pairs of {0,1,2}
                out[0] |= 1u << 1; in[1] |= 1u << 0;
                out[1] |= 1u << 2; in[2] |= 1u << 1;
                out[2] |= 1u << 0; in[0] |= 1u << 2;
                // 3->0,1; 2->3
                out[3] |= (1u << 0) | (1u << 1); in[0] |= 1u << 3; in[1] |= 1u << 3;
                out[2] |= 1u << 3; in[3] |= 1u << 2;
                // 4->1,2; 0->4
                out[4] |= (1u << 1) | (1u << 2); in[1] |= 1u << 4; in[2] |= 1u << 4;
                out[0] |= 1u << 4; in[4] |= 1u << 0;
                // 5->2,0; 1->5
                out[5] |= (1u << 2) | (1u << 0); in[2] |= 1u << 5; in[0] |= 1u << 5;
                out[1] |= 1u << 5; in[5] |= 1u << 1;
                for (int i = 0; i < n; ++i)
                    for (int j = i + 1; j < n; ++j) {
                        if (((out[i] | in[i]) >> j) & 1u) continue;
                        if (rng() & 1) { out[i] |= 1u << j; in[j] |= 1u << i; }
                        else { out[j] |= 1u << i; in[i] |= 1u << j; }
                    }
            }
            bool sf = true;
            for (int i = 0; i < n; ++i) if (in[i] == 0) { sf = false; break; }
            if (!sf) continue;
            uint32_t all = (1u << n) - 1u;
            vector<int> kings;
            for (int i = 0; i < n; ++i) {
                uint32_t r = (1u << i) | out[i], m = out[i];
                while (m) { int x = __builtin_ctz(m); m &= m - 1; r |= out[x]; }
                if (r == all) kings.push_back(i);
            }
            if (kings.size() < 3) continue;
            // Check if every pair of kings has a common in-neighbor in T (necessary for P7+-like 2-OKP-free!)
            bool all_pairs_have_common = true;
            uint32_t must_hit[100]; int np = 0;
            for (size_t i = 0; i < kings.size(); ++i)
                for (size_t j = i + 1; j < kings.size(); ++j) {
                    uint32_t cm = in[kings[i]] & in[kings[j]];
                    if (cm == 0) { all_pairs_have_common = false; break; }
                    if (np < 100) must_hit[np++] = cm;
                }
            if (!all_pairs_have_common) continue;
            // Find minimum hitting set S of must_hit[0..np-1]
            int min_s = n;
            for (int sz = 3; sz <= min(6, n); ++sz) {
                // quick check for sz == 3, 4, 5, 6 via recursion
                auto dfs = [&](auto&& self, int idx, uint32_t chosen, int cnt) -> bool {
                    if (cnt == sz) {
                        for (int p = 0; p < np; ++p) if ((must_hit[p] & chosen) == 0) return false;
                        return true;
                    }
                    if (idx == n || cnt + (n - idx) < sz) return false;
                    if (self(self, idx + 1, chosen | (1u << idx), cnt + 1)) return true;
                    return self(self, idx + 1, chosen, cnt);
                };
                if (dfs(dfs, 0, 0, 0)) { min_s = sz; break; }
            }
            if (min_s == 3) {
                found3++;
                if (found3 == 1) {
                    cout << "FOUND min_S=3 at n=" << n << " #kings=" << kings.size() << " kings:";
                    for (int k : kings) cout << " " << k;
                    cout << "\n  ARCS:";
                    for (int i = 0; i < n; ++i) for (int j = 0; j < n; ++j) if ((out[i] >> j) & 1u) cout << " (" << i << "," << j << ")";
                    cout << "\n";
                }
            }
            if (min_s == 4) found4++;
            if (min_s == 5) found5++;
            if (min_s == 6) found6++;
        }
        cout << "n=" << n << " | min_S=3:" << found3 << " min_S=4:" << found4 << " min_S=5:" << found5 << " min_S=6:" << found6 << "\n";
    }
    return 0;
}
