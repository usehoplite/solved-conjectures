import time
from fractions import Fraction
from probe_scc_and_singleqk import exact_joint_strong_sim_lp, get_b_relaxed_qks

def try_fast_witness(n, qks, co):
    """
    Fast exact rational witness check before calling full Fraction simplex:
    1) Check if there exist 2 disjoint QKs Q1, Q2 such that Q1 u Q2? No, check 1/2 Q1 + 1/2 Q2!
    2) Check uniform over all QKs!
    3) Check 1/2 Q1 + 1/2 Q2 for any pair (Q1, Q2) (takes O(m^2) bit ops, tiny for n=5!).
    """
    full = (1 << n) - 1
    m = len(qks)
    # Check 2-point uniform mixtures 1/2 Q_i + 1/2 Q_j:
    # Pr[v in Q] <= 1/2 iff (Q_i & Q_j) == 0 (disjoint!)
    # Pr[v in N+[Q]] >= 1/2 iff (co_i | co_j) == full!
    for i in range(m):
        qi, ci = qks[i], co[i]
        for j in range(i + 1, m):
            if (qi & qks[j]) == 0 and (ci | co[j]) == full:
                return True, "2-mix"
    # Check uniform over all QKs
    cnt_q = [0] * n
    cnt_c = [0] * n
    for q, c in zip(qks, co):
        for v in range(n):
            if (q >> v) & 1: cnt_q[v] += 1
            if (c >> v) & 1: cnt_c[v] += 1
    if all(2 * cnt_q[v] <= m and 2 * cnt_c[v] >= m for v in range(n)):
        return True, "uniform"
    return False, None

# Generate all 5,048 canonical SC digraphs on n=5 using the C++ tool? No, let's dump them from C++ or test speed!
# Actually let's check how fast Python can verify a list of canonical codes dumped by C++, OR generate n=2,3,4,5 directly!
# Wait: 2^20 in Python is slow; let's check n=2,3,4 in Python and see how many of the 5,048 need simplex!
import subprocess

code_dump = r'''
#include <bits/stdc++.h>
using namespace std;
inline bool is_sc5(const uint8_t out[5]) {
    for (int s = 0; s < 5; ++s) {
        uint8_t vis = 1u << s, q = 1u << s;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint8_t nxt = out[u] & ~vis; vis |= nxt; q |= nxt; }
        if (vis != 31) return false;
    }
    return true;
}
int main() {
    int p[5] = {0,1,2,3,4};
    vector<array<int,5>> perms;
    do { perms.push_back({p[0],p[1],p[2],p[3],p[4]}); } while (next_permutation(p, p+5));
    unordered_set<uint32_t> seen; seen.reserve(8192);
    for (uint32_t code = 0; code < (1u << 20); ++code) {
        uint8_t out[5] = {0,0,0,0,0};
        int bit = 0;
        for (int u = 0; u < 5; ++u) for (int v = 0; v < 5; ++v) if (u != v) { if ((code >> bit) & 1u) out[u] |= (1u << v); bit++; }
        if (!is_sc5(out)) continue;
        uint32_t best = UINT32_MAX;
        for (auto& pm : perms) {
            uint32_t c = 0; int b = 0;
            for (int u = 0; u < 5; ++u) {
                uint8_t row = out[pm[u]];
                for (int v = 0; v < 5; ++v) if (u != v) { if ((row >> pm[v]) & 1u) c |= (1u << b); b++; }
            }
            if (c < best) best = c;
        }
        if (seen.insert(best).second) cout << best << "\n";
    }
}
'''
with open('/tmp/dump_sc5.cpp', 'w') as f: f.write(code_dump)
subprocess.run(['g++', '-O3', '-std=c++17', '/tmp/dump_sc5.cpp', '-o', '/tmp/dump_sc5'], check=True)
t0 = time.time()
out_str = subprocess.check_output(['/tmp/dump_sc5'], text=True)
codes = [int(x) for x in out_str.split()]
print(f"Dumped {len(codes)} canonical SC n=5 digraphs in {time.time()-t0:.2f}s")

t1 = time.time()
fast_2mix = 0
fast_unif = 0
simplex_calls = 0
fails = 0
for code in codes:
    out = [0] * 5
    bit = 0
    for u in range(5):
        for v in range(5):
            if u != v:
                if (code >> bit) & 1:
                    out[u] |= 1 << v
                bit += 1
    qks, co = get_b_relaxed_qks(5, out, 0)
    ok, kind = try_fast_witness(5, qks, co)
    if ok:
        if kind == "2-mix": fast_2mix += 1
        else: fast_unif += 1
    else:
        simplex_calls += 1
        t_val, p, _ = exact_joint_strong_sim_lp(5, qks, co)
        if t_val < 0:
            fails += 1
print(f"EXACT FRACTION CERTIFICATION OF ALL {len(codes)} SC n=5 DIGRAPHS:")
print(f"  2-mix={fast_2mix}, uniform={fast_unif}, exact_simplex={simplex_calls}, fails={fails} in {time.time()-t1:.2f}s!")
