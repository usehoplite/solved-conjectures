import subprocess
import sys
from fractions import Fraction

cpp_code = r'''
#include <bits/stdc++.h>
using namespace std;

uint64_t canonical_code(int n, const uint8_t out[8]) {
    uint8_t in_m[8] = {0};
    int deg[8];
    for (int u = 0; u < n; ++u)
        for (int v = 0; v < n; ++v)
            if ((out[u] >> v) & 1) in_m[v] |= (1u << u);
    for (int u = 0; u < n; ++u)
        deg[u] = (__builtin_popcount(out[u]) << 4) | __builtin_popcount(in_m[u]);
    int sig[8];
    for (int u = 0; u < n; ++u) {
        int s1 = 0, s2 = 0;
        for (int v = 0; v < n; ++v) {
            if ((out[u] >> v) & 1) s1 += deg[v];
            if ((in_m[u] >> v) & 1) s2 += deg[v];
        }
        sig[u] = (deg[u] << 16) | ((s1 & 0xFF) << 8) | (s2 & 0xFF);
    }
    int order[8];
    iota(order, order + n, 0);
    sort(order, order + n, [&](int a, int b) { return sig[a] < sig[b]; });
    vector<pair<int,int>> classes;
    for (int i = 0; i < n; ) {
        int j = i;
        while (j < n && sig[order[j]] == sig[order[i]]) ++j;
        classes.push_back({i, j});
        i = j;
    }
    uint64_t best = UINT64_MAX;
    int perm[8];
    function<void(int)> gen = [&](int cidx) {
        if (cidx == (int)classes.size()) {
            uint64_t code = 0;
            for (int i = 0; i < n; ++i) {
                uint8_t m = out[perm[i]], nm = 0;
                for (int j = 0; j < n; ++j)
                    if ((m >> perm[j]) & 1) nm |= (1u << j);
                code = (code << 8) | nm;
            }
            if (code < best) best = code;
            return;
        }
        int l = classes[cidx].first, r = classes[cidx].second;
        vector<int> sub(order + l, order + r);
        sort(sub.begin(), sub.end());
        do {
            for (int k = 0; k < r - l; ++k) perm[l + k] = sub[k];
            gen(cidx + 1);
        } while (next_permutation(sub.begin(), sub.end()));
    };
    gen(0);
    return best;
}

bool is_dag_mask8(int n, const uint8_t out[8], uint8_t mask) {
    uint8_t rem = mask;
    while (rem) {
        uint8_t next = rem;
        for (int v = 0; v < n; ++v)
            if (((rem >> v) & 1) && (out[v] & rem) == 0) next &= ~(1u << v);
        if (next == rem) return false;
        rem = next;
    }
    return true;
}

bool is_2_acyclic8(int n, const uint8_t out[8]) {
    uint8_t all = (1u << n) - 1u;
    int half = 1 << (n - 1);
    for (int sub = 0; sub < half; ++sub) {
        uint8_t mA = (sub << 1) | 1u;
        if (!is_dag_mask8(n, out, mA)) continue;
        if (is_dag_mask8(n, out, all ^ mA)) return true;
    }
    return false;
}

bool is_source_free8(int n, const uint8_t out[8]) {
    uint8_t in_m[8] = {0};
    for (int u = 0; u < n; ++u)
        for (int v = 0; v < n; ++v)
            if ((out[u] >> v) & 1) in_m[v] |= (1u << u);
    for (int v = 0; v < n; ++v) if (in_m[v] == 0) return false;
    return true;
}

bool is_strongly_connected8(int n, const uint8_t out[8]) {
    uint8_t all = (1u << n) - 1u;
    for (int s = 0; s < n; ++s) {
        uint8_t vis = 1u << s, q = 1u << s;
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            uint8_t nxt = out[u] & ~vis;
            vis |= nxt; q |= nxt;
        }
        if (vis != all) return false;
    }
    return true;
}

bool has_transitive_out_arc8(int n, const uint8_t out[8]) {
    uint8_t in_m[8] = {0};
    for (int u = 0; u < n; ++u)
        for (int v = 0; v < n; ++v)
            if ((out[u] >> v) & 1) in_m[v] |= (1u << u);
    for (int u = 0; u < n; ++u)
        for (int v = 0; v < n; ++v)
            if (((out[u] >> v) & 1) && __builtin_popcount(in_m[v]) >= 2)
                if ((out[v] & ~(out[u] | (1u << u))) == 0) return true;
    return false;
}

bool has_2_disjoint_qk_cover8(int n, const uint8_t out[8]) {
    uint8_t all = (1u << n) - 1u;
    vector<uint8_t> qks, covs;
    for (int mask = 1; mask < (1 << n); ++mask) {
        bool indep = true;
        uint8_t cov1 = mask;
        for (int u = 0; u < n; ++u) {
            if ((mask >> u) & 1) {
                if (out[u] & mask) { indep = false; break; }
                cov1 |= out[u];
            }
        }
        if (!indep) continue;
        uint8_t cov2 = cov1;
        for (int u = 0; u < n; ++u)
            if ((cov1 >> u) & 1) cov2 |= out[u];
        if (cov2 == all) { qks.push_back(mask); covs.push_back(cov1); }
    }
    for (size_t i = 0; i < qks.size(); ++i)
        for (size_t j = i + 1; j < qks.size(); ++j)
            if ((qks[i] & qks[j]) == 0 && (covs[i] | covs[j]) == all)
                return true;
    return false;
}

int main() {
    vector<vector<array<uint8_t,8>>> tourns(9);
    tourns[1].push_back({0,0,0,0,0,0,0,0});
    for (int n = 2; n <= 8; ++n) {
        unordered_set<uint64_t> seen;
        for (auto& base : tourns[n - 1]) {
            for (int mask = 0; mask < (1 << (n - 1)); ++mask) {
                array<uint8_t,8> cur = base;
                cur[n - 1] = 0;
                for (int u = 0; u < n - 1; ++u) {
                    if ((mask >> u) & 1) cur[n - 1] |= (1u << u);
                    else cur[u] |= (1u << (n - 1));
                }
                if (seen.insert(canonical_code(n, cur.data())).second)
                    tourns[n].push_back(cur);
            }
        }
    }
    unordered_set<uint64_t> visited;
    vector<array<uint8_t,8>> queue_g;
    for (auto& t : tourns[8]) {
        if (!is_2_acyclic8(8, t.data())) {
            if (visited.insert(canonical_code(8, t.data())).second) queue_g.push_back(t);
        }
    }
    size_t head = 0;
    while (head < queue_g.size()) {
        auto cur = queue_g[head++];
        for (int u = 0; u < 8; ++u) {
            uint8_t m = cur[u];
            while (m) {
                int v = __builtin_ctz(m); m &= m - 1;
                auto nxt = cur; nxt[u] &= ~(1u << v);
                if (!is_2_acyclic8(8, nxt.data())) {
                    if (visited.insert(canonical_code(8, nxt.data())).second)
                        queue_g.push_back(nxt);
                }
            }
        }
    }
    for (auto& g : queue_g) {
        if (!is_source_free8(8, g.data())) continue;
        if (!has_2_disjoint_qk_cover8(8, g.data())) {
            int arcs = 0;
            for (int u = 0; u < 8; ++u) arcs += __builtin_popcount(g[u]);
            cout << is_strongly_connected8(8, g.data()) << " "
                 << (arcs == 28) << " "
                 << has_transitive_out_arc8(8, g.data()) << " ";
            for (int u = 0; u < 8; ++u) cout << (int)g[u] << (u+1<8?" ":"\n");
        }
    }
    return 0;
}
'''

with open('/tmp/dump_n8_2cover_fails.cpp', 'w') as f:
    f.write(cpp_code)
subprocess.run(['g++', '-O3', '-std=c++17', '/tmp/dump_n8_2cover_fails.cpp', '-o', '/tmp/dump_n8_2cover_fails'], check=True)
res = subprocess.run(['/tmp/dump_n8_2cover_fails'], capture_output=True, text=True, check=True)
lines = [l.strip() for l in res.stdout.strip().splitlines() if l.strip()]
print(f"Total source-free n=8 non-2-acyclic oriented iso classes failing 2-Disjoint-QK N^+-Cover: {len(lines)}")

def get_qks(n, out):
    all_m = (1 << n) - 1
    qks = []
    covs = []
    for mask in range(1, 1 << n):
        indep = True
        cov1 = mask
        for u in range(n):
            if (mask >> u) & 1:
                if out[u] & mask:
                    indep = False
                    break
                cov1 |= out[u]
        if not indep:
            continue
        cov2 = cov1
        for u in range(n):
            if (cov1 >> u) & 1:
                cov2 |= out[u]
        if cov2 == all_m:
            qks.append(mask)
            covs.append(cov1)
    return qks, covs

def simplex_max(c, A, b):
    m = len(A)
    n = len(c)
    T = [[0.0] * (n + m + 2) for _ in range(m + 1)]
    basis = [n + i for i in range(m)]
    for i in range(m):
        for j in range(n):
            T[i][j] = float(A[i][j])
        T[i][n + i] = 1.0
        T[i][n + m] = -1.0
        T[i][n + m + 1] = float(b[i])

    def pivot(r, col):
        basis[r] = col
        piv = T[r][col]
        row_r = T[r]
        inv = 1.0 / piv
        for j in range(len(row_r)):
            row_r[j] *= inv
        for i in range(m + 1):
            if i == r:
                continue
            factor = T[i][col]
            if abs(factor) > 1e-15:
                row_i = T[i]
                for j in range(len(row_r)):
                    row_i[j] -= factor * row_r[j]

    min_b_row = min(range(m), key=lambda i: T[i][n + m + 1])
    if T[min_b_row][n + m + 1] < -1e-12:
        T[m][n + m] = 1.0
        pivot(min_b_row, n + m)
        while True:
            col = -1
            best_val = -1e-11
            for j in range(n + m + 1):
                if T[m][j] < best_val:
                    best_val = T[m][j]
                    col = j
            if col == -1:
                break
            r = -1
            best_ratio = float('inf')
            for i in range(m):
                if T[i][col] > 1e-11:
                    ratio = T[i][n + m + 1] / T[i][col]
                    if ratio < best_ratio - 1e-12 or (abs(ratio - best_ratio) <= 1e-12 and (r == -1 or basis[i] > basis[r])):
                        best_ratio = ratio
                        r = i
            if r == -1:
                return None, None
            pivot(r, col)
        if T[m][n + m + 1] < -1e-8:
            return None, None
        if (n + m) in basis:
            r = basis.index(n + m)
            for j in range(n + m):
                if abs(T[r][j]) > 1e-11:
                    pivot(r, j)
                    break
    for j in range(n + m + 2):
        T[m][j] = 0.0
    for j in range(n):
        T[m][j] = -float(c[j])
    for i in range(m):
        col = basis[i]
        if col < n and abs(T[m][col]) > 1e-15:
            factor = T[m][col]
            for j in range(n + m + 2):
                T[m][j] -= factor * T[i][j]
    while True:
        col = -1
        best_val = -1e-11
        for j in range(n + m):
            if T[m][j] < best_val:
                best_val = T[m][j]
                col = j
        if col == -1:
            break
        r = -1
        best_ratio = float('inf')
        for i in range(m):
            if T[i][col] > 1e-11:
                ratio = T[i][n + m + 1] / T[i][col]
                if ratio < best_ratio - 1e-12:
                    best_ratio = ratio
                    r = i
        if r == -1:
            return None, None
        pivot(r, col)
    x = [0.0] * n
    for i in range(m):
        if basis[i] < n:
            x[basis[i]] = T[i][n + m + 1]
    return T[m][n + m + 1], x

def solve_strongsim_lp(n, out):
    qks, covs = get_qks(n, out)
    m = len(qks)
    c = [0.0] * (m + 1)
    c[m] = 1.0
    A_ub = []
    b_ub = []
    A_ub.append([1.0] * m + [0.0]); b_ub.append(1.0)
    A_ub.append([-1.0] * m + [0.0]); b_ub.append(-1.0)
    for v in range(n):
        row = [1.0 if ((q >> v) & 1) else 0.0 for q in qks] + [0.0]
        A_ub.append(row)
        b_ub.append(0.5)
    for v in range(n):
        row = [-1.0 if ((cov >> v) & 1) else 0.0 for cov in covs] + [1.0]
        A_ub.append(row)
        b_ub.append(0.0)
    val, x = simplex_max(c, A_ub, b_ub)
    assert val is not None
    return x[m], x[:m], qks, covs

min_beta = 1.0
reduced_list = []
all_pass = True
for idx, line in enumerate(lines):
    parts = list(map(int, line.split()))
    sc, semi, trans = parts[0], parts[1], parts[2]
    out = parts[3:]
    beta, w, qks, covs = solve_strongsim_lp(8, out)
    if beta < min_beta:
        min_beta = beta
    if beta < 0.5 - 1e-9:
        all_pass = False
        print(f"FAIL StrongSim: idx={idx} sc={sc} semi={semi} trans={trans} out={out} beta={beta}")
    if sc == 1 and semi == 0 and trans == 0:
        supp = [(qks[i], covs[i], Fraction(w[i]).limit_denominator(1000)) for i in range(len(w)) if w[i] > 1e-7]
        s_sum = sum(x[2] for x in supp)
        supp = [(q, c, wt / s_sum) for q, c, wt in supp]
        max_q = max(sum(wt for q, c, wt in supp if (q >> v) & 1) for v in range(8))
        min_c = min(sum(wt for q, c, wt in supp if (c >> v) & 1) for v in range(8))
        print(f"REDUCED n=8 2-cover-fail: out={out}, num_QKs={len(qks)}, beta_lp={beta:.6f}, exact max_P(v in Q)={max_q}, min_P(v in N^+[Q])={min_c}, |supp|={len(supp)}")
        print(f"   supp = {[(q, str(wt)) for q, c, wt in supp]}")
        reduced_list.append((out, supp))

print(f"ALL {len(lines)} source-free n=8 2-cover-fail classes satisfy StrongSim? {all_pass} (min_beta={min_beta:.6f})")
