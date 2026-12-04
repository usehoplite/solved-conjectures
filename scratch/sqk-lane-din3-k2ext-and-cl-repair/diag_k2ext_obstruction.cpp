#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[32], in[32];
    Digraph(int n_ = 0) : n(n_) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
    }
    void add_arc(int u, int v) {
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    int d_out(int u) const { return __builtin_popcount(out[u]); }
    int d_in(int u) const { return __builtin_popcount(in[u]); }
};

bool is_strongly_connected(const Digraph& D) {
    if (D.n <= 1) return true;
    auto reach = [&](bool rev) {
        uint32_t vis = 1u, q = 1u;
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            uint32_t nxt = (rev ? D.in[u] : D.out[u]) & ~vis;
            vis |= nxt; q |= nxt;
        }
        return vis == ((1u << D.n) - 1);
    };
    return reach(false) && reach(true);
}

uint32_t closed_out(const Digraph& D, uint32_t mask) {
    uint32_t res = mask, m = mask;
    while (m) { int u = __builtin_ctz(m); m &= m - 1; res |= D.out[u]; }
    return res;
}

bool is_independent(const Digraph& D, uint32_t mask) {
    uint32_t m = mask;
    while (m) { int u = __builtin_ctz(m); m &= m - 1; if (D.out[u] & mask) return false; }
    return true;
}

bool is_qk(const Digraph& D, uint32_t mask) {
    if (!is_independent(D, mask)) return false;
    uint32_t r1 = closed_out(D, mask);
    return closed_out(D, r1) == ((1u << D.n) - 1);
}

vector<uint32_t> all_out_kernels(const Digraph& D, uint32_t sub) {
    vector<uint32_t> res;
    function<void(uint32_t, uint32_t, uint32_t)> dfs = [&](uint32_t cur, uint32_t cov, uint32_t avail) {
        uint32_t uncov = sub & ~cov;
        if (!uncov) { res.push_back(cur); return; }
        int best_u = -1, best_cnt = 100;
        uint32_t m = uncov;
        while (m) {
            int u = __builtin_ctz(m); m &= m - 1;
            uint32_t cands = ((1u << u) | D.in[u]) & avail;
            int cnt = __builtin_popcount(cands);
            if (cnt == 0) return;
            if (cnt < best_cnt) { best_cnt = cnt; best_u = u; }
        }
        uint32_t cands = ((1u << best_u) | D.in[best_u]) & avail;
        while (cands) {
            int w = __builtin_ctz(cands); cands &= cands - 1;
            uint32_t ban = (1u << w) | D.out[w] | D.in[w];
            dfs(cur | (1u << w), cov | (1u << w) | (D.out[w] & sub), avail & ~ban);
            avail &= ~(1u << w);
        }
    };
    dfs(0, 0, sub);
    return res;
}

bool can_extend_K2_to_QK(const Digraph& D, uint32_t K2, uint32_t L1, uint32_t& out_Q2) {
    uint32_t full = (1u << D.n) - 1;
    uint32_t ban = 0, m = K2;
    while (m) { int u = __builtin_ctz(m); m &= m - 1; ban |= (1u << u) | D.out[u] | D.in[u]; }
    uint32_t R1 = L1 & ~ban;
    function<bool(uint32_t, uint32_t)> dfs = [&](uint32_t cur, uint32_t avail) -> bool {
        uint32_t r1 = closed_out(D, cur);
        uint32_t r2 = closed_out(D, r1);
        if (r2 == full) { out_Q2 = cur; return true; }
        uint32_t uncov = full & ~r2;
        int best_u = -1, best_cnt = 100;
        uint32_t mm = uncov;
        while (mm) {
            int u = __builtin_ctz(mm); mm &= mm - 1;
            uint32_t r_in2 = (1u << u) | D.in[u];
            uint32_t m2 = D.in[u];
            while (m2) { int x = __builtin_ctz(m2); m2 &= m2 - 1; r_in2 |= D.in[x]; }
            uint32_t cands = r_in2 & avail;
            int cnt = __builtin_popcount(cands);
            if (cnt == 0) return false;
            if (cnt < best_cnt) { best_cnt = cnt; best_u = u; }
        }
        uint32_t r_in2 = (1u << best_u) | D.in[best_u];
        uint32_t m2 = D.in[best_u];
        while (m2) { int x = __builtin_ctz(m2); m2 &= m2 - 1; r_in2 |= D.in[x]; }
        uint32_t cands = r_in2 & avail;
        while (cands) {
            int w = __builtin_ctz(cands); cands &= cands - 1;
            uint32_t wban = (1u << w) | D.out[w] | D.in[w];
            if (dfs(cur | (1u << w), avail & ~wban)) return true;
            avail &= ~(1u << w);
        }
        return false;
    };
    return dfs(K2, R1);
}

// Build Two_P7 with k switched arcs between copy A (0..6) and copy B (7..13)
// P7: u -> (u + d) % 7 for d in {1, 2, 4}
Digraph build_two_P7_switched(int k_switches) {
    Digraph D(14);
    auto addP7 = [&](int off) {
        for (int u = 0; u < 7; ++u)
            for (int d : {1, 2, 4})
                D.add_arc(off + u, off + (u + d) % 7);
    };
    addP7(0);
    addP7(7);
    // Switch arc (i -> (i+1)%7) in A and (7+i -> 7+(i+1)%7) in B to cross-arcs
    for (int i = 0; i < k_switches; ++i) {
        int a1 = i, a2 = (i + 1) % 7;
        int b1 = 7 + i, b2 = 7 + (i + 1) % 7;
        D.out[a1] ^= (1u << a2); D.in[a2] ^= (1u << a1);
        D.out[b1] ^= (1u << b2); D.in[b2] ^= (1u << b1);
        D.add_arc(a1, b2);
        D.add_arc(b1, a2);
    }
    return D;
}

// Check if a digraph has ANY pure K2-ext Q1 (sampling or exact for n<=16)
bool has_any_pure_K2ext(const Digraph& D, int& tested_qks, int& good_qks) {
    tested_qks = 0; good_qks = 0;
    uint32_t full = (1u << D.n) - 1;
    // Find QKs via exact DFS (cap at 5000 QKs)
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t avail) {
        if (tested_qks >= 5000) return;
        if (idx == D.n) {
            if (is_qk(D, cur)) {
                tested_qks++;
                uint32_t r1 = closed_out(D, cur);
                uint32_t L1 = r1 & ~cur;
                uint32_t L2 = full & ~r1;
                auto K2s = all_out_kernels(D, L2);
                for (uint32_t K2 : K2s) {
                    uint32_t Q2 = 0;
                    if (can_extend_K2_to_QK(D, K2, L1, Q2)) {
                        good_qks++;
                        break;
                    }
                }
            }
            return;
        }
        // Prune: if cur + avail cannot even 2-reach something? Skip pruning for small n<=14
        dfs(idx + 1, cur, avail);
        if ((avail >> idx) & 1u) {
            uint32_t ban = (1u << idx) | D.out[idx] | D.in[idx];
            dfs(idx + 1, cur | (1u << idx), avail & ~ban);
        }
    };
    dfs(0, 0, full);
    return good_qks > 0;
}

int main() {
    cout << "=== TEST 1: All 3-regular oriented SC circulants (n = 9..16) for pure K2-ext ===" << endl;
    int circ_total = 0, circ_fail = 0;
    for (int n = 9; n <= 16; ++n) {
        int n_tot = 0, n_fail = 0;
        for (int a = 1; a < n; ++a) {
            if (2 * a == n) continue;
            for (int b = a + 1; b < n; ++b) {
                if (2 * b == n || a + b == n) continue;
                for (int c = b + 1; c < n; ++c) {
                    if (2 * c == n || a + c == n || b + c == n) continue;
                    if (gcd(n, gcd(a, gcd(b, c))) != 1) continue;
                    Digraph D(n);
                    for (int u = 0; u < n; ++u) {
                        D.add_arc(u, (u + a) % n);
                        D.add_arc(u, (u + b) % n);
                        D.add_arc(u, (u + c) % n);
                    }
                    n_tot++; circ_total++;
                    // Fast check: test QKs starting with vertex 0 (by vertex-transitivity!)
                    uint32_t full = (1u << n) - 1;
                    bool ok = false;
                    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t avail) {
                        if (ok) return;
                        if (idx == n) {
                            if (is_qk(D, cur)) {
                                uint32_t r1 = closed_out(D, cur);
                                uint32_t L1 = r1 & ~cur;
                                uint32_t L2 = full & ~r1;
                                auto K2s = all_out_kernels(D, L2);
                                for (uint32_t K2 : K2s) {
                                    uint32_t Q2 = 0;
                                    if (can_extend_K2_to_QK(D, K2, L1, Q2)) { ok = true; return; }
                                }
                            }
                            return;
                        }
                        if ((avail >> idx) & 1u) {
                            uint32_t ban = (1u << idx) | D.out[idx] | D.in[idx];
                            dfs(idx + 1, cur | (1u << idx), avail & ~ban);
                        }
                        if (!ok) dfs(idx + 1, cur, avail);
                    };
                    uint32_t ban0 = 1u | D.out[0] | D.in[0];
                    dfs(1, 1u, full & ~ban0);
                    if (!ok) {
                        n_fail++; circ_fail++;
                        cout << "  FAIL Circ(" << n << ", {" << a << "," << b << "," << c << "})" << endl;
                    }
                }
            }
        }
        cout << "  n=" << n << ": " << n_tot << " circulants, pure-K2-ext fails = " << n_fail << endl;
    }
    cout << "Total circulants tested: " << circ_total << ", fails: " << circ_fail << endl;

    cout << "\n=== TEST 2: Two_P7_kswitch (n=14, k=1,2,3) for pure K2-ext ===" << endl;
    for (int k : {1, 2, 3}) {
        Digraph D = build_two_P7_switched(k);
        int tq = 0, gq = 0;
        bool ok = has_any_pure_K2ext(D, tq, gq);
        cout << "  Two_P7_" << k << "switch: SC=" << is_strongly_connected(D)
             << " tested_qks=" << tq << " pure_K2ext_good_qks=" << gq << " ok=" << ok << endl;
    }
    return 0;
}
