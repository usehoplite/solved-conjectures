#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1U << v);
        in[v] |= (1U << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1U << v);
        in[v] &= ~(1U << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1U; }
};

uint32_t reach2(const Digraph& D, uint32_t mask) {
    uint32_t r1 = mask;
    for (uint32_t m = mask; m; m &= m - 1) r1 |= D.out[__builtin_ctz(m)];
    uint32_t r2 = r1;
    for (uint32_t m = r1; m; m &= m - 1) r2 |= D.out[__builtin_ctz(m)];
    return r2;
}

bool is_indep(const Digraph& D, uint32_t mask) {
    for (uint32_t m = mask; m; m &= m - 1) {
        int u = __builtin_ctz(m);
        if (D.out[u] & mask) return false;
    }
    return true;
}

int main() {
    mt19937_64 rng(20261204);
    long long total_pairs = 0;
    long long m1_cases = 0, m1_swap_ok = 0, m1_swap_fail = 0;
    long long m1_greedy_ok = 0, m1_greedy_fail = 0;
    int min_M_seen = 1e9;
    bool printed_swap_fail = false;

    for (int n : {6, 8, 10, 12, 14}) {
        int h = n / 2;
        uint32_t full = (1U << n) - 1;
        int trials = (n <= 10) ? 400 : 120;
        for (int t = 0; t < trials; ++t) {
            Digraph D(n);
            for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
            double p = 0.25 + 0.15 * (t % 3);
            for (int u = 0; u < n; ++u) {
                for (int v = u + 1; v < n; ++v) {
                    if (D.has_arc(u, v) || D.has_arc(v, u)) continue;
                    if (uniform_real_distribution<double>(0, 1)(rng) < p) {
                        if (rng() & 1) D.add_arc(u, v);
                        else D.add_arc(v, u);
                    }
                }
            }
            for (int a = 0; a < n; ++a) {
                for (uint32_t m = D.out[a]; m; m &= m - 1) {
                    int b = __builtin_ctz(m);
                    if (__builtin_popcount(D.in[b]) < 2) continue;
                    D.del_arc(a, b);
                    uint32_t ban = D.out[a] | D.in[a] | D.out[b] | D.in[b] | (1U << a) | (1U << b);
                    uint32_t cand_mask = full & ~ban;
                    vector<int> cands;
                    for (uint32_t c = cand_mask; c; c &= c - 1) cands.push_back(__builtin_ctz(c));

                    uint32_t found_Q = 0;
                    function<void(int, uint32_t, int)> dfs = [&](int idx, uint32_t cur, int sz) {
                        if (found_Q) return;
                        if (reach2(D, cur) == full) {
                            found_Q = cur;
                            return;
                        }
                        if (sz == h || idx == (int)cands.size()) return;
                        int v = cands[idx];
                        if (!((D.out[v] | D.in[v]) & cur)) {
                            dfs(idx + 1, cur | (1U << v), sz + 1);
                        }
                        if (!found_Q) dfs(idx + 1, cur, sz);
                    };
                    dfs(0, (1U << a) | (1U << b), 2);
                    D.add_arc(a, b);

                    if (found_Q) {
                        uint32_t P = found_Q & ~(1U << b);
                        uint32_t M = full & ~reach2(D, P);
                        if (M == 0) continue;
                        total_pairs++;
                        int m_sz = __builtin_popcount(M);
                        min_M_seen = min(min_M_seen, m_sz);
                        if (m_sz == 1) {
                            m1_cases++;
                            int y = __builtin_ctz(M);
                            uint32_t P1 = (P & ~D.out[y]) | (1U << y);
                            if (is_indep(D, P1) && reach2(D, P1) == full) {
                                m1_swap_ok++;
                            } else {
                                m1_swap_fail++;
                                if (!printed_swap_fail && n <= 10) {
                                    printed_swap_fail = true;
                                    cout << "Found |M_e|=1 1-step swap failure at n=" << n
                                         << " e=(" << a << "->" << b << ") y=" << y
                                         << " Q_e=" << found_Q << " P_e=" << P << " P1=" << P1
                                         << " rem=" << (full & ~reach2(D, P1)) << "\n  adj=[";
                                    for (int i = 0; i < n; ++i) cout << D.out[i] << (i + 1 < n ? "," : "");
                                    cout << "]\n";
                                }
                                uint32_t cur = P1;
                                bool ok = false;
                                for (int step = 0; step < 5; ++step) {
                                    uint32_t rem = full & ~reach2(D, cur);
                                    if (rem == 0 && __builtin_popcount(cur) <= h) { ok = true; break; }
                                    int z = __builtin_ctz(rem);
                                    cur = (cur & ~D.out[z]) | (1U << z);
                                }
                                if (ok) m1_greedy_ok++; else m1_greedy_fail++;
                            }
                        }
                    }
                }
            }
        }
    }
    cout << "Total nontrivial (D, e, Q_e) pairs: " << total_pairs << "\n";
    cout << "Min |M_e| seen: " << min_M_seen << "\n";
    cout << "|M_e|=1 cases: " << m1_cases
         << " | 1-step swap ok: " << m1_swap_ok
         << " | 1-step swap fail: " << m1_swap_fail
         << " (iterated swap ok: " << m1_greedy_ok << ", fail: " << m1_greedy_fail << ")\n";
    return 0;
}
