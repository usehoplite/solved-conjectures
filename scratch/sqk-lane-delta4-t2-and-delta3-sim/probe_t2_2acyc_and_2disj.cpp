#include <iostream>
#include <vector>
#include <algorithm>
#include <random>
#include <cmath>

using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out_mask, in_mask;
    Digraph(int n_ = 0) : n(n_), out_mask(n_, 0), in_mask(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out_mask[u] |= (1ULL << v);
        in_mask[v] |= (1ULL << u);
    }
    void rem_arc(int u, int v) {
        out_mask[u] &= ~(1ULL << v);
        in_mask[v] &= ~(1ULL << u);
    }
};

bool is_acyclic(const Digraph& D, uint64_t mask) {
    uint64_t rem = mask;
    while (rem) {
        uint64_t prog = 0, t = rem;
        while (t) {
            int u = __builtin_ctzll(t); t &= t - 1;
            if ((D.in_mask[u] & rem) == 0) prog |= (1ULL << u);
        }
        if (!prog) return false;
        rem &= ~prog;
    }
    return true;
}

bool is_2acyclic(const Digraph& D) {
    uint64_t A0 = 0, A1 = 0;
    auto dfs = [&](auto&& self, int v) -> bool {
        if (v == D.n) return true;
        if (is_acyclic(D, A0 | (1ULL << v))) {
            A0 |= (1ULL << v);
            if (self(self, v + 1)) return true;
            A0 &= ~(1ULL << v);
        }
        if (v > 0 && is_acyclic(D, A1 | (1ULL << v))) {
            A1 |= (1ULL << v);
            if (self(self, v + 1)) return true;
            A1 &= ~(1ULL << v);
        }
        return false;
    };
    return dfs(dfs, 0);
}

bool is_weakly_connected(const Digraph& D) {
    uint64_t vis = 1ULL, q = 1ULL;
    while (q) {
        int u = __builtin_ctzll(q); q &= q - 1;
        uint64_t nb = (D.out_mask[u] | D.in_mask[u]) & ~vis;
        vis |= nb; q |= nb;
    }
    return vis == ((1ULL << D.n) - 1);
}

void enum_qks(const Digraph& D, vector<uint64_t>& qks) {
    qks.clear();
    int n = D.n;
    uint64_t full = (1ULL << n) - 1;
    vector<uint64_t> adj_mask(n, 0), reach2(n, 0);
    for (int u = 0; u < n; ++u) {
        adj_mask[u] = D.out_mask[u] | D.in_mask[u] | (1ULL << u);
        uint64_t r1 = D.out_mask[u] | (1ULL << u);
        uint64_t r2 = r1;
        for (int v = 0; v < n; ++v) if ((r1 >> v) & 1) r2 |= D.out_mask[v];
        reach2[u] = r2;
    }
    auto dfs = [&](auto&& self, int start, uint64_t Q, uint64_t forb, uint64_t cov2) -> void {
        if (cov2 == full) qks.push_back(Q);
        uint64_t uncov = full & ~cov2;
        if (uncov) {
            uint64_t rem = (~forb) & full & ~((1ULL << start) - 1);
            uint64_t can = 0;
            for (int u = start; u < n; ++u) if ((rem >> u) & 1) can |= reach2[u];
            if ((uncov & can) != uncov) return;
        }
        for (int u = start; u < n; ++u) {
            if ((forb >> u) & 1) continue;
            self(self, u + 1, Q | (1ULL << u), forb | adj_mask[u], cov2 | reach2[u]);
        }
    };
    dfs(dfs, 0, 0, 0, 0);
}

int count_2disj_cov(const Digraph& D, const vector<uint64_t>& qks) {
    int n = D.n;
    uint64_t full = (1ULL << n) - 1;
    vector<uint64_t> cov1(qks.size());
    for (size_t i = 0; i < qks.size(); ++i) {
        uint64_t c = qks[i];
        for (int u = 0; u < n; ++u) if ((qks[i] >> u) & 1) c |= D.out_mask[u];
        cov1[i] = c;
    }
    int cnt = 0;
    for (size_t i = 0; i < qks.size(); ++i)
        for (size_t j = i + 1; j < qks.size(); ++j)
            if ((qks[i] & qks[j]) == 0 && (cov1[i] | cov1[j]) == full) cnt++;
    return cnt;
}

int main() {
    cout << "=== 1. Check 2-acyclic on all 735 oriented 3-regular circulants (n=7..15) ===\n";
    int c_tot = 0, c_not2a = 0;
    for (int n = 7; n <= 15; ++n) {
        int half = (n - 1) / 2;
        vector<int> cands;
        for (int d = 1; d < n; ++d) if (2 * d != n) cands.push_back(d);
        int C = (int)cands.size();
        for (int a = 0; a < C; ++a)
            for (int b = a + 1; b < C; ++b) {
                if (cands[a] + cands[b] == n) continue;
                for (int c = b + 1; c < C; ++c) {
                    if (cands[a] + cands[c] == n || cands[b] + cands[c] == n) continue;
                    if (cands[a] > half) continue;
                    Digraph D(n);
                    for (int u = 0; u < n; ++u) {
                        D.add_arc(u, (u + cands[a]) % n);
                        D.add_arc(u, (u + cands[b]) % n);
                        D.add_arc(u, (u + cands[c]) % n);
                    }
                    c_tot++;
                    if (!is_2acyclic(D)) {
                        c_not2a++;
                        cout << "  NOT 2-acyclic: C_" << n << "(" << cands[a] << "," << cands[b] << "," << cands[c]
                             << ") conn=" << is_weakly_connected(D) << "\n";
                    }
                }
            }
    }
    cout << "Circulants tested=" << c_tot << ", not_2acyclic=" << c_not2a << "\n\n";

    cout << "=== 2. Check P_7 + 1/2/3 attached vertices (oriented sink-free Delta^-<=3) ===\n";
    // Attach a C_3 {7,8,9} with arcs from P_7 into {7,8,9} (d^-(v)<=3)
    {
        Digraph D(10);
        for (int u = 0; u < 7; ++u) for (int d : {1, 2, 4}) D.add_arc(u, (u + d) % 7);
        D.add_arc(7, 8); D.add_arc(8, 9); D.add_arc(9, 7);
        // Add arcs from P_7 into 7,8,9:
        D.add_arc(0, 7); D.add_arc(1, 7);
        D.add_arc(2, 8); D.add_arc(3, 8);
        D.add_arc(4, 9); D.add_arc(5, 9);
        vector<uint64_t> qks;
        enum_qks(D, qks);
        cout << "P7 -> C3 (n=10): 2acyc=" << is_2acyclic(D) << ", |QKs|=" << qks.size()
             << ", 2disj_cov=" << count_2disj_cov(D, qks) << "\n";
    }

    cout << "\n=== 3. SA searching for connected oriented sink-free Delta^-<=3 with 0 2-disj-N+cov (n=8..13) ===\n";
    mt19937 rng(4242);
    for (int n = 8; n <= 12; ++n) {
        int min_cnt = 1e9;
        int not2a_found = 0;
        for (int rep = 0; rep < 30; ++rep) {
            Digraph D(n);
            for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
            for (int e = 0; e < 3 * n; ++e) {
                int u = rng() % n, v = rng() % n;
                if (u == v || ((D.out_mask[u] | D.in_mask[u]) >> v) & 1) continue;
                if (__builtin_popcountll(D.in_mask[v]) >= 3) continue;
                D.add_arc(u, v);
            }
            vector<uint64_t> qks;
            enum_qks(D, qks);
            int cur = count_2disj_cov(D, qks);
            if (cur < min_cnt) min_cnt = cur;
            for (int st = 0; st < 300; ++st) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                Digraph cand = D;
                bool ch = false;
                if (((cand.out_mask[u] >> v) & 1) && __builtin_popcountll(cand.out_mask[u]) > 1 && __builtin_popcountll(cand.in_mask[v]) > 1) {
                    cand.rem_arc(u, v); ch = true;
                } else if (!(((cand.out_mask[u] | cand.in_mask[u]) >> v) & 1) && __builtin_popcountll(cand.in_mask[v]) < 3) {
                    cand.add_arc(u, v); ch = true;
                }
                if (!ch || !is_weakly_connected(cand)) continue;
                enum_qks(cand, qks);
                int nxt = count_2disj_cov(cand, qks);
                if (nxt <= cur || (rng() % 20 == 0)) {
                    D = cand; cur = nxt;
                    if (!is_2acyclic(D)) not2a_found++;
                    if (cur < min_cnt) {
                        min_cnt = cur;
                        if (min_cnt == 0) {
                            cout << "  FOUND 0 2-disj-N+cov at n=" << n << " (2acyc=" << is_2acyclic(D)
                                 << ", |QKs|=" << qks.size() << ")\n";
                        }
                    }
                }
            }
        }
        cout << "n=" << n << ": min_2disj_cov=" << min_cnt << ", not2a_hits=" << not2a_found << "\n";
    }
    return 0;
}
