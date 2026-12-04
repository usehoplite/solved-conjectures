#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[24], in[24];
    int col[24];
    uint32_t full;
    Digraph(int n_ = 0) : n(n_), full((1u << n_) - 1u) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
        memset(col, 0, sizeof(col));
    }
    inline void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    inline bool source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    inline uint32_t closed_out(uint32_t S) const {
        uint32_t r = S, m = S;
        while (m) { int v = __builtin_ctz(m); r |= out[v]; m &= m - 1; }
        return r;
    }
    void enum_qks(vector<uint32_t>& qks, int cap = 20000) const {
        qks.clear();
        auto dfs = [&](auto&& self, int idx, uint32_t cur, uint32_t forbid) -> void {
            if ((int)qks.size() >= cap) return;
            if (idx == n) {
                uint32_t n1 = closed_out(cur);
                uint32_t n2 = closed_out(n1);
                if (n2 == full) qks.push_back(cur);
                return;
            }
            self(self, idx + 1, cur, forbid);
            if (!((forbid >> idx) & 1u))
                self(self, idx + 1, cur | (1u << idx), forbid | out[idx] | in[idx] | (1u << idx));
        };
        dfs(dfs, 0, 0, 0);
    }
};

// Check if H^+ has two disjoint QKs:
// Equivalent to: exists Q1, Q2 in Q(H) with (Q1 & Q2) == 0 and (N^+[Q1] | N^+[Q2]) == full!
// Return (good_pairs, min_uncovered_over_disj_pairs)
pair<int, int> check_hplus(const Digraph& H) {
    vector<uint32_t> qks;
    H.enum_qks(qks, 10000);
    if (qks.empty() || (int)qks.size() >= 10000) return {999999, 0};
    int m = (int)qks.size();
    vector<uint32_t> cov(m);
    for (int i = 0; i < m; i++) cov[i] = H.closed_out(qks[i]);
    int good = 0, min_uncov = 99;
    for (int i = 0; i < m; i++) {
        for (int j = i + 1; j < m; j++) {
            if ((qks[i] & qks[j]) == 0) {
                uint32_t uncov = H.full & ~(cov[i] | cov[j]);
                int cnt = __builtin_popcount(uncov);
                if (cnt < min_uncov) min_uncov = cnt;
                if (cnt == 0) good++;
            }
        }
    }
    return {good, min_uncov};
}

int main() {
    mt19937 rng(20261204);
    for (int k : {3, 4, 5, 6}) {
        for (int n : {7, 8, 9, 10, 11, 12}) {
            if (n < k) continue;
            bool found = false;
            int min_good = 1e9;
            for (int trial = 0; trial < 40 && !found; trial++) {
                Digraph H(n);
                for (int i = 0; i < n; i++) H.col[i] = (i < k ? i : rng() % k);
                for (int u = 0; u < n; u++)
                    for (int v = u + 1; v < n; v++) {
                        if (H.col[u] == H.col[v]) continue;
                        int r = rng() % 3;
                        if (r == 0) H.add_arc(u, v);
                        else if (r == 1) H.add_arc(v, u);
                    }
                for (int v = 0; v < n; v++) if (H.in[v] == 0) {
                    int u = rng() % n; while (H.col[u] == H.col[v]) u = rng() % n;
                    H.add_arc(u, v);
                }
                auto eval = [&](const Digraph& G) -> double {
                    if (!G.source_free()) return 1e9;
                    auto [good, min_u] = check_hplus(G);
                    if (good == 0) return -1000.0 * max(1, min_u);
                    return (double)good;
                };
                double cur = eval(H);
                for (int s = 0; s < 1000; s++) {
                    if (cur < 0) {
                        found = true;
                        cout << "!!! COUNTEREXAMPLE H^+ TO TWO DISJOINT QKs !!! chi<=" << k
                             << " |V(H)|=" << n << " |V(H^+)|=" << 2*n << " score=" << cur << "\n";
                        cout << "Colors:";
                        for (int i = 0; i < n; i++) cout << " " << H.col[i];
                        cout << "\nArcs:";
                        for (int u = 0; u < n; u++)
                            for (int v = 0; v < n; v++)
                                if ((H.out[u] >> v) & 1u) cout << " (" << u << "," << v << ")";
                        cout << "\n" << flush;
                        break;
                    }
                    Digraph cand = H;
                    int u = rng() % n, v = rng() % n;
                    if (u == v || cand.col[u] == cand.col[v]) continue;
                    int op = rng() % 3;
                    cand.out[u] &= ~(1u << v); cand.in[v] &= ~(1u << u);
                    cand.out[v] &= ~(1u << u); cand.in[u] &= ~(1u << v);
                    if (op == 0) cand.add_arc(u, v);
                    else if (op == 1) cand.add_arc(v, u);
                    double ns = eval(cand);
                    if (ns < 1e8) {
                        double temp = 2.0 * (1.0 - (double)s / 1000.0) + 0.05;
                        if (ns <= cur || exp((cur - ns) / temp) > (double)rng() / rng.max()) {
                            H = cand; cur = ns;
                        }
                    }
                }
                if (cur >= 0 && (int)cur < min_good) min_good = (int)cur;
            }
            if (!found) cout << "chi<=" << k << " |V(H)|=" << n << " no CE (min_good_pairs=" << min_good << ")\n" << flush;
            else break; // found for this k!
        }
    }
    return 0;
}
