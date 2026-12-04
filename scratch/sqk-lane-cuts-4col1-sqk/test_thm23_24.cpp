#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in, adj;
    Digraph(int n=0) : n(n), out(n,0), in(n,0), adj(n,0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
        adj[u] |= (1u << v);
        adj[v] |= (1u << u);
    }
    uint32_t sources_sub(uint32_t sub) const {
        uint32_t s = 0, m = sub;
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            if ((in[v] & sub) == 0) s |= (1u << v);
        }
        return s;
    }
    uint32_t nplus_closed(uint32_t S) const {
        uint32_t res = S, m = S;
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            res |= out[v];
        }
        return res;
    }
    bool check_2dom_sub(uint32_t Q, uint32_t sub, uint32_t target) const {
        if (Q & ~sub) return false;
        uint32_t dom1 = Q;
        for (int i = 0; i < n; i++) if (Q & (1u << i)) {
            if (adj[i] & Q) return false;
            dom1 |= (out[i] & sub);
        }
        uint32_t dom2 = dom1;
        for (int i = 0; i < n; i++) if (dom1 & (1u << i)) dom2 |= (out[i] & sub);
        return (dom2 & target) == target;
    }
    // Find exact min-weight QK of source-free sub (for n<=16)
    uint32_t min_weight_qk_sub(uint32_t sub, const vector<int64_t>& w, int64_t& best_w) const {
        best_w = (1LL << 60);
        uint32_t best_q = 0;
        function<void(int, uint32_t, uint32_t, int64_t)> dfs = [&](int idx, uint32_t mask, uint32_t avail, int64_t cw) {
            if (cw >= best_w) return;
            uint32_t dom1 = mask;
            for (int i = 0; i < n; i++) if (mask & (1u << i)) dom1 |= (out[i] & sub);
            uint32_t dom2 = dom1;
            for (int i = 0; i < n; i++) if (dom1 & (1u << i)) dom2 |= (out[i] & sub);
            if ((dom2 & sub) == sub) {
                best_w = cw;
                best_q = mask;
                return;
            }
            for (int i = idx; i < n; i++) {
                if (avail & (1u << i))
                    dfs(i + 1, mask | (1u << i), avail & ~adj[i] & ~(1u << i), cw + w[i]);
            }
        };
        dfs(0, 0, sub, 0);
        return best_q;
    }
    // Constructive Theorem 2.4 (Weighted Covered-Source Completion)
    uint32_t weighted_csc(uint32_t sub, const vector<int64_t>& w) const {
        if (sub == 0) return 0;
        uint32_t srcs = sources_sub(sub);
        if (srcs == 0) {
            int64_t bw;
            return min_weight_qk_sub(sub, w, bw);
        }
        int s = __builtin_ctz(srcs);
        uint32_t ns = out[s] & sub;
        int64_t w_ns = 0;
        for (uint32_t m = ns; m; m &= m - 1) w_ns += w[__builtin_ctz(m)];
        if (w[s] <= w_ns) {
            uint32_t rem = sub & ~(1u << s) & ~ns;
            uint32_t qp = weighted_csc(rem, w);
            return (1u << s) | qp;
        } else {
            uint32_t sub_no_s = sub & ~(1u << s);
            uint32_t T = sources_sub(sub_no_s) & ~srcs;
            uint32_t nT = T;
            for (uint32_t m = T; m; m &= m - 1) nT |= (out[__builtin_ctz(m)] & sub_no_s);
            uint32_t rem = sub_no_s & ~nT;
            uint32_t qpp = weighted_csc(rem, w);
            return T | qpp;
        }
    }
};

int main() {
    mt19937 rng(2026);

    cout << "=== BENCHMARK: Theorem 2.3 (|Src(D - N^+[r])| <= d^+(r)) on 4-col + 1v ===\n";
    for (double p : {0.15, 0.25, 0.40, 0.55, 0.70}) {
        int sf = 0, closed_23 = 0, closed_21 = 0;
        for (int trial = 0; trial < 2000; trial++) {
            int n = 15;
            vector<int> col(n, -1);
            for (int i = 1; i < n; i++) col[i] = (i - 1) % 4;
            Digraph D(n);
            bool allow_dig = (trial % 2 == 0);
            for (int i = 0; i < n; i++)
                for (int j = 0; j < n; j++) {
                    if (i == j) continue;
                    if (i > 0 && j > 0 && col[i] == col[j]) continue;
                    if (!allow_dig && (D.out[j] & (1u << i))) continue;
                    if ((rng() % 1000) < p * 1000) D.add_arc(i, j);
                }
            uint32_t full = (1u << n) - 1u;
            if (D.sources_sub(full) != 0) continue;
            sf++;
            uint32_t Yp = full & ~D.nplus_closed(1u);
            int k = __builtin_popcount(D.sources_sub(Yp));
            int d = __builtin_popcount(D.out[0]);
            if (k == 0) closed_21++;
            if (k <= d) closed_23++;
        }
        cout << "  p=" << p << " (n=15): sf=" << sf
             << ", Thm2.1 (k=0)=" << closed_21 << " (" << (100.0 * closed_21 / max(1, sf)) << "%)"
             << ", Thm2.3 (k<=d)=" << closed_23 << " (" << (100.0 * closed_23 / max(1, sf)) << "%)\n";
    }

    cout << "\n=== CONSTRUCTIVE TEST: Theorem 2.4 (Weighted Covered-Source Completion on 2-KP) ===\n";
    int tested = 0, passed = 0;
    for (int n = 2; n <= 12; n++) {
        for (int trial = 0; trial < 500; trial++) {
            vector<int> col(n);
            for (int i = 0; i < n; i++) col[i] = rng() % 4;
            Digraph R(n);
            double p = 0.1 + 0.6 * (rng() % 100) / 100.0;
            for (int i = 0; i < n; i++)
                for (int j = 0; j < n; j++)
                    if (col[i] != col[j] && (rng() % 1000) < p * 1000) R.add_arc(i, j);
            vector<int64_t> w(n);
            int64_t tot = 0;
            for (int i = 0; i < n; i++) {
                int r = rng() % 4;
                w[i] = (r == 0) ? 0 : ((r == 1) ? 1 : (rng() % 100));
                tot += w[i];
            }
            uint32_t full = (1u << n) - 1u;
            uint32_t Q = R.weighted_csc(full, w);
            uint32_t srcs = R.sources_sub(full);
            int64_t wQ = 0;
            for (int i = 0; i < n; i++) if (Q & (1u << i)) wQ += w[i];
            bool ok = R.check_2dom_sub(Q, full, full & ~srcs) && (2 * wQ <= tot);
            tested++;
            if (ok) passed++;
            else {
                cout << "FAIL Thm 2.4! n=" << n << " wQ=" << wQ << " tot=" << tot << "\n";
                return 1;
            }
        }
    }
    cout << "Theorem 2.4 constructive check: " << passed << "/" << tested << " PASSED (0 fails)!\n";
    return 0;
}
