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
    bool is_source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    vector<uint32_t> all_qks() const {
        vector<uint32_t> res;
        uint32_t full = (1u << n) - 1u;
        function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t mask, uint32_t avail) {
            uint32_t dom1 = mask;
            for (int i = 0; i < n; i++) if (mask & (1u << i)) dom1 |= out[i];
            uint32_t dom2 = dom1;
            for (int i = 0; i < n; i++) if (dom1 & (1u << i)) dom2 |= out[i];
            if (dom2 == full) {
                res.push_back(mask);
            }
            for (int i = idx; i < n; i++) {
                if (avail & (1u << i)) {
                    dfs(i + 1, mask | (1u << i), avail & ~adj[i] & ~(1u << i));
                }
            }
        };
        dfs(0, 0, full);
        return res;
    }
};

int main() {
    mt19937 rng(42);
    int fails_p1c = 0, tested_p1c = 0;
    int fails_p1c_strict = 0;
    for (int n = 4; n <= 14; n++) {
        for (int trial = 0; trial < 2000; trial++) {
            vector<int> col(n);
            for (int i = 0; i < n; i++) col[i] = rng() % 4;
            Digraph D(n);
            double p = (rng() % 3 == 0) ? 0.25 : ((rng() % 2 == 0) ? 0.45 : 0.7);
            for (int i = 0; i < n; i++) {
                for (int j = 0; j < n; j++) {
                    if (col[i] != col[j] && (rng() % 1000) < p * 1000) {
                        D.add_arc(i, j);
                    }
                }
            }
            if (!D.is_source_free()) continue;
            tested_p1c++;
            auto qks = D.all_qks();
            int lim = (n + 1) / 2;
            int lim_strict = n / 2;
            for (int u = 0; u < n; u++) {
                bool ok = false, ok_strict = false;
                for (uint32_t q : qks) {
                    int sz = __builtin_popcount(q);
                    if (sz <= lim) {
                        if ((q & (1u << u)) || (q & D.in[u])) {
                            ok = true;
                            if (sz <= lim_strict) ok_strict = true;
                        }
                    }
                }
                if (!ok) {
                    fails_p1c++;
                    if (fails_p1c <= 3) {
                        cout << "FAIL Prescribed-1-Cover SQK (<= (n+1)/2): n=" << n << " u=" << u << "\n";
                    }
                }
                if (!ok_strict) {
                    fails_p1c_strict++;
                    if (fails_p1c_strict <= 3) {
                        cout << "FAIL Strict Prescribed-1-Cover SQK (<= n/2): n=" << n << " u=" << u << "\n";
                    }
                }
            }
        }
    }
    cout << "Tested 4-col sf digraphs: " << tested_p1c
         << ", fails (|Q|<=(n+1)/2): " << fails_p1c
         << ", fails (|Q|<=n/2): " << fails_p1c_strict << "\n";

    int found_all_type0 = 0;
    for (int m = 3; m <= 12; m++) {
        for (int trial = 0; trial < 3000; trial++) {
            Digraph H(m);
            double p = 0.25 + 0.5 * (rng() % 100) / 100.0;
            for (int i = 0; i < m; i++)
                for (int j = 0; j < m; j++)
                    if (i != j && (rng() % 1000) < p * 1000) H.add_arc(i, j);
            if (!H.is_source_free()) continue;
            auto qks = H.all_qks();
            int lim = m / 2;
            for (int v = 0; v < m; v++) {
                bool any_small = false, all_in_v = true;
                for (uint32_t q : qks) {
                    if (__builtin_popcount(q) <= lim) {
                        any_small = true;
                        if (!(q & (1u << v))) { all_in_v = false; break; }
                    }
                }
                if (any_small && all_in_v) {
                    found_all_type0++;
                    if (found_all_type0 <= 5) {
                        cout << "FOUND all-small-QKs-contain-v: m=" << m << " v=" << v
                             << " d-=" << __builtin_popcount(H.in[v])
                             << " d+=" << __builtin_popcount(H.out[v]) << "\n";
                    }
                    break;
                }
            }
        }
    }
    cout << "Total all-small-QKs-contain-v found: " << found_all_type0 << "\n";
    return 0;
}
