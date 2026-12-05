#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[16];
    uint32_t in[16];
};

bool is_source_free(const Digraph& D) {
    for (int i = 0; i < D.n; i++) if (D.in[i] == 0) return false;
    return true;
}

bool has_kernel(const Digraph& D, int k) {
    uint32_t K = (1u << k) - 1;
    for (int i = 0; i < k; i++) if (D.out[i] & K) return false;
    uint32_t cov = K;
    for (int i = 0; i < k; i++) cov |= D.out[i];
    return cov == ((1u << D.n) - 1);
}

bool has_qk_disjoint_from_K(const Digraph& D, int k) {
    int n = D.n;
    uint32_t full = (1u << n) - 1;
    uint32_t npp[16];
    for (int u = 0; u < n; u++) {
        uint32_t s = (1u << u) | D.out[u];
        uint32_t m = D.out[u];
        while (m) { int w = __builtin_ctz(m); m &= m - 1; s |= D.out[w]; }
        npp[u] = s;
    }
    bool found = false;
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t forbid, uint32_t cov2) {
        if (found) return;
        if (cov2 == full) { found = true; return; }
        if (idx == n) return;
        uint32_t rem = cov2;
        for (int i = idx; i < n; i++) if (!(forbid & (1u << i))) rem |= npp[i];
        if (rem != full) return;
        for (int i = idx; i < n; i++) {
            if (!(forbid & (1u << i))) {
                dfs(i + 1, forbid | (1u << i) | D.out[i] | D.in[i], cov2 | npp[i]);
                if (found) return;
            }
        }
    };
    dfs(k, 0, 0);
    return found;
}

int main() {
    mt19937 rng(777);
    for (int k : {2, 3}) {
        int tested = 0, no_disj = 0;
        bool printed = false;
        for (int iter = 0; iter < 50000; iter++) {
            int n = k + 2 + (iter % 8); // n = k+2 .. k+9
            Digraph D; D.n = n;
            memset(D.out, 0, sizeof(D.out)); memset(D.in, 0, sizeof(D.in));
            auto add_e = [&](int u, int v) { D.out[u] |= (1u << v); D.in[v] |= (1u << u); };
            for (int v = k; v < n; v++) add_e(rng() % k, v);
            bool ok = true;
            for (int u = 0; u < k; u++) {
                vector<int> cands;
                for (int v = k; v < n; v++) if (!(D.out[u] & (1u << v))) cands.push_back(v);
                if (cands.empty()) { ok = false; break; }
                add_e(cands[rng() % cands.size()], u);
            }
            if (!ok) continue;
            double p1 = 0.1 + 0.6 * (rng() % 100) / 100.0;
            double p2 = 0.2 + 0.7 * (rng() % 100) / 100.0;
            for (int u = 0; u < k; u++) for (int v = k; v < n; v++) {
                if ((D.out[u] & (1u << v)) || (D.out[v] & (1u << u))) continue;
                if ((rng() % 1000) < p1 * 1000) { if (rng() & 1) add_e(u, v); else add_e(v, u); }
            }
            for (int u = k; u < n; u++) for (int v = u + 1; v < n; v++) {
                if ((rng() % 1000) < p2 * 1000) { if (rng() & 1) add_e(u, v); else add_e(v, u); }
            }
            if (!is_source_free(D) || !has_kernel(D, k)) continue;
            tested++;
            if (!has_qk_disjoint_from_K(D, k)) {
                no_disj++;
                if (!printed) {
                    printed = true;
                    cout << "k=" << k << " NO QK DISJOINT FROM K! n=" << n << " Edges: [";
                    bool first = true;
                    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (D.out[i] & (1u << j)) {
                        if (!first) cout << ", ";
                        cout << "(" << i << "," << j << ")";
                        first = false;
                    }
                    cout << "]\n";
                }
            }
        }
        cout << "k=" << k << ": tested=" << tested << " no_disj_from_K=" << no_disj << "\n";
    }
    return 0;
}
