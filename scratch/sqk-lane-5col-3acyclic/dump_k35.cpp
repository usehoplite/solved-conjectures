#include <bits/stdc++.h>
using namespace std;

int max_c3_free_size(int n, const uint32_t out[32]) {
    uint32_t in[32] = {0};
    for (int u = 0; u < n; u++)
        for (int v = 0; v < n; v++)
            if ((out[u] >> v) & 1u) in[v] |= (1u << u);
    int best = 0;
    auto dfs = [&](auto&& self, int idx, uint32_t cur, int sz) -> void {
        if (sz + (n - idx) <= best) return;
        if (idx == n) { best = sz; return; }
        uint32_t ov = out[idx] & cur, iv = in[idx] & cur;
        bool bad = false;
        for (uint32_t m = ov; m; m &= m - 1) {
            if (out[__builtin_ctz(m)] & iv) { bad = true; break; }
        }
        if (!bad) self(self, idx + 1, cur | (1u << idx), sz + 1);
        self(self, idx + 1, cur, sz);
    };
    dfs(dfs, 0, 0, 0);
    return best;
}

int main() {
    mt19937 rng(1337);
    int n = 15;
    for (int t = 0; t < 200; t++) {
        uint32_t out[32] = {0};
        for (int u = 0; u < n; u++)
            for (int v = u + 1; v < n; v++) {
                if (u % 5 == v % 5) continue;
                if (rng() % 2) out[u] |= (1u << v);
                else out[v] |= (1u << u);
            }
        int sz = max_c3_free_size(n, out);
        if (sz <= 7) {
            cout << "max_c3_free=" << sz << "\n[";
            bool first = true;
            for (int u = 0; u < n; u++)
                for (int v = 0; v < n; v++)
                    if ((out[u] >> v) & 1u) {
                        if (!first) cout << ",";
                        first = false;
                        cout << "(" << u << "," << v << ")";
                    }
            cout << "]\n";
            break;
        }
    }
    return 0;
}
