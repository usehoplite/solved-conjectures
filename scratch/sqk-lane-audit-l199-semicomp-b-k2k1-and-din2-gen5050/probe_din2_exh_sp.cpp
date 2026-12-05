#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[20];
    uint32_t in[20];
    uint32_t undir[20];
};

bool is_sc(const Digraph &D) {
    int n = D.n;
    uint32_t vis = 1, q = 1;
    while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = D.out[u] & ~vis; vis |= nxt; q |= nxt; }
    if (vis != ((1u << n) - 1)) return false;
    vis = 1; q = 1;
    while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = D.in[u] & ~vis; vis |= nxt; q |= nxt; }
    return vis == ((1u << n) - 1);
}

bool check_strong_p(const Digraph &D) {
    int n = D.n;
    uint32_t full = (1u << n) - 1;
    vector<pair<uint32_t, uint32_t>> qks;
    function<void(int, uint32_t, uint32_t)> gen = [&](int idx, uint32_t cur, uint32_t forbid) {
        if (cur) {
            uint32_t Np = cur, m = cur;
            while (m) { int u = __builtin_ctz(m); m &= m - 1; Np |= D.out[u]; }
            uint32_t r2 = Np; m = Np & ~cur;
            while (m) { int u = __builtin_ctz(m); m &= m - 1; r2 |= D.out[u]; }
            if (r2 == full) qks.push_back({cur, Np});
        }
        for (int v = idx; v < n; ++v) {
            if ((forbid >> v) & 1) continue;
            gen(v + 1, cur | (1u << v), forbid | (1u << v) | D.undir[v]);
        }
    };
    gen(0, 0, 0);
    int m = qks.size();
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j)
            if ((qks[i].first & qks[j].first) == 0 && (qks[i].second | qks[j].second) == full)
                return true;
    return false;
}

int main() {
    for (int n = 3; n <= 5; ++n) {
        vector<vector<uint32_t>> choices(n);
        for (int v = 0; v < n; ++v) {
            for (int u = 0; u < n; ++u) if (u != v) choices[v].push_back(1u << u);
            for (int u = 0; u < n; ++u) if (u != v)
                for (int w = u + 1; w < n; ++w) if (w != v)
                    choices[v].push_back((1u << u) | (1u << w));
        }
        long long total_sc = 0, sp_esc = 0;
        Digraph D; D.n = n;
        function<void(int)> dfs = [&](int v) {
            if (v == n) {
                for (int i = 0; i < n; ++i) D.out[i] = D.undir[i] = 0;
                for (int i = 0; i < n; ++i) {
                    uint32_t m = D.in[i];
                    while (m) {
                        int u = __builtin_ctz(m); m &= m - 1;
                        D.out[u] |= (1u << i);
                        D.undir[u] |= (1u << i);
                        D.undir[i] |= (1u << u);
                    }
                }
                if (!is_sc(D)) return;
                total_sc++;
                if (!check_strong_p(D)) sp_esc++;
                return;
            }
            for (uint32_t mask : choices[v]) { D.in[v] = mask; dfs(v + 1); }
        };
        dfs(0);
        cout << "EXHAUSTIVE n=" << n << " Delta^-<=2 SC: total=" << total_sc << " StrongP_esc=" << sp_esc << "\n";
    }
    return 0;
}
