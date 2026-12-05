#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[20];
    uint32_t in[20];
    uint32_t undir[20];
};

void rebuild(Digraph &D) {
    int n = D.n;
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
    // 1. De Bruijn B(2, 3) (n=8, loopless: drop loops 0->0, 7->7 -> Delta^-<=2)
    {
        Digraph D; D.n = 8;
        for (int i = 0; i < 8; ++i) D.in[i] = 0;
        for (int u = 0; u < 8; ++u) {
            for (int b = 0; b < 2; ++b) {
                int v = ((u << 1) | b) & 7;
                if (u != v) D.in[v] |= (1u << u);
            }
        }
        rebuild(D);
        cout << "De Bruijn B(2,3) (n=8): StrongP=" << check_strong_p(D) << "\n";
    }
    // 2. Kautz K(2, 2) (n=6) and K(2, 3) (n=12): strings over {0,1,2} with no adjacent equal
    for (int k : {2, 3}) {
        vector<vector<int>> verts;
        function<void(vector<int>&)> genv = [&](vector<int> &cur) {
            if ((int)cur.size() == k) { verts.push_back(cur); return; }
            for (int c = 0; c < 3; ++c) {
                if (!cur.empty() && cur.back() == c) continue;
                cur.push_back(c); genv(cur); cur.pop_back();
            }
        };
        vector<int> tmp; genv(tmp);
        int n = verts.size();
        Digraph D; D.n = n;
        for (int i = 0; i < n; ++i) D.in[i] = 0;
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) {
                bool ok = true;
                for (int t = 0; t < k - 1; ++t) if (verts[i][t + 1] != verts[j][t]) ok = false;
                if (ok && i != j) D.in[j] |= (1u << i);
            }
        rebuild(D);
        cout << "Kautz K(2," << k << ") (n=" << n << "): StrongP=" << check_strong_p(D) << "\n";
    }
    // 3. De Bruijn B(2, 4) (n=16, loopless)
    {
        Digraph D; D.n = 16;
        for (int i = 0; i < 16; ++i) D.in[i] = 0;
        for (int u = 0; u < 16; ++u) {
            for (int b = 0; b < 2; ++b) {
                int v = ((u << 1) | b) & 15;
                if (u != v) D.in[v] |= (1u << u);
            }
        }
        rebuild(D);
        cout << "De Bruijn B(2,4) (n=16): StrongP=" << check_strong_p(D) << "\n";
    }
    return 0;
}
