#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[20], in[20], undir[20];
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

vector<pair<uint32_t, uint32_t>> get_qks(const Digraph &D) {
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
    return qks;
}

int main() {
    mt19937 rng(2026);
    for (int n = 6; n <= 11; ++n) {
        int trials = (n <= 8 ? 3000 : (n <= 9 ? 1500 : 400));
        int sp_esc = 0, maxis_fail = 0, maxnp_fail = 0;
        uint32_t full = (1u << n) - 1;
        for (int t = 0; t < trials; ++t) {
            Digraph D; D.n = n;
            for (int v = 0; v < n; ++v) {
                int d = (t % 2 == 0) ? 2 : (1 + rng() % 2);
                vector<int> c;
                for (int u = 0; u < n; ++u) if (u != v) c.push_back(u);
                shuffle(c.begin(), c.end(), rng);
                D.in[v] = 0;
                for (int k = 0; k < d; ++k) D.in[v] |= (1u << c[k]);
            }
            rebuild(D);
            auto qks = get_qks(D);
            int m = qks.size();
            int maxNp = 0;
            bool any_sp = false;
            vector<bool> hp(m, false);
            for (int i = 0; i < m; ++i) {
                maxNp = max(maxNp, __builtin_popcount(qks[i].second));
                for (int j = 0; j < m; ++j)
                    if ((qks[i].first & qks[j].first) == 0 && (qks[i].second | qks[j].second) == full) {
                        hp[i] = true; any_sp = true; break;
                    }
            }
            if (!any_sp) sp_esc++;
            bool fMaxIS = false, fMaxNp = false;
            for (int i = 0; i < m; ++i) {
                if (!hp[i]) {
                    uint32_t Nund = qks[i].first, mm = qks[i].first;
                    while (mm) { int u = __builtin_ctz(mm); mm &= mm - 1; Nund |= D.undir[u]; }
                    if (Nund == full) fMaxIS = true;
                    if (__builtin_popcount(qks[i].second) == maxNp) fMaxNp = true;
                }
            }
            if (fMaxIS) maxis_fail++;
            if (fMaxNp) maxnp_fail++;
        }
        cout << "n=" << n << " trials=" << trials
             << " StrongP_esc=" << sp_esc
             << " MaxIS_QK_fail=" << maxis_fail
             << " MaxNp_QK_fail=" << maxnp_fail << "\n";
    }
    return 0;
}
