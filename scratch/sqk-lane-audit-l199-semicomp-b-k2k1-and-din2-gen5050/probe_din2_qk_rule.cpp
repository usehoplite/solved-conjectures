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
    // Test on exhaustive n=5 ALL SF Delta^-<=2:
    // Does EVERY maximum-|N+[Q]| QK have a partner?
    // Does EVERY maximum-|Q| QK have a partner?
    // Does EVERY inclusion-maximal N+[Q] QK have a partner?
    // Does EVERY minimum-|Q| QK have a partner?
    // Does EVERY inclusion-maximal IS that is a QK have a partner?
    int n = 5;
    uint32_t full = (1u << n) - 1;
    vector<vector<uint32_t>> choices(n);
    for (int v = 0; v < n; ++v) {
        for (int u = 0; u < n; ++u) if (u != v) choices[v].push_back(1u << u);
        for (int u = 0; u < n; ++u) if (u != v)
            for (int w = u + 1; w < n; ++w) if (w != v)
                choices[v].push_back((1u << u) | (1u << w));
    }
    long long maxNp_fail = 0, maxQ_fail = 0, minQ_fail = 0, maxIS_fail = 0;
    bool printed_ex = false;
    Digraph D; D.n = n;
    function<void(int)> dfs = [&](int v) {
        if (v == n) {
            rebuild(D);
            auto qks = get_qks(D);
            int m = qks.size();
            vector<bool> hp(m, false);
            int maxNp = 0, maxQ = 0, minQ = n + 1;
            for (int i = 0; i < m; ++i) {
                maxNp = max(maxNp, __builtin_popcount(qks[i].second));
                maxQ = max(maxQ, __builtin_popcount(qks[i].first));
                minQ = min(minQ, __builtin_popcount(qks[i].first));
                for (int j = 0; j < m; ++j)
                    if ((qks[i].first & qks[j].first) == 0 && (qks[i].second | qks[j].second) == full) {
                        hp[i] = true; break;
                    }
            }
            bool fMaxNp = false, fMaxQ = false, fMinQ = false, fMaxIS = false;
            for (int i = 0; i < m; ++i) {
                if (!hp[i]) {
                    if (__builtin_popcount(qks[i].second) == maxNp) fMaxNp = true;
                    if (__builtin_popcount(qks[i].first) == maxQ) fMaxQ = true;
                    if (__builtin_popcount(qks[i].first) == minQ) fMinQ = true;
                    // Check if qks[i].first is an inclusion-maximal independent set of D
                    uint32_t Nund = qks[i].first, mm = qks[i].first;
                    while (mm) { int u = __builtin_ctz(mm); mm &= mm - 1; Nund |= D.undir[u]; }
                    if (Nund == full) fMaxIS = true;
                    if (!printed_ex) {
                        printed_ex = true;
                        cout << "Example n=5 QK without Strong P partner: Q=" << bitset<5>(qks[i].first)
                             << " N+[Q]=" << bitset<5>(qks[i].second) << "\n  arcs: ";
                        for (int a = 0; a < n; ++a)
                            for (int b = 0; b < n; ++b)
                                if ((D.out[a] >> b) & 1) cout << "(" << a << "," << b << ") ";
                        cout << "\n";
                    }
                }
            }
            if (fMaxNp) maxNp_fail++;
            if (fMaxQ) maxQ_fail++;
            if (fMinQ) minQ_fail++;
            if (fMaxIS) maxIS_fail++;
            return;
        }
        for (uint32_t mask : choices[v]) { D.in[v] = mask; dfs(v + 1); }
    };
    dfs(0);
    cout << "n=5 exhaustive (100,000 SF Delta^-<=2):\n";
    cout << "  max |N+[Q]| QK without partner: " << maxNp_fail << "\n";
    cout << "  max |Q| QK without partner:     " << maxQ_fail << "\n";
    cout << "  min |Q| QK without partner:     " << minQ_fail << "\n";
    cout << "  maximal-IS QK without partner:  " << maxIS_fail << "\n";
    return 0;
}
