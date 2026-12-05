#include <bits/stdc++.h>
using namespace std;

inline int N1_closed(const int* adj, int mask) {
    int res = mask, m = mask;
    while (m) {
        int lsb = m & -m;
        res |= adj[__builtin_ctz(lsb)];
        m ^= lsb;
    }
    return res;
}

inline bool is_indep(const int* adj, int mask) {
    int m = mask;
    while (m) {
        int lsb = m & -m;
        if (adj[__builtin_ctz(lsb)] & mask) return false;
        m ^= lsb;
    }
    return true;
}

inline bool is_dag(const int* adj, int mask) {
    int rem = mask;
    while (rem) {
        int found = 0;
        int m = rem;
        while (m) {
            int lsb = m & -m;
            int u = __builtin_ctz(lsb);
            if ((adj[u] & rem) == 0) found |= lsb;
            m ^= lsb;
        }
        if (!found) return false;
        rem ^= found;
    }
    return true;
}

int main() {
    pair<int,int> pairs[15];
    int idx = 0;
    for (int u = 0; u < 6; ++u)
        for (int v = u + 1; v < 6; ++v)
            pairs[idx++] = {u, v};

    int trits[15] = {0};
    int adj[6] = {0};
    int isets[64], bad1[64];
    long long total = 14348907LL;
    int count = 0;

    for (long long g = 0; g < total; ++g) {
        bool ok_deg = true;
        for (int u = 0; u < 6; ++u) if (adj[u] == 0) { ok_deg = false; break; }
        if (ok_deg) {
            int n_is = 0;
            for (int m = 1; m < 64; ++m) if (is_indep(adj, m)) isets[n_is++] = m;
            uint64_t bad_seen = 0;
            bool trivial_kill = false;
            for (int i = 0; i < n_is; ++i) {
                int S1 = isets[i];
                int B1 = N1_closed(adj, S1) & ~S1;
                int H1 = 63 ^ (S1 | B1);
                if (is_dag(adj, H1)) {
                    if (B1 == 0) { trivial_kill = true; break; }
                    bad_seen |= (1ULL << B1);
                } else {
                    for (int j = 0; j < n_is; ++j) {
                        int S2 = isets[j];
                        if ((S2 & H1) != S2) continue;
                        int B2 = (N1_closed(adj, S2) & H1) & ~S2;
                        int H2 = H1 ^ (S2 | B2);
                        if (is_dag(adj, H2)) {
                            int B = B1 | B2;
                            if (B == 0) { trivial_kill = true; break; }
                            bad_seen |= (1ULL << B);
                        }
                    }
                    if (trivial_kill) break;
                }
            }
            if (!trivial_kill) {
                int nb = 0;
                uint64_t bm = bad_seen;
                while (bm) { bad1[nb++] = __builtin_ctzll(bm); bm &= bm - 1; }
                for (int i = 0; i < nb && !trivial_kill; ++i)
                    for (int j = i + 1; j < nb; ++j)
                        if ((bad1[i] & bad1[j]) == 0) { trivial_kill = true; break; }
            }
            if (!trivial_kill) {
                count++;
                cout << adj[0] << " " << adj[1] << " " << adj[2] << " " << adj[3] << " " << adj[4] << " " << adj[5] << "\n";
            }
        }
        int pos = 0;
        while (pos < 15) {
            int u = pairs[pos].first, v = pairs[pos].second;
            if (trits[pos] == 0) { trits[pos] = 1; adj[u] |= (1 << v); break; }
            else if (trits[pos] == 1) { trits[pos] = 2; adj[u] &= ~(1 << v); adj[v] |= (1 << u); break; }
            else { trits[pos] = 0; adj[v] &= ~(1 << u); pos++; }
        }
    }
    cerr << "Dumped " << count << " candidates.\n";
    return 0;
}
