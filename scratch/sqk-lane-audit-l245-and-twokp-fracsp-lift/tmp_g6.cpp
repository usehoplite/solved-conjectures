#include <bits/stdc++.h>
using namespace std;

bool is_acyclic(int sub, const int adj[6]) {
    int rem = sub;
    while (rem) {
        int found = 0;
        for (int v = 0; v < 6; ++v) {
            if (!(rem & (1 << v))) continue;
            bool has_in = false;
            for (int u = 0; u < 6; ++u) {
                if ((rem & (1 << u)) && (adj[u] & (1 << v))) { has_in = true; break; }
            }
            if (!has_in) { rem ^= (1 << v); found = 1; break; }
        }
        if (!found) return false;
    }
    return true;
}

bool is_2dicol(const int adj[6]) {
    for (int m = 1; m < 63; ++m) {
        if (is_acyclic(m, adj) && is_acyclic(63 ^ m, adj)) return true;
    }
    return false;
}

int count_sp(const int adj[6], int &sp_q1, int &sp_q2) {
    int qk[64], n1[64], nqk = 0;
    for (int m = 1; m < 64; ++m) {
        bool ind = true;
        int d1 = m;
        for (int u = 0; u < 6; ++u) if (m & (1 << u)) {
            if (adj[u] & m) { ind = false; break; }
            d1 |= adj[u];
        }
        if (!ind) continue;
        int d2 = d1;
        for (int u = 0; u < 6; ++u) if (d1 & (1 << u)) d2 |= adj[u];
        if (d2 == 63) {
            qk[nqk] = m;
            n1[nqk] = d1;
            nqk++;
        }
    }
    int cnt = 0;
    for (int i = 0; i < nqk; ++i) {
        for (int j = i + 1; j < nqk; ++j) {
            if ((qk[i] & qk[j]) == 0 && (n1[i] | n1[j]) == 63) {
                cnt++;
                sp_q1 = qk[i]; sp_q2 = qk[j];
                if (cnt > 1) return cnt;
            }
        }
    }
    return cnt;
}

int main() {
    // Random + structured search for oriented 6-vertex digraphs with unique SP pair
    mt19937 rng(42);
    int found_any = 0, found_iso = 0;
    int adj[6];
    for (int tr = 0; tr < 500000; ++tr) {
        memset(adj, 0, sizeof(adj));
        int p = 25 + (tr % 50);
        for (int u = 0; u < 6; ++u) {
            for (int v = u + 1; v < 6; ++v) {
                int r = rng() % 100;
                if (r < p) adj[u] |= (1 << v);
                else if (r < 2 * p) adj[v] |= (1 << u);
            }
        }
        int inmask = adj[0] | adj[1] | adj[2] | adj[3] | adj[4] | adj[5];
        if (inmask != 63) continue;
        int q1, q2;
        if (count_sp(adj, q1, q2) == 1) {
            if (!is_2dicol(adj)) continue;
            found_any++;
            int n1 = q1, n2 = q2;
            for (int u = 0; u < 6; ++u) {
                if (q1 & (1 << u)) n1 |= adj[u];
                if (q2 & (1 << u)) n2 |= adj[u];
            }
            int q1_iso = q1 & ~n2;
            int q2_iso = q2 & ~n1;
            int d1_iso = (n1 & ~q1) & ~n2;
            int d2_iso = (n2 & ~q2) & ~n1;
            if (found_any <= 5) {
                cout << "UNIQUE SP #" << found_any << " q1=" << q1 << " q2=" << q2
                     << " iso=(q1:" << q1_iso << ",q2:" << q2_iso << ",d1:" << d1_iso << ",d2:" << d2_iso << ") arcs:";
                for (int u = 0; u < 6; ++u)
                    for (int v = 0; v < 6; ++v)
                        if (adj[u] & (1 << v)) cout << " " << u << "->" << v;
                cout << endl;
            }
            if (q1_iso && q2_iso && d1_iso && d2_iso) {
                found_iso++;
                if (found_iso <= 3) {
                    cout << ">>> FULL ISO #" << found_iso << " q1=" << q1 << " q2=" << q2 << " arcs:";
                    for (int u = 0; u < 6; ++u)
                        for (int v = 0; v < 6; ++v)
                            if (adj[u] & (1 << v)) cout << " " << u << "->" << v;
                    cout << endl;
                }
            }
        }
    }
    cout << "found_any=" << found_any << " found_iso=" << found_iso << endl;
    return 0;
}
