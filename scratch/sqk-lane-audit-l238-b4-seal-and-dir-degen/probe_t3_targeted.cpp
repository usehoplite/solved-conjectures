#include <bits/stdc++.h>
using namespace std;

static inline bool is_sf(int n, const uint32_t adj[]) {
    uint32_t in_mask = 0;
    for (int u = 0; u < n; u++) in_mask |= adj[u];
    return in_mask == ((1u << n) - 1u);
}

static bool has_strong_p(int n, const uint32_t adj[]) {
    uint32_t full = (1u << n) - 1u;
    vector<pair<uint32_t, uint32_t>> qks;
    for (uint32_t mask = 1; mask <= full; mask++) {
        bool ind = true;
        uint32_t cov1 = mask;
        for (int u = 0; u < n; u++) {
            if ((mask >> u) & 1u) {
                if (adj[u] & mask) { ind = false; break; }
                cov1 |= adj[u];
            }
        }
        if (!ind) continue;
        uint32_t cov2 = cov1;
        for (int u = 0; u < n; u++) {
            if ((cov1 >> u) & 1u) cov2 |= adj[u];
        }
        if (cov2 == full) qks.push_back({mask, cov1});
    }
    int m = (int)qks.size();
    for (int i = 0; i < m; i++) {
        for (int j = i + 1; j < m; j++) {
            if ((qks[i].first & qks[j].first) == 0 &&
                (qks[i].second | qks[j].second) == full) {
                return true;
            }
        }
    }
    return false;
}

static void print_graph(const string& label, int n, const uint32_t adj[]) {
    cout << label << " (n=" << n << "): ";
    for (int u = 0; u < n; u++) {
        cout << u << "->[";
        bool first = true;
        for (int v = 0; v < n; v++) {
            if ((adj[u] >> v) & 1u) {
                if (!first) cout << ",";
                cout << v;
                first = false;
            }
        }
        cout << "] ";
    }
    cout << "\n";
}

static void test_base(const string& name, int nH, const uint32_t H[]) {
    cout << "=== Base " << name << " (nH=" << nH << ", SP=" << has_strong_p(nH, H) << ") ===\n";
    int dp1_nd = 0, dp1_d = 0, dm1_nd = 0, dm1_d = 0;
    bool p1 = false, p2 = false, p3 = false, p4 = false;
    int v = nH;
    // Exhaustive d+(v) = 1
    for (int w = 0; w < nH; w++) {
        for (uint32_t mask = 1; mask < (1u << nH); mask++) {
            uint32_t adj[16] = {};
            for (int u = 0; u < nH; u++) adj[u] = H[u];
            adj[v] = (1u << w);
            for (int u = 0; u < nH; u++) if ((mask >> u) & 1u) adj[u] |= (1u << v);
            bool dig = ((mask >> w) & 1u) != 0;
            if (!has_strong_p(nH + 1, adj)) {
                if (dig) { dp1_d++; if (!p2) { print_graph("  CE dp1_dig", nH + 1, adj); p2 = true; } }
                else { dp1_nd++; if (!p1) { print_graph("  CE dp1_nodig", nH + 1, adj); p1 = true; } }
            }
        }
    }
    // Exhaustive d-(v) = 1
    for (int u0 = 0; u0 < nH; u0++) {
        for (uint32_t mask = 0; mask < (1u << nH); mask++) {
            uint32_t adj[16] = {};
            for (int u = 0; u < nH; u++) adj[u] = H[u];
            adj[u0] |= (1u << v);
            adj[v] = mask;
            bool dig = ((mask >> u0) & 1u) != 0;
            if (!has_strong_p(nH + 1, adj)) {
                if (dig) { dm1_d++; if (!p4) { print_graph("  CE dm1_dig", nH + 1, adj); p4 = true; } }
                else { dm1_nd++; if (!p3) { print_graph("  CE dm1_nodig", nH + 1, adj); p3 = true; } }
            }
        }
    }
    cout << "  Counts: dp1_nodig=" << dp1_nd << " dp1_dig=" << dp1_d
         << " dm1_nodig=" << dm1_nd << " dm1_dig=" << dm1_d << "\n";
}

int main() {
    // Base 1: K3<-> minus one arc (0->2, 2 not->0)
    {
        uint32_t H[16] = {};
        H[0] = (1u<<1) | (1u<<2);
        H[1] = (1u<<0) | (1u<<2);
        H[2] = (1u<<1);
        test_base("K3<-> - (2->0)", 3, H);
    }
    // Base 2: C5<-> minus one arc
    {
        uint32_t H[16] = {};
        for (int i = 0; i < 5; i++) {
            H[i] |= (1u << ((i + 1) % 5));
            H[i] |= (1u << ((i + 4) % 5));
        }
        H[0] &= ~(1u << 4);
        test_base("C5<-> - (0->4)", 5, H);
    }
    // Base 3: Paley T7 minus one arc (0->1 removed)
    {
        uint32_t H[16] = {};
        int qr[3] = {1, 2, 4};
        for (int i = 0; i < 7; i++)
            for (int d : qr)
                H[i] |= (1u << ((i + d) % 7));
        H[0] &= ~(1u << 1);
        test_base("Paley T7 - (0->1)", 7, H);
    }
    // Base 4: T7 with 1->0 added (making 0<->1 a digon! Wait: T7 + (1->0) is SP?)
    {
        uint32_t H[16] = {};
        int qr[3] = {1, 2, 4};
        for (int i = 0; i < 7; i++)
            for (int d : qr)
                H[i] |= (1u << ((i + d) % 7));
        H[1] |= (1u << 0);
        test_base("Paley T7 + (1->0)", 7, H);
    }
    return 0;
}
