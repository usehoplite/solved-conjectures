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

int main() {
    mt19937 rng(24203);
    // Search for non-Strong-P SF digraphs D (n=4..9) with a vertex v of d+(v)=1 or d-(v)=1
    // such that H = D - v is SF and Strong-P!
    // Trick: start from known non-Strong-P SF digraphs (like K3<->, T7, random dense digraphs)
    // AND also random Strong-P H + vertex v with d+(v)=1 or d-(v)=1!
    int found_dp1_nodig = 0, found_dp1_dig = 0;
    int found_dm1_nodig = 0, found_dm1_dig = 0;
    int found_2dicol_sink = 0;

    // 1. Random search over n = 4..8
    for (int n = 4; n <= 8; n++) {
        int trials = (n <= 6 ? 60000 : 15000);
        for (int t = 0; t < trials; t++) {
            uint32_t adj[16] = {};
            int p_pct = 25 + (t % 55); // edge density 25%..80%
            for (int u = 0; u < n; u++) {
                for (int v = 0; v < n; v++) {
                    if (u != v && (int)(rng() % 100) < p_pct) adj[u] |= (1u << v);
                }
            }
            if (!is_sf(n, adj)) continue;
            // Force vertex n-1 to have d+(v)=1 or d-(v)=1
            int mode = t % 4;
            int v = n - 1;
            if (mode == 0 || mode == 1) {
                // d+(v) = 1
                int w = rng() % (n - 1);
                adj[v] = (1u << w);
                if (mode == 0) adj[w] &= ~(1u << v); // no digon
                else adj[w] |= (1u << v); // digon
                // ensure v has >=1 in-neighbor
                bool has_in = false;
                for (int u = 0; u < n - 1; u++) if ((adj[u] >> v) & 1u) has_in = true;
                if (!has_in) adj[(w + 1) % (n - 1)] |= (1u << v);
            } else {
                // d-(v) = 1
                int u0 = rng() % (n - 1);
                for (int u = 0; u < n - 1; u++) adj[u] &= ~(1u << v);
                adj[u0] |= (1u << v);
                if (mode == 2) adj[v] &= ~(1u << u0); // no digon
                else adj[v] |= (1u << u0); // digon
            }
            // Check H = D - v is SF
            uint32_t H[16] = {};
            uint32_t maskH = (1u << (n - 1)) - 1u;
            for (int u = 0; u < n - 1; u++) H[u] = adj[u] & maskH;
            if (!is_sf(n - 1, H)) continue;
            if (has_strong_p(n, adj)) continue;
            if (!has_strong_p(n - 1, H)) continue;
            if (mode == 0) {
                if (!found_dp1_nodig) print_graph("CE d+(v)=1 no-digon", n, adj);
                found_dp1_nodig++;
            } else if (mode == 1) {
                if (!found_dp1_dig) print_graph("CE d+(v)=1 digon", n, adj);
                found_dp1_dig++;
            } else if (mode == 2) {
                if (!found_dm1_nodig) print_graph("CE d-(v)=1 no-digon", n, adj);
                found_dm1_nodig++;
            } else {
                if (!found_dm1_dig) print_graph("CE d-(v)=1 digon", n, adj);
                found_dm1_dig++;
            }
        }
    }

    // 2. Test 2-dicolorable sink-part R (E(R -> H) == empty) where D[R] MAY have sources fed from H!
    // Build H (nH=3..6, SF Strong-P) + R (nR=2..5, 2-dicolorable with random V1,V2 DAGs + arcs H -> R)
    for (int t = 0; t < 20000; t++) {
        int nH = 3 + (t % 3); // 3..5
        int nR = 2 + ((t / 3) % 4); // 2..5
        int n = nH + nR;
        uint32_t H[16] = {};
        for (int u = 0; u < nH; u++)
            for (int v = 0; v < nH; v++)
                if (u != v && (rng() % 100) < 40) H[u] |= (1u << v);
        if (!is_sf(nH, H) || !has_strong_p(nH, H)) continue;
        uint32_t adj[16] = {};
        for (int u = 0; u < nH; u++) adj[u] = H[u];
        // Partition R into two acyclic sets V1, V2 (random topological order on each)
        int split = 1 + (rng() % max(1, nR - 1));
        // V1 = [nH, nH+split), V2 = [nH+split, n)
        for (int u = nH; u < nH + split; u++)
            for (int v = u + 1; v < nH + split; v++)
                if (rng() % 2) adj[u] |= (1u << v);
        for (int u = nH + split; u < n; u++)
            for (int v = u + 1; v < n; v++)
                if (rng() % 2) adj[u] |= (1u << v);
        // Arbitrary arcs between V1 and V2
        for (int u = nH; u < nH + split; u++) {
            for (int v = nH + split; v < n; v++) {
                if (rng() % 2) adj[u] |= (1u << v);
                if (rng() % 2) adj[v] |= (1u << u);
            }
        }
        // Arbitrary arcs H -> R (0 arcs R -> H)
        for (int u = 0; u < nH; u++)
            for (int v = nH; v < n; v++)
                if ((rng() % 100) < 35) adj[u] |= (1u << v);
        if (!is_sf(n, adj)) continue;
        if (!has_strong_p(n, adj)) {
            if (!found_2dicol_sink) print_graph("CE 2-dicol sink-part", n, adj);
            found_2dicol_sink++;
        }
    }

    cout << "Summary: dp1_nodig=" << found_dp1_nodig
         << " dp1_dig=" << found_dp1_dig
         << " dm1_nodig=" << found_dm1_nodig
         << " dm1_dig=" << found_dm1_dig
         << " 2dicol_sink=" << found_2dicol_sink << "\n";
    return 0;
}
