#include <bits/stdc++.h>
using namespace std;

static inline bool is_sf(int n, const uint32_t adj[]) {
    uint32_t in_mask = 0;
    for (int u = 0; u < n; u++) in_mask |= adj[u];
    return in_mask == ((1u << n) - 1u);
}

static vector<pair<uint32_t, uint32_t>> get_sp_pairs(int n, const uint32_t adj[]) {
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
    vector<pair<uint32_t, uint32_t>> res;
    int m = (int)qks.size();
    for (int i = 0; i < m; i++) {
        for (int j = i + 1; j < m; j++) {
            if ((qks[i].first & qks[j].first) == 0 &&
                (qks[i].second | qks[j].second) == full) {
                res.push_back({qks[i].first, qks[j].first});
            }
        }
    }
    return res;
}

static bool has_strong_p(int n, const uint32_t adj[]) {
    return !get_sp_pairs(n, adj).empty();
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

// Test 1: Find ANY non-Strong-P SF digraph D (n=4..8) by sampling dense/tournament-like/non-2-dicol graphs
// and check if ANY vertex v has d+(v)=1 or d-(v)=1 with D-v SF and Strong-P!
void search_non_sp_with_deg1() {
    mt19937 rng(98765);
    int non_sp_found = 0;
    int ce_dp1_nd = 0, ce_dp1_d = 0, ce_dm1_nd = 0, ce_dm1_d = 0;
    // Build graphs starting from K3<-> (3v) or T7 (7v) or random graphs with high chance of no SP
    // Wait: try n=5..8 with a vertex v of deg 1 attached to H where H has FEW SP pairs!
    // First, harvest H (nH=4..7) with EXACTLY 1 or 2 SP pairs!
    vector<pair<int, array<uint32_t, 16>>> rigid_H;
    for (int nH = 4; nH <= 7; nH++) {
        int trials = (nH <= 6 ? 15000 : 8000);
        for (int t = 0; t < trials; t++) {
            array<uint32_t, 16> H = {};
            int p_pct = 55 + (t % 35); // dense!
            for (int u = 0; u < nH; u++)
                for (int v = 0; v < nH; v++)
                    if (u != v && (int)(rng() % 100) < p_pct) H[u] |= (1u << v);
            if (!is_sf(nH, H.data())) continue;
            auto pairs = get_sp_pairs(nH, H.data());
            if (!pairs.empty() && pairs.size() <= 2) {
                rigid_H.push_back({nH, H});
                if (rigid_H.size() >= 150) break;
            }
        }
    }
    cout << "Harvested " << rigid_H.size() << " rigid Strong-P base graphs H (1..2 SP pairs)\n";
    for (auto& [nH, H] : rigid_H) {
        int v = nH;
        // Test all d+(v)=1
        for (int w = 0; w < nH; w++) {
            for (uint32_t mask = 1; mask < (1u << nH); mask++) {
                uint32_t adj[16] = {};
                for (int u = 0; u < nH; u++) adj[u] = H[u];
                adj[v] = (1u << w);
                for (int u = 0; u < nH; u++) if ((mask >> u) & 1u) adj[u] |= (1u << v);
                bool dig = ((mask >> w) & 1u) != 0;
                if (!has_strong_p(nH + 1, adj)) {
                    if (dig) { if (!ce_dp1_d) print_graph("CE dp1_dig", nH + 1, adj); ce_dp1_d++; }
                    else { if (!ce_dp1_nd) print_graph("CE dp1_nodig", nH + 1, adj); ce_dp1_nd++; }
                }
            }
        }
        // Test all d-(v)=1
        for (int u0 = 0; u0 < nH; u0++) {
            for (uint32_t mask = 0; mask < (1u << nH); mask++) {
                uint32_t adj[16] = {};
                for (int u = 0; u < nH; u++) adj[u] = H[u];
                adj[u0] |= (1u << v);
                adj[v] = mask;
                bool dig = ((mask >> u0) & 1u) != 0;
                if (!has_strong_p(nH + 1, adj)) {
                    if (dig) { if (!ce_dm1_d) print_graph("CE dm1_dig", nH + 1, adj); ce_dm1_d++; }
                    else { if (!ce_dm1_nd) print_graph("CE dm1_nodig", nH + 1, adj); ce_dm1_nd++; }
                }
            }
        }
    }
    cout << "Rigid-H exhaustive lift results: dp1_nodig=" << ce_dp1_nd
         << " dp1_dig=" << ce_dp1_d
         << " dm1_nodig=" << ce_dm1_nd
         << " dm1_dig=" << ce_dm1_d << "\n";
}

// Test 2: Does a FIXED Strong-P pair (Q1H, Q2H) of H ALWAYS extend to (Q1H U A1, Q2H U A2)
// across a 2-dicolorable sink-part R (E(R -> H) == empty)?
// We just need to model the effect of (Q1H, Q2H) on R:
//   R1 = N+(Q1H) cap R,  R2 = N+(Q2H) cap R,
//   S1 = N++(Q1H) cap R (contains R1), S2 = N++(Q2H) cap R (contains R2),
//   with the constraint: every source of D[R] MUST lie in S1 U S2 (since V(H) = N+[Q1H] U N+[Q2H])!
void test_fixed_pair_2dicol_extension() {
    mt19937 rng(55555);
    int tested = 0, fails = 0;
    for (int nR = 2; nR <= 6; nR++) {
        for (int t = 0; t < 4000; t++) {
            uint32_t R_adj[16] = {};
            int split = 1 + (rng() % max(1, nR - 1));
            for (int u = 0; u < split; u++)
                for (int v = u + 1; v < split; v++)
                    if (rng() % 2) R_adj[u] |= (1u << v);
            for (int u = split; u < nR; u++)
                for (int v = u + 1; v < nR; v++)
                    if (rng() % 2) R_adj[u] |= (1u << v);
            for (int u = 0; u < split; u++) {
                for (int v = split; v < nR; v++) {
                    if (rng() % 2) R_adj[u] |= (1u << v);
                    if (rng() % 2) R_adj[v] |= (1u << u);
                }
            }
            // Random R1, R2, S1 (>= R1), S2 (>= R2)
            uint32_t R1 = rng() & ((1u << nR) - 1u);
            uint32_t R2 = rng() & ((1u << nR) - 1u);
            uint32_t S1 = R1 | (rng() & ((1u << nR) - 1u));
            uint32_t S2 = R2 | (rng() & ((1u << nR) - 1u));
            // Check every source of D[R] is in S1 | S2
            uint32_t inR = 0;
            for (int u = 0; u < nR; u++) inR |= R_adj[u];
            uint32_t fullR = (1u << nR) - 1u;
            uint32_t srcR = fullR & ~inR;
            if ((srcR & ~(S1 | S2)) != 0) continue;
            tested++;
            // Check if there exist disjoint A1 <= fullR \ R1, A2 <= fullR \ R2 such that:
            //   A1, A2 independent in R,
            //   cov1_1 = R1 | A1 | N+_R(A1),  cov2_1 = cov1_1 | S1 | N+_R(cov1_1) == fullR,
            //   cov1_2 = R2 | A2 | N+_R(A2),  cov2_2 = cov1_2 | S2 | N+_R(cov1_2) == fullR,
            //   cov1_1 | cov1_2 == fullR!
            vector<pair<uint32_t, uint32_t>> cand1, cand2;
            for (uint32_t A = 0; A <= fullR; A++) {
                bool ind = true;
                uint32_t outA = 0;
                for (int u = 0; u < nR; u++) {
                    if ((A >> u) & 1u) {
                        if (R_adj[u] & A) { ind = false; break; }
                        outA |= R_adj[u];
                    }
                }
                if (!ind) continue;
                if ((A & R1) == 0) {
                    uint32_t c1 = R1 | A | outA;
                    uint32_t c2 = c1 | S1;
                    for (int u = 0; u < nR; u++) if ((c1 >> u) & 1u) c2 |= R_adj[u];
                    if (c2 == fullR) cand1.push_back({A, c1});
                }
                if ((A & R2) == 0) {
                    uint32_t c1 = R2 | A | outA;
                    uint32_t c2 = c1 | S2;
                    for (int u = 0; u < nR; u++) if ((c1 >> u) & 1u) c2 |= R_adj[u];
                    if (c2 == fullR) cand2.push_back({A, c1});
                }
            }
            bool ok = false;
            for (auto& [A1, c1] : cand1) {
                for (auto& [A2, c2] : cand2) {
                    if ((A1 & A2) == 0 && (c1 | c2) == fullR) { ok = true; break; }
                }
                if (ok) break;
            }
            if (!ok) {
                fails++;
                if (fails == 1) {
                    cout << "FAIL fixed-pair 2-dicol extension! nR=" << nR
                         << " R1=" << R1 << " R2=" << R2 << " S1=" << S1 << " S2=" << S2 << "\n";
                    print_graph("  R", nR, R_adj);
                }
            }
        }
    }
    cout << "[Fixed-pair 2-dicolorable sink-part extension] tested=" << tested << ", fails=" << fails << "\n";
}

int main() {
    search_non_sp_with_deg1();
    test_fixed_pair_2dicol_extension();
    return 0;
}
