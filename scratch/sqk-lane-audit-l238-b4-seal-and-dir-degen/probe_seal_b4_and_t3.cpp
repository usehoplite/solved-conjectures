#include <bits/stdc++.h>
using namespace std;

static inline bool is_sf(int n, const uint32_t adj[]) {
    uint32_t in_mask = 0;
    for (int u = 0; u < n; u++) in_mask |= adj[u];
    return in_mask == ((1u << n) - 1u);
}

static bool is_alpha2(int n, const uint32_t adj[]) {
    uint32_t undir[16] = {};
    for (int u = 0; u < n; u++) {
        for (int v = 0; v < n; v++) {
            if ((adj[u] >> v) & 1u) {
                undir[u] |= (1u << v);
                undir[v] |= (1u << u);
            }
        }
    }
    uint32_t full = (1u << n) - 1u;
    for (int a = 0; a < n; a++) {
        uint32_t non_a = full & ~undir[a] & ~(1u << a);
        for (int b = a + 1; b < n; b++) {
            if (!((non_a >> b) & 1u)) continue;
            uint32_t non_ab = non_a & ~undir[b] & ~(1u << b);
            if (non_ab >> (b + 1)) return false;
        }
    }
    return true;
}

// Compute MWU minimum of max(A*, 0.5*(A* + H*)) / p(P) for alpha(D) <= 2
static double mwu_m_safe_alpha2(int n, const uint32_t adj[], int z0) {
    uint32_t full = (1u << n) - 1u;
    uint32_t out1[16], out2[16];
    for (int u = 0; u < n; u++) {
        out1[u] = adj[u] | (1u << u);
        uint32_t c2 = out1[u];
        for (int v = 0; v < n; v++)
            if ((adj[u] >> v) & 1u) c2 |= adj[v];
        out2[u] = c2;
    }
    vector<uint32_t> av_cov, hit_cov;
    for (int u = 0; u < n; u++) {
        if (out2[u] == full) {
            if (u == z0) hit_cov.push_back(out1[u]);
            else av_cov.push_back(out1[u]);
        }
    }
    for (int u = 0; u < n; u++) {
        for (int v = u + 1; v < n; v++) {
            if (((adj[u] >> v) & 1u) || ((adj[v] >> u) & 1u)) continue;
            if ((out2[u] | out2[v]) == full) {
                uint32_t c = out1[u] | out1[v];
                if (u == z0 || v == z0) hit_cov.push_back(c);
                else av_cov.push_back(c);
            }
        }
    }
    if (av_cov.empty()) return -1.0;

    double p[16] = {};
    for (int v = 0; v < n; v++) p[v] = (v == z0 ? 0.0 : 1.0 / (n - 1));
    double best_ratio = 2.0;
    double eta = 0.25;
    for (int step = 0; step < 100; step++) {
        double best_av = -1.0; uint32_t bav_c = 0;
        for (uint32_t c : av_cov) {
            double val = 0.0;
            for (int v = 0; v < n; v++) if ((c >> v) & 1u) val += p[v];
            if (val > best_av) { best_av = val; bav_c = c; }
        }
        double best_hit = -1.0; uint32_t bhit_c = 0;
        for (uint32_t c : hit_cov) {
            double val = 0.0;
            for (int v = 0; v < n; v++) if ((c >> v) & 1u) val += p[v];
            if (val > best_hit) { best_hit = val; bhit_c = c; }
        }
        double ratio;
        if (best_hit > best_av) {
            ratio = 0.5 * (best_av + best_hit);
            for (int v = 0; v < n; v++) {
                if (v == z0) continue;
                double c = 0.5 * (((bav_c >> v) & 1u) + ((bhit_c >> v) & 1u));
                p[v] *= (1.0 - eta * c);
            }
        } else {
            ratio = best_av;
            for (int v = 0; v < n; v++) {
                if (v == z0) continue;
                if ((bav_c >> v) & 1u) p[v] *= (1.0 - eta);
            }
        }
        if (ratio < best_ratio) best_ratio = ratio;
        double s = 0.0;
        for (int v = 0; v < n; v++) s += p[v];
        for (int v = 0; v < n; v++) p[v] /= s;
    }
    return best_ratio;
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
        for (int u = 0; u < n; u++) if ((cov1 >> u) & 1u) cov2 |= adj[u];
        if (cov2 == full) qks.push_back({mask, cov1});
    }
    int m = (int)qks.size();
    for (int i = 0; i < m; i++)
        for (int j = i + 1; j < m; j++)
            if ((qks[i].first & qks[j].first) == 0 && (qks[i].second | qks[j].second) == full)
                return true;
    return false;
}

int main() {
    mt19937 rng(242007);
    // 1. Massive search on general alpha(D)<=2 SF digraphs (n=5..11) for M={z0}
    int tested = 0, fails = 0;
    double min_r = 2.0;
    for (int n = 5; n <= 11; n++) {
        int trials = (n <= 8 ? 3000 : 1500);
        for (int t = 0; t < trials; t++) {
            uint32_t adj[16] = {};
            for (int i = 0; i < n; i++) {
                for (int j = i + 1; j < n; j++) {
                    int r = rng() % 100;
                    if (r < 48) adj[i] |= (1u << j);
                    else if (r < 96) adj[j] |= (1u << i);
                    else { adj[i] |= (1u << j); adj[j] |= (1u << i); }
                }
            }
            // Delete a random matching / sparse edges to create alpha=2
            int del_cnt = 1 + (rng() % (n + 2));
            for (int d = 0; d < del_cnt; d++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                uint32_t su = adj[u], sv = adj[v];
                adj[u] &= ~(1u << v);
                adj[v] &= ~(1u << u);
                if (!is_alpha2(n, adj) || !is_sf(n, adj)) {
                    adj[u] = su; adj[v] = sv;
                }
            }
            if (!is_sf(n, adj) || !is_alpha2(n, adj)) continue;
            tested++;
            double r = mwu_m_safe_alpha2(n, adj, 0);
            if (r < min_r) min_r = r;
            if (r < 0.5 - 1e-6) {
                fails++;
                if (fails == 1) cout << "FOUND general alpha<=2 M={z0} FAIL! n=" << n << " r=" << r << "\n";
            }
        }
    }
    cout << "[General alpha<=2 SF M={z0}] tested=" << tested << " fails=" << fails << " min_r=" << min_r << "\n";

    // 2. Search specifically for non-Strong-P SF digraphs (n=4..7) with a vertex v of d+(v)=1 or d-(v)=1
    // whose deletion D-v IS SF and Strong-P!
    // Strategy: start from a non-Strong-P digraph (e.g. Paley T7, K3<->, or random dense) and mutate!
    // First check random n=5,6,7 graphs with high density (so non-SP is common) and force one vertex to deg 1!
    int non_sp_total = 0;
    int ce_dp1_nd = 0, ce_dm1_nd = 0, ce_dm1_d = 0;
    // Also test attaching a vertex v to a 6-vertex graph obtained from T7 - {6} with 1 arc reversed or deleted!
    // Better: take ALL 4-vertex and 5-vertex non-SP digraphs? Wait: for n=5, sample 100k random digraphs with v=4 having d+(4)=1 or d-(4)=1!
    for (int n = 4; n <= 7; n++) {
        int trials = (n <= 6 ? 80000 : 30000);
        for (int t = 0; t < trials; t++) {
            uint32_t adj[16] = {};
            int p_pct = 40 + (t % 50);
            for (int u = 0; u < n - 1; u++)
                for (int v = 0; v < n - 1; v++)
                    if (u != v && (int)(rng() % 100) < p_pct) adj[u] |= (1u << v);
            if (!is_sf(n - 1, adj)) continue;
            int v = n - 1;
            int mode = t % 3; // 0: dp1_nodig, 1: dm1_nodig, 2: dm1_dig
            if (mode == 0) {
                int w = rng() % (n - 1);
                adj[v] = (1u << w);
                uint32_t in_v = rng() & ((1u << (n - 1)) - 1u);
                in_v &= ~(1u << w);
                if (!in_v) in_v = (1u << ((w + 1) % (n - 1)));
                for (int u = 0; u < n - 1; u++) if ((in_v >> u) & 1u) adj[u] |= (1u << v);
            } else if (mode == 1) {
                int u0 = rng() % (n - 1);
                adj[u0] |= (1u << v);
                adj[v] = (rng() & ((1u << (n - 1)) - 1u)) & ~(1u << u0);
            } else {
                int u0 = rng() % (n - 1);
                adj[u0] |= (1u << v);
                adj[v] = (rng() & ((1u << (n - 1)) - 1u)) | (1u << u0);
            }
            if (!has_strong_p(n, adj)) {
                non_sp_total++;
                // Check if H = D - v is Strong-P!
                uint32_t H[16] = {};
                uint32_t mH = (1u << (n - 1)) - 1u;
                for (int u = 0; u < n - 1; u++) H[u] = adj[u] & mH;
                if (has_strong_p(n - 1, H)) {
                    if (mode == 0) {
                        if (!ce_dp1_nd) {
                            cout << "FOUND CE dp1_nodig n=" << n << ": ";
                            for (int u = 0; u < n; u++) { cout << u << "->"; for (int x=0;x<n;x++) if((adj[u]>>x)&1) cout<<x<<","; cout<<" "; }
                            cout << "\n";
                        }
                        ce_dp1_nd++;
                    } else if (mode == 1) {
                        if (!ce_dm1_nd) {
                            cout << "FOUND CE dm1_nodig n=" << n << ": ";
                            for (int u = 0; u < n; u++) { cout << u << "->"; for (int x=0;x<n;x++) if((adj[u]>>x)&1) cout<<x<<","; cout<<" "; }
                            cout << "\n";
                        }
                        ce_dm1_nd++;
                    } else {
                        if (!ce_dm1_d) {
                            cout << "FOUND CE dm1_dig n=" << n << ": ";
                            for (int u = 0; u < n; u++) { cout << u << "->"; for (int x=0;x<n;x++) if((adj[u]>>x)&1) cout<<x<<","; cout<<" "; }
                            cout << "\n";
                        }
                        ce_dm1_d++;
                    }
                }
            }
        }
    }
    cout << "[Deg-1 CE search] non_sp_total=" << non_sp_total
         << " ce_dp1_nd=" << ce_dp1_nd << " ce_dm1_nd=" << ce_dm1_nd << " ce_dm1_d=" << ce_dm1_d << "\n";
    return 0;
}
