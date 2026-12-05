#include <bits/stdc++.h>
using namespace std;

static inline bool is_sf(int n, const uint32_t adj[]) {
    uint32_t in_mask = 0;
    for (int u = 0; u < n; u++) in_mask |= adj[u];
    return in_mask == ((1u << n) - 1u);
}

static bool is_alpha2(int n, const uint32_t adj[]) {
    uint32_t undir[16] = {};
    for (int u = 0; u < n; u++)
        for (int v = 0; v < n; v++)
            if ((adj[u] >> v) & 1u) { undir[u] |= (1u << v); undir[v] |= (1u << u); }
    uint32_t full = (1u << n) - 1u;
    for (int a = 0; a < n; a++) {
        uint32_t non_a = full & ~undir[a] & ~(1u << a);
        for (int b = a + 1; b < n; b++) {
            if (!((non_a >> b) & 1u)) continue;
            if ((non_a & ~undir[b] & ~(1u << b)) >> (b + 1)) return false;
        }
    }
    return true;
}

static double mwu_single_qk_alpha2(int n, const uint32_t adj[]) {
    uint32_t full = (1u << n) - 1u;
    uint32_t out1[16], out2[16];
    for (int u = 0; u < n; u++) {
        out1[u] = adj[u] | (1u << u);
        uint32_t c2 = out1[u];
        for (int v = 0; v < n; v++) if ((adj[u] >> v) & 1u) c2 |= adj[v];
        out2[u] = c2;
    }
    vector<uint32_t> qk_cov;
    for (int u = 0; u < n; u++) if (out2[u] == full) qk_cov.push_back(out1[u]);
    for (int u = 0; u < n; u++)
        for (int v = u + 1; v < n; v++)
            if (!((adj[u] >> v) & 1u) && !((adj[v] >> u) & 1u))
                if ((out2[u] | out2[v]) == full) qk_cov.push_back(out1[u] | out1[v]);
    double p[16];
    for (int i = 0; i < n; i++) p[i] = 1.0 / n;
    double best_r = 2.0, eta = 0.25;
    for (int step = 0; step < 120; step++) {
        double bv = -1.0; uint32_t bc = 0;
        for (uint32_t c : qk_cov) {
            double val = 0.0;
            for (int i = 0; i < n; i++) if ((c >> i) & 1u) val += p[i];
            if (val > bv) { bv = val; bc = c; }
        }
        if (bv < best_r) best_r = bv;
        for (int i = 0; i < n; i++) if ((bc >> i) & 1u) p[i] *= (1.0 - eta);
        double s = 0.0;
        for (int i = 0; i < n; i++) s += p[i];
        for (int i = 0; i < n; i++) p[i] /= s;
    }
    return best_r;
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

static void print_graph(const string& label, int n, const uint32_t adj[]) {
    cout << label << " (n=" << n << "): ";
    for (int u = 0; u < n; u++) {
        cout << u << "->[";
        bool f = true;
        for (int v = 0; v < n; v++) if ((adj[u] >> v) & 1u) { if (!f) cout << ","; cout << v; f = false; }
        cout << "] ";
    }
    cout << "\n";
}

int main() {
    mt19937 rng(242242);
    // 1. Test Single-QK Half-Coverage on 5000 general alpha<=2 digraphs (incl. non-SF!)
    int tested = 0, fails = 0;
    double min_r = 2.0;
    for (int n = 4; n <= 10; n++) {
        for (int t = 0; t < 800; t++) {
            uint32_t adj[16] = {};
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++) {
                    int r = rng() % 100;
                    if (r < 48) adj[i] |= (1u << j);
                    else if (r < 96) adj[j] |= (1u << i);
                    else { adj[i] |= (1u << j); adj[j] |= (1u << i); }
                }
            int del_cnt = 1 + (rng() % (n + 3));
            for (int d = 0; d < del_cnt; d++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                uint32_t su = adj[u], sv = adj[v];
                adj[u] &= ~(1u << v); adj[v] &= ~(1u << u);
                if (!is_alpha2(n, adj)) { adj[u] = su; adj[v] = sv; }
            }
            tested++;
            double r = mwu_single_qk_alpha2(n, adj);
            if (r < min_r) min_r = r;
            if (r < 0.5 - 1e-6) {
                fails++;
                if (fails == 1) print_graph("FAIL Single-QK alpha<=2", n, adj);
            }
        }
    }
    cout << "[Single-QK half-cov general alpha<=2 (incl non-SF)] tested=" << tested
         << " fails=" << fails << " min_r=" << min_r << "\n";

    // 2. Search for Strong-P lift CE on NON-2-DICOLORABLE Strong-P base graphs H (built from K3<-> + 1..4 vertices)
    int ce_dp1_nd = 0, ce_dm1_nd = 0, ce_dm1_d = 0;
    int h_tested = 0;
    for (int extra = 1; extra <= 3; extra++) {
        int nH = 3 + extra;
        for (int t = 0; t < 4000; t++) {
            uint32_t H[16] = {};
            // Embed K3<-> on {0,1,2}
            H[0] = (1u<<1) | (1u<<2);
            H[1] = (1u<<0) | (1u<<2);
            H[2] = (1u<<0) | (1u<<1);
            // Random arcs involving extra vertices {3..nH-1}
            for (int u = 0; u < nH; u++)
                for (int v = 0; v < nH; v++) {
                    if (u == v || (u < 3 && v < 3)) continue;
                    if ((rng() % 100) < 35) H[u] |= (1u << v);
                }
            if (!is_sf(nH, H) || !has_strong_p(nH, H)) continue;
            h_tested++;
            // Now attach v = nH with d+(v)=1 (no-digon), d-(v)=1 (no-digon), d-(v)=1 (digon)
            int v = nH;
            for (int sub = 0; sub < 20; sub++) {
                int mode = sub % 3;
                uint32_t adj[16] = {};
                for (int u = 0; u < nH; u++) adj[u] = H[u];
                if (mode == 0) {
                    int w = rng() % nH;
                    adj[v] = (1u << w);
                    uint32_t in_v = (rng() & ((1u << nH) - 1u)) & ~(1u << w);
                    if (!in_v) in_v = (1u << ((w + 1) % nH));
                    for (int u = 0; u < nH; u++) if ((in_v >> u) & 1u) adj[u] |= (1u << v);
                } else if (mode == 1) {
                    int u0 = rng() % nH;
                    adj[u0] |= (1u << v);
                    adj[v] = (rng() & ((1u << nH) - 1u)) & ~(1u << u0);
                } else {
                    int u0 = rng() % nH;
                    adj[u0] |= (1u << v);
                    adj[v] = (rng() & ((1u << nH) - 1u)) | (1u << u0);
                }
                if (!has_strong_p(nH + 1, adj)) {
                    if (mode == 0) { if (!ce_dp1_nd) print_graph("CE dp1_nodig", nH + 1, adj); ce_dp1_nd++; }
                    else if (mode == 1) { if (!ce_dm1_nd) print_graph("CE dm1_nodig", nH + 1, adj); ce_dm1_nd++; }
                    else { if (!ce_dm1_d) print_graph("CE dm1_dig", nH + 1, adj); ce_dm1_d++; }
                }
            }
        }
    }
    cout << "[Non-2-dicol Strong-P H + deg-1 v] H_tested=" << h_tested
         << " ce_dp1_nd=" << ce_dp1_nd << " ce_dm1_nd=" << ce_dm1_nd << " ce_dm1_d=" << ce_dm1_d << "\n";
    return 0;
}
