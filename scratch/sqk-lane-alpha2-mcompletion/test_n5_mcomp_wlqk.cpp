#include <bits/stdc++.h>
using namespace std;

// Exhaustive n=5 oriented (all 59,049 digraphs): test M-Completion Plain WLQK (uniform + 5 random w)
int main() {
    int pairs[10][2], idx = 0;
    for (int i = 0; i < 5; i++) for (int j = i + 1; j < 5; j++) { pairs[idx][0] = i; pairs[idx][1] = j; idx++; }
    mt19937_64 rng(54321);
    int fails = 0, empty_cnt = 0;
    double min_wlqk = 1.0;

    for (int code = 0; code < 59049; code++) {
        uint32_t out[5] = {0}, adj[5] = {0};
        int tmp = code;
        for (int p = 0; p < 10; p++) {
            int s = tmp % 3; tmp /= 3;
            int u = pairs[p][0], v = pairs[p][1];
            if (s == 1) { out[u] |= (1u << v); adj[u] |= (1u << v); adj[v] |= (1u << u); }
            else if (s == 2) { out[v] |= (1u << u); adj[u] |= (1u << v); adj[v] |= (1u << u); }
        }
        uint32_t npp[5];
        for (int u = 0; u < 5; u++) {
            uint32_t r = out[u] | (1u << u);
            for (int v = 0; v < 5; v++) if ((out[u] >> v) & 1) r |= out[v];
            npp[u] = r;
        }
        vector<uint32_t> mqks;
        uint32_t seen_mask[32] = {0};
        for (int u = 0; u < 5; u++) {
            uint32_t mu = 31 & ~adj[u] & ~(1u << u);
            if (mu == 0) {
                if (npp[u] == 31 && !seen_mask[1u << u]) { seen_mask[1u << u] = 1; mqks.push_back(1u << u); }
            } else {
                // Check all subsets of mu
                for (uint32_t qm = 1; qm < 32; qm++) {
                    if ((qm & ~mu) != 0) continue;
                    bool ok = true;
                    uint32_t cov_mu = 0;
                    for (int v = 0; v < 5; v++) if ((qm >> v) & 1) {
                        if (adj[v] & qm) { ok = false; break; }
                        uint32_t ov = out[v] & mu;
                        cov_mu |= (1u << v) | ov;
                        for (int w = 0; w < 5; w++) if ((ov >> w) & 1) cov_mu |= (out[w] & mu);
                    }
                    if (ok && cov_mu == mu) {
                        uint32_t q = qm | (1u << u);
                        uint32_t gcov = npp[u];
                        for (int v = 0; v < 5; v++) if ((qm >> v) & 1) gcov |= npp[v];
                        if (gcov == 31 && !seen_mask[q]) { seen_mask[q] = 1; mqks.push_back(q); }
                    }
                }
            }
        }
        if (mqks.empty()) { empty_cnt++; continue; }
        // Check uniform + 4 random weights
        for (int t = 0; t < 5; t++) {
            double w[5];
            if (t == 0) { for (int i = 0; i < 5; i++) w[i] = 0.2; }
            else {
                double s = 0;
                for (int i = 0; i < 5; i++) { w[i] = (rng() % 5 == 0) ? 0.0 : ((rng() % 100) + 1); s += w[i]; }
                if (s < 1e-9) { w[0] = 1.0; s = 1.0; }
                for (int i = 0; i < 5; i++) w[i] /= s;
            }
            double best = 0;
            for (uint32_t q : mqks) {
                uint32_t cov = 0;
                for (int v = 0; v < 5; v++) if ((q >> v) & 1) cov |= out[v] | (1u << v);
                double wc = 0;
                for (int v = 0; v < 5; v++) if ((cov >> v) & 1) wc += w[v];
                best = max(best, wc);
            }
            min_wlqk = min(min_wlqk, best);
            if (best < 0.5 - 1e-12) { fails++; break; }
        }
    }
    cout << "Exhaustive n=5 oriented (59,049 digraphs x 5 weights): empty=" << empty_cnt
         << " fails=" << fails << " min_wlqk=" << min_wlqk << "\n";
    return 0;
}
