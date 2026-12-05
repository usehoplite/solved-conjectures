#include <bits/stdc++.h>
using namespace std;

int main() {
    mt19937 rng(42);
    int n = 7;
    uint32_t all = (1u << n) - 1;
    bool got_b2 = false, got_bi = false;
    int tested_sok0 = 0;
    for (int trial = 0; trial < 200000 && (!got_b2 || !got_bi); trial++) {
        uint32_t out[7] = {0}, in[7] = {0};
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++) {
                int r = rng() % 20;
                if (r < 9) { out[i] |= 1u << j; in[j] |= 1u << i; }
                else if (r < 18) { out[j] |= 1u << i; in[i] |= 1u << j; }
            }
        bool ok = true;
        for (int i = 0; i < n; i++) if (!in[i]) { ok = false; break; }
        if (!ok) continue;
        auto np = [&](uint32_t S) {
            uint32_t r = S;
            for (uint32_t m = S; m; m &= m - 1) r |= out[__builtin_ctz(m)];
            return r;
        };
        auto npp = [&](uint32_t S) { return np(np(S)); };
        // check alpha <= 2
        for (int i = 0; i < n && ok; i++)
            for (int j = i + 1; j < n && ok; j++) {
                if (((out[i] >> j) & 1) || ((out[j] >> i) & 1)) continue;
                for (int k = j + 1; k < n; k++)
                    if (!(((out[i] >> k) & 1) || ((out[k] >> i) & 1) || ((out[j] >> k) & 1) || ((out[k] >> j) & 1))) {
                        ok = false; break;
                    }
            }
        if (!ok) continue;
        // find all IS and QKs
        vector<uint32_t> iss, qks;
        uint32_t v_qk = 0;
        for (int i = 0; i < n; i++) {
            iss.push_back(1u << i);
            if (npp(1u << i) == all) { qks.push_back(1u << i); v_qk |= 1u << i; }
            for (int j = i + 1; j < n; j++) {
                if (!((out[i] >> j) & 1) && !((out[j] >> i) & 1)) {
                    uint32_t S = (1u << i) | (1u << j);
                    iss.push_back(S);
                    if (npp(S) == all) { qks.push_back(S); v_qk |= S; }
                }
            }
        }
        // Require either V_QK != all or some non-QK IS pairs
        if (v_qk == all && qks.size() > 6) continue;
        tested_sok0++;
        // Run MW to minimize max_{v in V_QK} Phi_QK(v)
        vector<double> w(n, 1.0 / n), avg(n, 0.0);
        uint32_t npv[7], mqk[7];
        for (int v = 0; v < n; v++) {
            npv[v] = np(1u << v);
            mqk[v] = 0;
            for (int u = 0; u < n; u++)
                if (u != v && !((out[v] >> u) & 1) && !((out[u] >> v) & 1) && npp((1u << v) | (1u << u)) == all)
                    mqk[v] |= 1u << u;
        }
        for (int t = 0; t < 200; t++) {
            int best_v = -1; double best_val = -1;
            for (int v = 0; v < n; v++) {
                if (!((v_qk >> v) & 1)) continue;
                double val = 0;
                for (int u = 0; u < n; u++) {
                    if ((npv[v] >> u) & 1) val += w[u];
                    if ((mqk[v] >> u) & 1) val += 0.5 * w[u];
                }
                if (val > best_val) { best_val = val; best_v = v; }
            }
            for (int u = 0; u < n; u++) avg[u] += w[u];
            double sum = 0;
            for (int u = 0; u < n; u++) {
                double c = ((npv[best_v] >> u) & 1 ? 1.0 : 0.0) + ((mqk[best_v] >> u) & 1 ? 0.5 : 0.0);
                w[u] *= exp(-0.3 * c);
                sum += w[u];
            }
            for (int u = 0; u < n; u++) w[u] /= sum;
        }
        // Convert to positive integer weights
        vector<int> wi(n);
        int W = 0;
        for (int u = 0; u < n; u++) { wi[u] = max(1, (int)round(avg[u] / 200.0 * 1000.0)); W += wi[u]; }
        auto wm = [&](uint32_t S) {
            int s = 0;
            for (uint32_t m = S; m; m &= m - 1) s += wi[__builtin_ctz(m)];
            return s;
        };
        int max_2phi = 0;
        for (int v = 0; v < n; v++) {
            if (!((v_qk >> v) & 1)) continue;
            max_2phi = max(max_2phi, 2 * wm(npv[v]) + wm(mqk[v]));
        }
        if (max_2phi >= W) continue;
        // Check lex-max I* and B2 / B12!
        uint32_t I_star = 0; pair<int, int> best_lex = {-1, -1};
        for (auto S : iss) {
            uint32_t c = np(S);
            pair<int, int> val = {wm(c), __builtin_popcount(c)};
            if (val > best_lex) { best_lex = val; I_star = S; }
        }
        uint32_t B_star = all ^ npp(I_star);
        int max_bi = 0, max_b2 = 0, max_b12 = 0, max_qk = 0;
        for (auto q : qks) {
            int val = wm(np(q));
            max_qk = max(max_qk, val);
            if ((q & B_star) == q) max_bi = max(max_bi, val);
        }
        for (auto S : iss) {
            if (2 * wm(np(S)) <= W) continue;
            uint32_t BS = all ^ npp(S);
            if (!BS) continue;
            for (auto q : qks) {
                if ((q & BS) == q) {
                    int val = wm(np(q));
                    max_b12 = max(max_b12, val);
                    if (__builtin_popcount(S) == 2) max_b2 = max(max_b2, val);
                }
            }
        }
        if (!got_bi && 2 * max_bi < W) {
            got_bi = true;
            cout << "FOUND W7_break_BIstar (w>0): W=" << W << " 2Phi=" << max_2phi << " BI*=" << max_bi
                 << " B2=" << max_b2 << " B12=" << max_b12 << " maxQK=" << max_qk << " B*=" << B_star << "\n  w=[";
            for (int i = 0; i < n; i++) cout << wi[i] << (i+1<n?",":"");
            cout << "]\n  arcs=[";
            for (int u = 0; u < n; u++) for (int v = 0; v < n; v++) if ((out[u]>>v)&1) cout << "(" << u << "," << v << "),";
            cout << "]\n";
        }
        if (!got_b2 && 2 * max_b2 < W) {
            got_b2 = true;
            cout << "FOUND W7_break_B2 (w>0): W=" << W << " 2Phi=" << max_2phi << " BI*=" << max_bi
                 << " B2=" << max_b2 << " B12=" << max_b12 << " maxQK=" << max_qk << "\n  w=[";
            for (int i = 0; i < n; i++) cout << wi[i] << (i+1<n?",":"");
            cout << "]\n  arcs=[";
            for (int u = 0; u < n; u++) for (int v = 0; v < n; v++) if ((out[u]>>v)&1) cout << "(" << u << "," << v << "),";
            cout << "]\n";
        }
    }
    cout << "Tested=" << tested_sok0 << " got_bi=" << got_bi << " got_b2=" << got_b2 << "\n";
    return 0;
}
