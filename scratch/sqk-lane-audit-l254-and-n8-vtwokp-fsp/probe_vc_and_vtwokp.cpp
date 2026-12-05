#include <iostream>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <random>
#include <map>

using namespace std;

struct QK { int mask, cov, sz; };

vector<QK> get_qks(const vector<int>& adj) {
    int n = (int)adj.size(), full = (1 << n) - 1;
    vector<QK> res;
    for (int m = 1; m <= full; ++m) {
        bool indep = true;
        int n1 = m;
        for (int t = m; t; t &= t - 1) {
            int u = __builtin_ctz(t);
            if (adj[u] & m) { indep = false; break; }
            n1 |= adj[u];
        }
        if (!indep) continue;
        int n2 = n1;
        for (int t = n1; t; t &= t - 1) {
            int u = __builtin_ctz(t);
            n2 |= adj[u];
        }
        if (n2 == full) res.push_back({m, n1, __builtin_popcount(m)});
    }
    return res;
}

bool has_strong_p(const vector<int>& adj, const vector<QK>& qks) {
    int n = (int)adj.size(), full = (1 << n) - 1, k = (int)qks.size();
    for (int i = 0; i < k; ++i)
        for (int j = i; j < k; ++j)
            if (qks[i].sz + qks[j].sz <= n && (qks[i].cov | qks[j].cov) == full)
                return true;
    return false;
}

bool has_out_kernel(const vector<int>& adj, int mask) {
    for (int sub = mask; sub > 0; sub = (sub - 1) & mask) {
        bool indep = true;
        int cov = sub;
        for (int m = sub; m; m &= m - 1) {
            int u = __builtin_ctz(m);
            if (adj[u] & sub) { indep = false; break; }
            cov |= (adj[u] & mask);
        }
        if (indep && cov == mask) return true;
    }
    return mask == 0;
}

bool is_two_okp(const vector<int>& adj) {
    int n = (int)adj.size(), full = (1 << n) - 1;
    vector<uint8_t> ok(1 << n, 0);
    ok[0] = 1;
    for (int m = 1; m <= full; ++m) {
        bool all_sub = true;
        for (int t = m; t; t &= t - 1) {
            int u = __builtin_ctz(t);
            if (!ok[m ^ (1 << u)]) { all_sub = false; break; }
        }
        if (all_sub && has_out_kernel(adj, m)) ok[m] = 1;
    }
    for (int m = 0; m <= full; ++m)
        if (ok[m] && ok[full ^ m]) return true;
    return false;
}

bool is_sf(const vector<int>& adj) {
    int n = (int)adj.size(), in_mask = 0;
    for (int u = 0; u < n; ++u) in_mask |= adj[u];
    return in_mask == (1 << n) - 1;
}

int main() {
    // 1. Check ALL 1-edge and 2-edge deletions from P7 + v (the 51 non-SP orbits of P7+v!)
    // Wait: P7 + v has D - v = P7 (not Two-KP). What about deleting 1 edge from a P7+v non-SP?
    // Then D - v has 1 non-edge, so D - v is Two-OKP (unless it's N7*)!
    // Let's test!
    vector<int> p7(7, 0);
    for (int u = 0; u < 7; ++u)
        for (int d : {1, 2, 4})
            p7[u] |= (1 << ((u + d) % 7));

    // First find ALL non-SP SF extensions P7 + v (out of 16,256)
    int p7v_nsp = 0;
    int del1_vtwokp = 0, del1_vtwokp_nsp = 0, del1_vc = 0, del1_vc_nsp = 0;
    vector<int> sample_vtwokp_nsp, sample_vc_nsp;
    for (int out_m = 0; out_m < 128; ++out_m) {
        for (int in_m = 1; in_m < 128; ++in_m) {
            vector<int> g(8, 0);
            for (int u = 0; u < 7; ++u) {
                g[u] = p7[u];
                if ((in_m >> u) & 1) g[u] |= (1 << 7);
            }
            g[7] = out_m;
            auto qks = get_qks(g);
            if (has_strong_p(g, qks)) continue;
            p7v_nsp++;
            if (p7v_nsp > 200) continue; // sample first 200 non-SP P7+v
            // Delete 1 edge inside P7!
            for (int a = 0; a < 7; ++a) {
                for (int b = a + 1; b < 7; ++b) {
                    vector<int> h = g;
                    h[a] &= ~(1 << b);
                    h[b] &= ~(1 << a);
                    if (!is_sf(h)) continue;
                    // check if h - 7 is Two-OKP
                    vector<int> sub7(7, 0);
                    for (int u = 0; u < 7; ++u) sub7[u] = h[u] & 127;
                    if (!is_two_okp(sub7)) continue;
                    if (is_two_okp(h)) continue;
                    del1_vtwokp++;
                    auto qh = get_qks(h);
                    bool sp = has_strong_p(h, qh);
                    if (!sp) {
                        del1_vtwokp_nsp++;
                        if (sample_vtwokp_nsp.empty()) sample_vtwokp_nsp = h;
                    }
                    // check vc
                    bool vc = true;
                    for (int skip = 0; skip < 7; ++skip) {
                        vector<int> s(7, 0);
                        for (int u = 0; u < 8; ++u) {
                            if (u == skip) continue;
                            int nu = u < skip ? u : u - 1;
                            for (int v = 0; v < 8; ++v) {
                                if (v == skip) continue;
                                int nv = v < skip ? v : v - 1;
                                if ((h[u] >> v) & 1) s[nu] |= (1 << nv);
                            }
                        }
                        if (!is_two_okp(s)) { vc = false; break; }
                    }
                    if (vc) {
                        del1_vc++;
                        if (!sp) {
                            del1_vc_nsp++;
                            if (sample_vc_nsp.empty()) sample_vc_nsp = h;
                        }
                    }
                }
            }
        }
    }
    cout << "Total non-SP P7+v: " << p7v_nsp << "\n";
    cout << "1-edge deletions inside P7 (from first 200 non-SP P7+v):\n";
    cout << "  non-Two-OKP {v}+Two-OKP: " << del1_vtwokp << ", non-SP: " << del1_vtwokp_nsp << "\n";
    cout << "  vc non-Two-OKP: " << del1_vc << ", vc non-SP: " << del1_vc_nsp << "\n";
    if (!sample_vtwokp_nsp.empty()) {
        cout << "  sample {v}+Two-OKP non-SP = [";
        for (int i = 0; i < 8; ++i) cout << sample_vtwokp_nsp[i] << (i + 1 < 8 ? ", " : "]\n");
    }
    if (!sample_vc_nsp.empty()) {
        cout << "  sample vc non-SP = [";
        for (int i = 0; i < 8; ++i) cout << sample_vc_nsp[i] << (i + 1 < 8 ? ", " : "]\n");
    }
    return 0;
}
