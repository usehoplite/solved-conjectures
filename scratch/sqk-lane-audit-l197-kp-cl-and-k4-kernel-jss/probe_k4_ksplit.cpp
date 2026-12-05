#include <bits/stdc++.h>
using namespace std;

struct Graph {
    int n;
    uint32_t adj[16];
};

vector<uint32_t> get_qks(const Graph& g) {
    int n = g.n;
    uint32_t full = (1u << n) - 1;
    vector<uint32_t> qks;
    auto bt = [&](auto&& self, int idx, uint32_t cur, uint32_t ban) -> void {
        if (idx == n) {
            if (cur == 0) return;
            uint32_t m1 = cur;
            for (int u = 0; u < n; ++u) if ((cur >> u) & 1) m1 |= g.adj[u];
            uint32_t m2 = m1;
            for (int u = 0; u < n; ++u) if ((m1 >> u) & 1) m2 |= g.adj[u];
            if (m2 == full) qks.push_back(cur);
            return;
        }
        self(self, idx + 1, cur, ban);
        if (!((ban >> idx) & 1)) {
            if ((g.adj[idx] & cur) == 0) {
                self(self, idx + 1, cur | (1u << idx), ban | g.adj[idx]);
            }
        }
    };
    bt(bt, 0, 0, 0);
    return qks;
}

bool is_valid_k(const Graph& g, int ksz) {
    uint32_t K = (1u << ksz) - 1;
    for (int i = 0; i < ksz; ++i) if (g.adj[i] & K) return false;
    uint32_t cov = K;
    for (int i = 0; i < ksz; ++i) cov |= g.adj[i];
    if (cov != ((1u << g.n) - 1)) return false;
    uint32_t has_in = 0;
    for (int u = 0; u < g.n; ++u) has_in |= g.adj[u];
    return has_in == ((1u << g.n) - 1);
}

void search_ksplit_k4(bool oriented_only, bool seed_s4star, double sec) {
    mt19937 rng(oriented_only ? 3001 : (seed_s4star ? 3003 : 3002));
    auto t0 = chrono::steady_clock::now();
    long long tested = 0, no_disj_K = 0, fail_ksplit = 0, fail_sp = 0;
    Graph ce_ks{}, ce_sp{};

    while (chrono::duration<double>(chrono::steady_clock::now() - t0).count() < sec) {
        int n = 8 + (rng() % 5);
        Graph g;
        g.n = n;
        memset(g.adj, 0, sizeof(g.adj));
        for (int i = 0; i < 4; ++i) g.adj[4 + i] |= (1u << i);
        if (seed_s4star && !oriented_only) {
            // S4* on {4,5,6,7}: 4->5->6->7->4 + digons 4<->6, 5<->7
            g.adj[4] |= (1u << 5) | (1u << 6);
            g.adj[5] |= (1u << 6) | (1u << 7);
            g.adj[6] |= (1u << 7) | (1u << 4);
            g.adj[7] |= (1u << 4) | (1u << 5);
            // digon matching K <-> A (like DMK(S4*)!)
            for (int i = 0; i < 4; ++i) g.adj[i] |= (1u << (4 + i));
        } else {
            // Mixed C3 or C3 on {4,5,6}
            g.adj[4] |= (1u << 5);
            g.adj[5] |= (1u << 6);
            g.adj[6] |= (1u << 4);
            for (int u = 4; u < n; ++u) {
                int k = rng() % 4;
                if (oriented_only && ((g.adj[u] >> k) & 1)) k = (k + 1) % 4;
                g.adj[k] |= (1u << u);
            }
        }
        for (int u = 8; u < n; ++u) {
            int k = rng() % 4;
            g.adj[k] |= (1u << u);
            for (int v = 4; v < n; ++v) if (u != v) {
                if (rng() % 3 == 0) g.adj[u] |= (1u << v);
                if (!oriented_only && rng() % 3 == 0) g.adj[v] |= (1u << u);
            }
        }
        if (!is_valid_k(g, 4)) continue;

        auto eval = [&](const Graph& gg) -> tuple<int, bool, bool> {
            auto qks = get_qks(gg);
            bool has_k[16] = {};
            for (auto q : qks) has_k[q & 0xF] = true;
            int ksplit_pairs = 0;
            for (int m = 0; m < 8; ++m) if (has_k[m] && has_k[15 ^ m]) ksplit_pairs++;
            bool has_ksplit = (ksplit_pairs > 0);
            // Also check Strong P if !has_ksplit
            bool has_sp = has_ksplit;
            if (!has_sp) {
                uint32_t full = (1u << gg.n) - 1;
                int sz = (int)qks.size();
                vector<uint32_t> cov(sz);
                for (int i = 0; i < sz; ++i) {
                    uint32_t c = qks[i];
                    for (int u = 0; u < gg.n; ++u) if ((qks[i] >> u) & 1) c |= gg.adj[u];
                    cov[i] = c;
                }
                for (int i = 0; i < sz && !has_sp; ++i)
                    for (int j = i + 1; j < sz; ++j)
                        if ((qks[i] & qks[j]) == 0 && (cov[i] | cov[j]) == full) { has_sp = true; break; }
            }
            int k_types = 0;
            for (int m = 0; m < 16; ++m) if (has_k[m]) k_types++;
            int score = (has_sp ? 1000 : 0) + ksplit_pairs * 100 + (has_k[0] ? 500 : 0) + k_types;
            return {score, has_ksplit, has_sp};
        };

        auto [sc, ks, sp] = eval(g);
        tested++;
        if (!ks) { fail_ksplit++; ce_ks = g; }
        if (!sp) { fail_sp++; ce_sp = g; break; }

        for (int step = 0; step < 150; ++step) {
            Graph ng = g;
            int u = rng() % n, v = rng() % n;
            if (u == v || (u < 4 && v < 4)) continue;
            if (oriented_only) {
                bool uv = (ng.adj[u] >> v) & 1;
                bool vu = (ng.adj[v] >> u) & 1;
                if (uv) { ng.adj[u] &= ~(1u << v); if (rng() % 2) ng.adj[v] |= (1u << u); }
                else if (vu) { ng.adj[v] &= ~(1u << u); if (rng() % 2) ng.adj[u] |= (1u << v); }
                else { if (rng() % 2) ng.adj[u] |= (1u << v); else ng.adj[v] |= (1u << u); }
            } else {
                ng.adj[u] ^= (1u << v);
            }
            if (!is_valid_k(ng, 4)) continue;
            auto [nsc, nks, nsp] = eval(ng);
            tested++;
            if (!nks) { fail_ksplit++; ce_ks = ng; }
            if (!nsp) { fail_sp++; ce_sp = ng; break; }
            if (nsc <= sc || (rng() % 100 < 5)) {
                g = ng; sc = nsc; ks = nks; sp = nsp;
            }
        }
        if (fail_sp > 0) break;
        if (sc < 1500) no_disj_K++;
    }
    cout << "[KSplit |K|=4 " << (oriented_only ? "ori" : (seed_s4star ? "gen-S4*" : "gen"))
         << "] tested=" << tested << " no_disj_K=" << no_disj_K
         << " FAIL_KSPLIT=" << fail_ksplit << " FAIL_SP=" << fail_sp << "\n";
    if (fail_ksplit > 0) {
        cout << "  NO-KSPLIT witness n=" << ce_ks.n << " adj:";
        for (int u = 0; u < ce_ks.n; ++u) cout << " " << ce_ks.adj[u];
        cout << "\n";
    }
    if (fail_sp > 0) {
        cout << "  NO-SP witness n=" << ce_sp.n << " adj:";
        for (int u = 0; u < ce_sp.n; ++u) cout << " " << ce_sp.adj[u];
        cout << "\n";
    }
}

int main() {
    search_ksplit_k4(true, false, 4.0);
    search_ksplit_k4(false, false, 4.0);
    search_ksplit_k4(false, true, 4.0);
    return 0;
}
