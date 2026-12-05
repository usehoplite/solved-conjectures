#include <bits/stdc++.h>
using namespace std;

struct Graph { int n; uint32_t adj[16]; };

vector<uint32_t> get_qks(const Graph& g) {
    int n = g.n; uint32_t full = (1u << n) - 1;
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
        if (!((ban >> idx) & 1) && (g.adj[idx] & cur) == 0)
            self(self, idx + 1, cur | (1u << idx), ban | g.adj[idx]);
    };
    bt(bt, 0, 0, 0);
    return qks;
}

bool is_valid_disjA_k4(const Graph& g) {
    uint32_t K = 0xF;
    for (int i = 0; i < 4; ++i) if (g.adj[i] & K) return false;
    uint32_t cov = K;
    for (int i = 0; i < 4; ++i) cov |= g.adj[i];
    if (cov != ((1u << g.n) - 1)) return false;
    uint32_t has_in = 0;
    for (int u = 0; u < g.n; ++u) has_in |= g.adj[u];
    if (has_in != ((1u << g.n) - 1)) return false;
    // Check A_0..A_3 pairwise disjoint: each u >= 4 has at most 1 out-arc to K
    for (int u = 4; u < g.n; ++u) {
        if (__builtin_popcount(g.adj[u] & K) > 1) return false;
    }
    return true;
}

void run(bool ori, double sec) {
    mt19937 rng(ori ? 6001 : 6002);
    auto t0 = chrono::steady_clock::now();
    long long tested = 0, no_disj_K = 0, fail_ksplit = 0;
    Graph ce{};
    while (chrono::duration<double>(chrono::steady_clock::now() - t0).count() < sec) {
        int n = 8 + (rng() % 5);
        Graph g; g.n = n; memset(g.adj, 0, sizeof(g.adj));
        for (int i = 0; i < 4; ++i) g.adj[4 + i] |= (1u << i);
        g.adj[4] |= (1u << 5); g.adj[5] |= (1u << 6); g.adj[6] |= (1u << 4);
        for (int u = 4; u < n; ++u) {
            int k = rng() % 4;
            if (ori && ((g.adj[u] >> k) & 1)) k = (k + 1) % 4;
            g.adj[k] |= (1u << u);
        }
        for (int u = 4; u < n; ++u)
            for (int v = u + 1; v < n; ++v) {
                if (u <= 6 && v <= 6) continue;
                int r = rng() % 4;
                if (r == 0) g.adj[u] |= (1u << v);
                else if (r == 1) g.adj[v] |= (1u << u);
                else if (r == 2 && !ori) { g.adj[u] |= (1u << v); g.adj[v] |= (1u << u); }
            }
        if (!is_valid_disjA_k4(g)) continue;
        auto eval = [&](const Graph& gg) -> pair<int, bool> {
            auto qks = get_qks(gg);
            bool has_k[16] = {};
            for (auto q : qks) has_k[q & 0xF] = true;
            int ksp = 0;
            for (int m = 0; m < 8; ++m) if (has_k[m] && has_k[15 ^ m]) ksp++;
            int kt = 0; for (int m = 0; m < 16; ++m) if (has_k[m]) kt++;
            return {ksp * 100 + (has_k[0] ? 500 : 0) + kt, ksp > 0};
        };
        auto [sc, ks] = eval(g);
        tested++;
        if (!ks) { fail_ksplit++; ce = g; break; }
        for (int step = 0; step < 120; ++step) {
            Graph ng = g;
            int u = rng() % n, v = rng() % n;
            if (u == v || (u < 4 && v < 4)) continue;
            if (ori) {
                bool uv = (ng.adj[u] >> v) & 1, vu = (ng.adj[v] >> u) & 1;
                if (uv) { ng.adj[u] &= ~(1u << v); if (rng() % 2) ng.adj[v] |= (1u << u); }
                else if (vu) { ng.adj[v] &= ~(1u << u); if (rng() % 2) ng.adj[u] |= (1u << v); }
                else { if (rng() % 2) ng.adj[u] |= (1u << v); else ng.adj[v] |= (1u << u); }
            } else ng.adj[u] ^= (1u << v);
            if (!is_valid_disjA_k4(ng)) continue;
            auto [nsc, nks] = eval(ng);
            tested++;
            if (!nks) { fail_ksplit++; ce = ng; break; }
            if (nsc <= sc || (rng() % 100 < 5)) { g = ng; sc = nsc; }
        }
        if (fail_ksplit > 0) break;
        if (sc < 500) no_disj_K++;
    }
    cout << "[Disj-A |K|=4 " << (ori ? "ori" : "gen")
         << "] tested=" << tested << " no_disj_K=" << no_disj_K
         << " FAIL_KSPLIT=" << fail_ksplit << "\n";
    if (fail_ksplit > 0) {
        cout << "  DISJ-A NO-KSPLIT n=" << ce.n << " adj:";
        for (int u = 0; u < ce.n; ++u) cout << " " << ce.adj[u];
        cout << "\n";
    }
}

int main() {
    run(true, 4.0);
    run(false, 4.0);
    return 0;
}
