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

bool is_valid_k(const Graph& g, int ksz, bool require_irred) {
    uint32_t K = (1u << ksz) - 1;
    for (int i = 0; i < ksz; ++i) if (g.adj[i] & K) return false;
    uint32_t cov = K;
    for (int i = 0; i < ksz; ++i) cov |= g.adj[i];
    if (cov != ((1u << g.n) - 1)) return false;
    uint32_t has_in = 0;
    for (int u = 0; u < g.n; ++u) has_in |= g.adj[u];
    if (has_in != ((1u << g.n) - 1)) return false;
    if (require_irred) {
        for (int i = 0; i < ksz; ++i) {
            uint32_t others = 0;
            for (int j = 0; j < ksz; ++j) if (j != i) others |= g.adj[j];
            if ((g.adj[i] & ~others) == 0) return false;
        }
    }
    return true;
}

void test_irred_k4(bool oriented_only, double sec) {
    mt19937 rng(oriented_only ? 4001 : 4002);
    auto t0 = chrono::steady_clock::now();
    long long tested = 0, fail_ksplit = 0, fail_sp = 0;
    Graph ce_ks{};
    while (chrono::duration<double>(chrono::steady_clock::now() - t0).count() < sec) {
        int n = 8 + (rng() % 5);
        Graph g; g.n = n; memset(g.adj, 0, sizeof(g.adj));
        for (int i = 0; i < 4; ++i) {
            g.adj[4 + i] |= (1u << i);
            if (!oriented_only) g.adj[i] |= (1u << (4 + i));
            else g.adj[i] |= (1u << (4 + (i + 1) % 4));
        }
        g.adj[4] |= (1u << 5); g.adj[5] |= (1u << 6); g.adj[6] |= (1u << 4);
        for (int u = 8; u < n; ++u) {
            g.adj[rng() % 4] |= (1u << u);
        }
        for (int u = 4; u < n; ++u)
            for (int v = u + 1; v < n; ++v) {
                if (u <= 6 && v <= 6) continue;
                int r = rng() % 4;
                if (r == 0) g.adj[u] |= (1u << v);
                else if (r == 1) g.adj[v] |= (1u << u);
                else if (r == 2 && !oriented_only) { g.adj[u] |= (1u << v); g.adj[v] |= (1u << u); }
            }
        if (!is_valid_k(g, 4, true)) continue;
        auto eval = [&](const Graph& gg) -> tuple<int, bool, bool> {
            auto qks = get_qks(gg);
            bool has_k[16] = {};
            for (auto q : qks) has_k[q & 0xF] = true;
            int ksp = 0;
            for (int m = 0; m < 8; ++m) if (has_k[m] && has_k[15 ^ m]) ksp++;
            bool has_ks = (ksp > 0);
            bool has_sp = has_ks;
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
            return {(has_sp ? 1000 : 0) + ksp * 100 + (has_k[0] ? 500 : 0), has_ks, has_sp};
        };
        auto [sc, ks, sp] = eval(g);
        tested++;
        if (!ks) { fail_ksplit++; ce_ks = g; }
        if (!sp) { fail_sp++; break; }
        for (int step = 0; step < 120; ++step) {
            Graph ng = g;
            int u = rng() % n, v = rng() % n;
            if (u == v || (u < 4 && v < 4)) continue;
            if (oriented_only) {
                bool uv = (ng.adj[u] >> v) & 1, vu = (ng.adj[v] >> u) & 1;
                if (uv) { ng.adj[u] &= ~(1u << v); if (rng() % 2) ng.adj[v] |= (1u << u); }
                else if (vu) { ng.adj[v] &= ~(1u << u); if (rng() % 2) ng.adj[u] |= (1u << v); }
                else { if (rng() % 2) ng.adj[u] |= (1u << v); else ng.adj[v] |= (1u << u); }
            } else ng.adj[u] ^= (1u << v);
            if (!is_valid_k(ng, 4, true)) continue;
            auto [nsc, nks, nsp] = eval(ng);
            tested++;
            if (!nks) { fail_ksplit++; ce_ks = ng; }
            if (!nsp) { fail_sp++; break; }
            if (nsc <= sc || (rng() % 100 < 5)) { g = ng; sc = nsc; }
        }
        if (fail_sp > 0) break;
    }
    cout << "[Irred |K|=4 " << (oriented_only ? "ori" : "gen")
         << "] tested=" << tested << " FAIL_KSPLIT=" << fail_ksplit << " FAIL_SP=" << fail_sp << "\n";
    if (fail_ksplit > 0) {
        cout << "  IRRED NO-KSPLIT n=" << ce_ks.n << " adj:";
        for (int u = 0; u < ce_ks.n; ++u) cout << " " << ce_ks.adj[u];
        cout << "\n";
    }
}

void test_sp_k(int ksz, bool oriented_only, double sec) {
    mt19937 rng(5000 + ksz * 10 + (oriented_only ? 1 : 0));
    auto t0 = chrono::steady_clock::now();
    long long tested = 0, fail_sp = 0;
    Graph ce{};
    while (chrono::duration<double>(chrono::steady_clock::now() - t0).count() < sec) {
        int n = 2 * ksz + (rng() % 3);
        if (n > 14) n = 14;
        Graph g; g.n = n; memset(g.adj, 0, sizeof(g.adj));
        for (int i = 0; i < ksz; ++i) {
            g.adj[ksz + i] |= (1u << i);
            if (!oriented_only) g.adj[i] |= (1u << (ksz + i));
            else g.adj[i] |= (1u << (ksz + (i + 1) % ksz));
        }
        for (int u = 2 * ksz; u < n; ++u) g.adj[rng() % ksz] |= (1u << u);
        // Put a tournament/semicomplete on ksz..2*ksz-1
        for (int u = ksz; u < n; ++u)
            for (int v = u + 1; v < n; ++v) {
                int r = rng() % (oriented_only ? 2 : 3);
                if (r == 0) g.adj[u] |= (1u << v);
                else if (r == 1) g.adj[v] |= (1u << u);
                else { g.adj[u] |= (1u << v); g.adj[v] |= (1u << u); }
            }
        if (!is_valid_k(g, ksz, false)) continue;
        auto eval = [&](const Graph& gg) -> pair<int, bool> {
            auto qks = get_qks(gg);
            uint32_t full = (1u << gg.n) - 1;
            int sz = (int)qks.size();
            vector<uint32_t> cov(sz);
            for (int i = 0; i < sz; ++i) {
                uint32_t c = qks[i];
                for (int u = 0; u < gg.n; ++u) if ((qks[i] >> u) & 1) c |= gg.adj[u];
                cov[i] = c;
            }
            int sp_cnt = 0, disj_cnt = 0;
            for (int i = 0; i < sz; ++i)
                for (int j = i + 1; j < sz; ++j)
                    if ((qks[i] & qks[j]) == 0) {
                        disj_cnt++;
                        if ((cov[i] | cov[j]) == full) sp_cnt++;
                    }
            return {sp_cnt * 100 + min(disj_cnt, 99), sp_cnt > 0};
        };
        auto [sc, sp] = eval(g);
        tested++;
        if (!sp) { fail_sp++; ce = g; break; }
        for (int step = 0; step < 80; ++step) {
            Graph ng = g;
            int u = rng() % n, v = rng() % n;
            if (u == v || (u < ksz && v < ksz)) continue;
            if (oriented_only) {
                bool uv = (ng.adj[u] >> v) & 1, vu = (ng.adj[v] >> u) & 1;
                if (uv) { ng.adj[u] &= ~(1u << v); if (rng() % 2) ng.adj[v] |= (1u << u); }
                else if (vu) { ng.adj[v] &= ~(1u << u); if (rng() % 2) ng.adj[u] |= (1u << v); }
                else { if (rng() % 2) ng.adj[u] |= (1u << v); else ng.adj[v] |= (1u << u); }
            } else ng.adj[u] ^= (1u << v);
            if (!is_valid_k(ng, ksz, false)) continue;
            auto [nsc, nsp] = eval(ng);
            tested++;
            if (!nsp) { fail_sp++; ce = ng; break; }
            if (nsc <= sc || (rng() % 100 < 5)) { g = ng; sc = nsc; }
        }
        if (fail_sp > 0) break;
    }
    cout << "[SP |K|=" << ksz << " " << (oriented_only ? "ori" : "gen")
         << "] tested=" << tested << " FAIL_SP=" << fail_sp << "\n";
    if (fail_sp > 0) {
        cout << "  NO-SP WITNESS n=" << ce.n << " adj:";
        for (int u = 0; u < ce.n; ++u) cout << " " << ce.adj[u];
        cout << "\n";
    }
}

int main() {
    test_irred_k4(true, 3.0);
    test_irred_k4(false, 3.0);
    test_sp_k(5, true, 3.0);
    test_sp_k(5, false, 3.0);
    test_sp_k(6, true, 3.0);
    test_sp_k(6, false, 3.0);
    return 0;
}
