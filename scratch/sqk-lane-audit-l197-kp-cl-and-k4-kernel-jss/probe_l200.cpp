#include <bits/stdc++.h>
using namespace std;

bool has_kernel_small(int n, const uint8_t adj[6]) {
    int full = (1 << n) - 1;
    for (int mask = 1; mask <= full; ++mask) {
        bool ok = true;
        int cov = mask;
        for (int u = 0; u < n; ++u) {
            if ((mask >> u) & 1) {
                if (adj[u] & mask) { ok = false; break; }
                cov |= adj[u];
            }
        }
        if (ok && cov == full) return true;
    }
    return false;
}

bool has_weak_2is_cover_small(int n, const uint8_t adj[6]) {
    int full = (1 << n) - 1;
    uint8_t is_masks[64], is_cov[64];
    int cnt = 0;
    for (int mask = 0; mask <= full; ++mask) {
        bool ok = true;
        uint8_t cov = mask;
        for (int u = 0; u < n; ++u) {
            if ((mask >> u) & 1) {
                if (adj[u] & mask) { ok = false; break; }
                cov |= adj[u];
            }
        }
        if (ok) {
            is_masks[cnt] = mask;
            is_cov[cnt] = cov;
            cnt++;
        }
    }
    for (int i = 0; i < cnt; ++i) {
        for (int j = i; j < cnt; ++j) {
            if ((is_masks[i] & is_masks[j]) == 0 && (is_cov[i] | is_cov[j]) == full) {
                return true;
            }
        }
    }
    return false;
}

void run_exh_weak2is() {
    for (int n : {4, 5, 6}) {
        int max_deg = n - 4;
        vector<uint8_t> choices[6];
        for (int u = 0; u < n; ++u) {
            for (int m = 0; m < (1 << n); ++m) {
                if ((m >> u) & 1) continue;
                if (__builtin_popcount(m) <= max_deg) {
                    choices[u].push_back(m);
                }
            }
        }
        long long total = 1;
        for (int u = 0; u < n; ++u) total *= choices[u].size();
        long long kernelless = 0, fail_weak2 = 0;
        uint8_t adj[6];
        auto dfs = [&](auto&& self, int u) -> void {
            if (u == n) {
                if (!has_kernel_small(n, adj)) {
                    kernelless++;
                    if (!has_weak_2is_cover_small(n, adj)) {
                        fail_weak2++;
                    }
                }
                return;
            }
            for (uint8_t m : choices[u]) {
                adj[u] = m;
                self(self, u + 1);
            }
        };
        dfs(dfs, 0);
        cout << "[Exh Weak-2-IS-Cover n=" << n << "] Delta+<=" << max_deg
             << " checked=" << total << " kernel-less=" << kernelless
             << " FAIL_Weak2IS=" << fail_weak2 << "\n";
    }
}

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

bool check_strong_p(const Graph& g, const vector<uint32_t>& qks, int& disj_pairs) {
    uint32_t full = (1u << g.n) - 1;
    int m = (int)qks.size();
    vector<uint32_t> cov(m);
    for (int i = 0; i < m; ++i) {
        uint32_t c = qks[i];
        for (int u = 0; u < g.n; ++u) if ((qks[i] >> u) & 1) c |= g.adj[u];
        cov[i] = c;
    }
    disj_pairs = 0;
    for (int i = 0; i < m; ++i) {
        for (int j = i + 1; j < m; ++j) {
            if ((qks[i] & qks[j]) == 0) {
                disj_pairs++;
                if ((cov[i] | cov[j]) == full) return true;
            }
        }
    }
    return false;
}

bool is_valid_k4(const Graph& g) {
    uint32_t K = 0xF;
    for (int i = 0; i < 4; ++i) if (g.adj[i] & K) return false;
    uint32_t cov = K;
    for (int i = 0; i < 4; ++i) cov |= g.adj[i];
    if (cov != ((1u << g.n) - 1)) return false;
    uint32_t has_in = 0;
    for (int u = 0; u < g.n; ++u) has_in |= g.adj[u];
    return has_in == ((1u << g.n) - 1);
}

void run_sa_k4(bool oriented_only, double time_limit_sec) {
    mt19937 rng(oriented_only ? 2001 : 2002);
    auto t0 = chrono::steady_clock::now();
    long long tested = 0, no_disj_from_K = 0, fail_sp = 0;
    int min_disj_sp_pairs = 1e9;
    Graph best_g{};
    int best_qks_cnt = 0;

    while (true) {
        double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        if (el >= time_limit_sec) break;

        int n = 8 + (rng() % 5);
        Graph g;
        g.n = n;
        memset(g.adj, 0, sizeof(g.adj));
        int a[4] = {4, 5, 6, 7};
        for (int i = 0; i < 4; ++i) g.adj[a[i]] |= (1u << i);
        g.adj[a[0]] |= (1u << a[1]);
        g.adj[a[1]] |= (1u << a[2]);
        g.adj[a[2]] |= (1u << a[0]);
        for (int u = 4; u < n; ++u) {
            int kcnt = 1 + (rng() % 3);
            for (int t = 0; t < kcnt; ++t) {
                int k = rng() % 4;
                if (oriented_only && ((g.adj[u] >> k) & 1)) continue;
                g.adj[k] |= (1u << u);
            }
            if (!(((g.adj[0]|g.adj[1]|g.adj[2]|g.adj[3]) >> u) & 1)) {
                int k = rng() % 4;
                if (oriented_only && ((g.adj[u] >> k) & 1)) k = (k + 1) % 4;
                g.adj[k] |= (1u << u);
            }
        }
        for (int u = 4; u < n; ++u) {
            for (int v = u + 1; v < n; ++v) {
                if (u <= 6 && v <= 6) continue;
                int r = rng() % 4;
                if (r == 0) g.adj[u] |= (1u << v);
                else if (r == 1) g.adj[v] |= (1u << u);
                else if (r == 2 && !oriented_only) { g.adj[u] |= (1u << v); g.adj[v] |= (1u << u); }
            }
        }
        if (!is_valid_k4(g)) continue;
        auto eval = [&](const Graph& gg) -> pair<int, int> {
            auto qks = get_qks(gg);
            int disj = 0;
            bool sp = check_strong_p(gg, qks, disj);
            int qk_disj_K = 0;
            for (auto q : qks) if ((q & 0xF) == 0) qk_disj_K++;
            int score = (sp ? 1000 : 0) + qk_disj_K * 50 + min(disj, 500);
            return {score, sp ? 1 : 0};
        };
        auto cur_e = eval(g);
        tested++;
        if (cur_e.second == 0) {
            fail_sp++;
            best_g = g;
            break;
        }
        for (int step = 0; step < 120; ++step) {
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
            if (!is_valid_k4(ng)) continue;
            auto ne = eval(ng);
            tested++;
            if (ne.second == 0) {
                fail_sp++;
                best_g = ng;
                break;
            }
            if (ne.first <= cur_e.first || (rng() % 100 < 5)) {
                g = ng;
                cur_e = ne;
            }
        }
        if (fail_sp > 0) break;
        if (cur_e.first < 1050) no_disj_from_K++;
        if (cur_e.first < min_disj_sp_pairs) {
            min_disj_sp_pairs = cur_e.first;
            best_g = g;
            best_qks_cnt = (int)get_qks(g).size();
        }
    }
    cout << "[SA |K|=4 " << (oriented_only ? "oriented" : "general")
         << "] tested=" << tested << " no_disj_K_restarts=" << no_disj_from_K
         << " FAIL_SP=" << fail_sp << " min_score=" << min_disj_sp_pairs
         << " best_n=" << best_g.n << " best_qks=" << best_qks_cnt << "\n";
    if (fail_sp > 0) {
        cout << "  COUNTEREXAMPLE FOUND! n=" << best_g.n << "\n  adj:";
        for (int u = 0; u < best_g.n; ++u) cout << " " << best_g.adj[u];
        cout << "\n";
    }
}

int main() {
    run_exh_weak2is();
    run_sa_k4(true, 6.0);
    run_sa_k4(false, 6.0);
    return 0;
}
