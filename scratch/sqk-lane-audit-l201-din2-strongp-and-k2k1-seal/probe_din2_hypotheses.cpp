#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[20], in_adj[20], adj[20];
};

inline uint32_t closed_out(const Digraph &D, uint32_t S) {
    uint32_t res = S, x = S;
    while (x) { int u = __builtin_ctz(x); x &= x - 1; res |= D.out[u]; }
    return res;
}
inline uint32_t reach2(const Digraph &D, uint32_t S) {
    return closed_out(D, closed_out(D, S));
}

Digraph build_from_in(int n, const vector<pair<int,int>> &ins) {
    Digraph D; D.n = n;
    memset(D.out, 0, sizeof(D.out));
    memset(D.in_adj, 0, sizeof(D.in_adj));
    memset(D.adj, 0, sizeof(D.adj));
    for (int v = 0; v < n; v++) {
        int us[2] = {ins[v].first, ins[v].second};
        for (int u : us) {
            if (u >= 0 && u != v) {
                D.in_adj[v] |= (1u << u);
                D.out[u] |= (1u << v);
                D.adj[u] |= (1u << v);
                D.adj[v] |= (1u << u);
            }
        }
    }
    return D;
}

// Check if a digraph D[U] with Delta^- <= 1 has an odd directed cycle
bool has_odd_cycle_din1(const Digraph &D, uint32_t U) {
    int n = D.n;
    int state[20] = {0}, depth[20] = {0};
    // In Delta^- <= 1, follow unique in-neighbor backwards inside U
    for (int s = 0; s < n; s++) {
        if (!(U & (1u << s)) || state[s]) continue;
        int cur = s, d = 1;
        vector<int> path;
        while (cur != -1 && !state[cur]) {
            state[cur] = 1;
            depth[cur] = d++;
            path.push_back(cur);
            uint32_t inU = D.in_adj[cur] & U;
            if (!inU) cur = -1;
            else cur = __builtin_ctz(inU);
        }
        if (cur != -1 && state[cur] == 1) {
            int clen = d - depth[cur];
            if (clen % 2 == 1) return true;
        }
        for (int v : path) state[v] = 2;
    }
    return false;
}

int main() {
    mt19937 rng(20261207);
    int total = 0;
    int fail_every_max_qk_pairs = 0;
    int fail_exists_odd_free_U = 0;
    int fail_exists_min_qk_pairs = 0;

    for (int n = 5; n <= 11; n++) {
        int trials = (n <= 9) ? 400 : 150;
        for (int t = 0; t < trials; t++) {
            vector<pair<int,int>> ins(n);
            for (int v = 0; v < n; v++) {
                int u1 = rng() % n;
                while (u1 == v) u1 = rng() % n;
                int u2 = (t % 3 == 0 && rng() % 4 == 0) ? -1 : rng() % n;
                while (u2 == v || u2 == u1) u2 = rng() % n;
                ins[v] = {u1, u2};
            }
            Digraph D = build_from_in(n, ins);
            uint32_t all = (1u << n) - 1;
            uint32_t r2[20];
            for (int i = 0; i < n; i++) r2[i] = reach2(D, 1u << i);
            uint32_t suf[21] = {0};
            for (int i = n - 1; i >= 0; i--) suf[i] = suf[i + 1] | r2[i];

            vector<pair<uint32_t, uint32_t>> qks;
            function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t Q, uint32_t ban, uint32_t cov2) {
                if ((cov2 | suf[idx]) != all) return;
                if (idx == n) {
                    if (cov2 == all) qks.push_back({Q, closed_out(D, Q)});
                    return;
                }
                if (!(ban & (1u << idx))) dfs(idx + 1, Q | (1u << idx), ban | D.adj[idx], cov2 | r2[idx]);
                dfs(idx + 1, Q, ban, cov2);
            };
            dfs(0, 0, 0, 0);
            total++;

            // Check Hyp A: does EVERY maximal-IS QK have a Strong P partner?
            bool all_max_pair = true;
            bool some_odd_free_U = false;
            for (int i = 0; i < (int)qks.size(); i++) {
                uint32_t q1 = qks[i].first, c1 = qks[i].second;
                uint32_t U = all & ~c1;
                if (!has_odd_cycle_din1(D, U)) some_odd_free_U = true;
                // Is q1 maximal IS?
                uint32_t ban = q1;
                uint32_t x = q1;
                while (x) { int u = __builtin_ctz(x); x &= x - 1; ban |= D.adj[u]; }
                if (ban == all) {
                    bool has_partner = false;
                    for (int j = 0; j < (int)qks.size(); j++) {
                        if (!(q1 & qks[j].first) && ((c1 | qks[j].second) == all)) {
                            has_partner = true; break;
                        }
                    }
                    if (!has_partner) { all_max_pair = false; }
                }
            }
            if (!all_max_pair) fail_every_max_qk_pairs++;
            if (!some_odd_free_U) fail_exists_odd_free_U++;
        }
    }
    cout << "Total tested: " << total << "\n";
    cout << "Hyp A (EVERY maximal-IS QK has Strong P partner) fails: " << fail_every_max_qk_pairs << "/" << total << "\n";
    cout << "Hyp B (EXISTS QK with odd-cycle-free D[U]) fails: " << fail_exists_odd_free_U << "/" << total << "\n";
    return 0;
}
