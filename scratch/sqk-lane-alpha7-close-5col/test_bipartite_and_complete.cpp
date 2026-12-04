#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[24], adj[24];
    Digraph(int n_=0) : n(n_) {
        memset(out, 0, sizeof(out));
        memset(adj, 0, sizeof(adj));
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        adj[u] |= (1u << v);
        adj[v] |= (1u << u);
    }
    void rem_arc(int u, int v) {
        out[u] &= ~(1u << v);
        if (!((out[u] >> v) & 1u) && !((out[v] >> u) & 1u)) {
            adj[u] &= ~(1u << v);
            adj[v] &= ~(1u << u);
        }
    }
    uint32_t N1(uint32_t S) const {
        uint32_t res = S;
        for (uint32_t m = S; m; m &= m - 1) res |= out[__builtin_ctz(m)];
        return res;
    }
    uint32_t N2(uint32_t S) const {
        uint32_t n1 = N1(S), res = n1;
        for (uint32_t m = n1; m; m &= m - 1) res |= out[__builtin_ctz(m)];
        return res;
    }
    void enum_max_qks(uint32_t R_set, uint32_t P, uint32_t X, vector<uint32_t>& qks) const {
        if (P == 0 && X == 0) {
            uint32_t all = (1u << n) - 1;
            if (N2(R_set) == all) qks.push_back(R_set);
            return;
        }
        uint32_t PX = P | X;
        int u = __builtin_ctz(PX);
        uint32_t cand = P & (adj[u] | (1u << u));
        while (cand) {
            int v = __builtin_ctz(cand);
            cand &= ~(1u << v);
            uint32_t non_adj_v = ~adj[v] & ~(1u << v);
            enum_max_qks(R_set | (1u << v), P & non_adj_v, X & non_adj_v, qks);
            P &= ~(1u << v);
            X |= (1u << v);
        }
    }
    bool is_bipartite(uint32_t R) const {
        int col[24];
        memset(col, -1, sizeof(col));
        for (int s = 0; s < n; s++) {
            if (!((R >> s) & 1u) || col[s] != -1) continue;
            queue<int> q; q.push(s); col[s] = 0;
            while (!q.empty()) {
                int u = q.front(); q.pop();
                uint32_t nb = adj[u] & R;
                for (uint32_t m = nb; m; m &= m - 1) {
                    int v = __builtin_ctz(m);
                    if (col[v] == -1) { col[v] = 1 - col[u]; q.push(v); }
                    else if (col[v] == col[u]) return false;
                }
            }
        }
        return true;
    }
    bool has_out_kernel(uint32_t W) const {
        function<bool(uint32_t, uint32_t)> dfs = [&](uint32_t uncovered, uint32_t avail) -> bool {
            if (uncovered == 0) return true;
            if (avail == 0) return false;
            int best_cnt = 99; uint32_t best_dom = 0;
            for (uint32_t m = uncovered; m; m &= m - 1) {
                int u = __builtin_ctz(m);
                uint32_t dom = 0;
                if ((avail >> u) & 1u) dom |= (1u << u);
                for (uint32_t a = avail; a; a &= a - 1) {
                    int v = __builtin_ctz(a);
                    if ((out[v] >> u) & 1u) dom |= (1u << v);
                }
                int c = __builtin_popcount(dom);
                if (c == 0) return false;
                if (c < best_cnt) { best_cnt = c; best_dom = dom; if (c == 1) break; }
            }
            for (uint32_t d = best_dom; d; d &= d - 1) {
                int v = __builtin_ctz(d);
                if (dfs(uncovered & ~(out[v] | (1u << v)), avail & ~adj[v] & ~(1u << v))) return true;
            }
            return false;
        };
        return dfs(W, W);
    }
    bool is_out_kp_exact(uint32_t R) const {
        int k = __builtin_popcount(R);
        if (k <= 2) return true;
        int verts[24], cnt = 0;
        for (int i = 0; i < n; i++) if ((R >> i) & 1u) verts[cnt++] = i;
        for (uint32_t sub = 1; sub < (1u << cnt); sub++) {
            if (__builtin_popcount(sub) < 3) continue;
            uint32_t W = 0;
            for (int b = 0; b < cnt; b++) if ((sub >> b) & 1u) W |= (1u << verts[b]);
            if (!has_out_kernel(W)) return false;
        }
        return true;
    }
};

int main() {
    mt19937 rng(7777);
    // Test Bipartite Remainder and Min-Remainder Out-KP on 5-colorable (n=10,12,14, sparse p=75%)
    for (int n : {10, 12, 14}) {
        int fail_bip = 0, fail_minrem_okp = 0, min_bip = 9999;
        Digraph wit_bip(n); bool got_bip = false;
        vector<int> col(n);
        for (int i = 0; i < n; i++) col[i] = i % 5;
        for (int run = 0; run < 25; run++) {
            Digraph H(n);
            for (int u = 0; u < n; u++) for (int v = u + 1; v < n; v++) {
                if (col[u] == col[v]) continue;
                if (rng() % 100 >= 75) continue;
                if (rng() % 2) H.add_arc(u, v); else H.add_arc(v, u);
            }
            auto eval = [&](const Digraph& G) -> pair<int, bool> {
                vector<uint32_t> qks;
                uint32_t all = (1u << n) - 1;
                G.enum_max_qks(0, all, 0, qks);
                int bip = 0;
                int min_rsz = 99;
                for (uint32_t S : qks) {
                    uint32_t rem = all & ~G.N1(S);
                    if (G.is_bipartite(rem)) bip++;
                    min_rsz = min(min_rsz, __builtin_popcount(rem));
                }
                bool minrem_ok = false;
                for (uint32_t S : qks) {
                    uint32_t rem = all & ~G.N1(S);
                    if (__builtin_popcount(rem) == min_rsz) {
                        if (__builtin_popcount(rem) <= 10 && G.is_out_kp_exact(rem)) { minrem_ok = true; break; }
                    }
                }
                return {bip, minrem_ok};
            };
            auto [bip, mok] = eval(H);
            for (int st = 0; st < 300; st++) {
                int u = rng() % n, v = rng() % n;
                if (u == v || col[u] == col[v]) continue;
                Digraph H2 = H;
                int act = rng() % 3;
                if (act == 0) { H2.rem_arc(u, v); H2.rem_arc(v, u); }
                else if (act == 1) { H2.add_arc(u, v); H2.rem_arc(v, u); }
                else { H2.add_arc(v, u); H2.rem_arc(u, v); }
                auto [bip2, mok2] = eval(H2);
                if (bip2 <= bip || (rng() % 25 == 0)) {
                    H = H2; bip = bip2; mok = mok2;
                    if (bip == 0) { fail_bip++; if (!got_bip) { wit_bip = H; got_bip = true; } }
                    if (!mok) fail_minrem_okp++;
                    min_bip = min(min_bip, bip);
                }
            }
        }
        cout << "5-col n=" << n << " | fail_BIP=" << fail_bip << " min_BIP=" << min_bip
             << " fail_MinRemOKP=" << fail_minrem_okp << endl;
        if (got_bip) {
            cout << "  WITNESS BIP FAIL (n=" << n << "): ";
            for (int u = 0; u < n; u++) cout << wit_bip.out[u] << " ";
            cout << endl;
        }
    }

    // Also test Bipartite Remainder on 5-colorable COMPLETE (should be 0 by Theorem 2A!)
    // Wait: what about 6-colorable non-complete?
    {
        int n = 12, fail_bip = 0, min_bip = 9999;
        vector<int> col(n);
        for (int i = 0; i < n; i++) col[i] = i % 6;
        for (int run = 0; run < 20; run++) {
            Digraph H(n);
            for (int u = 0; u < n; u++) for (int v = u + 1; v < n; v++) {
                if (col[u] == col[v]) continue;
                if (rng() % 100 >= 75) continue;
                if (rng() % 2) H.add_arc(u, v); else H.add_arc(v, u);
            }
            auto eval = [&](const Digraph& G) {
                vector<uint32_t> qks;
                uint32_t all = (1u << n) - 1;
                G.enum_max_qks(0, all, 0, qks);
                int bip = 0;
                for (uint32_t S : qks) if (G.is_bipartite(all & ~G.N1(S))) bip++;
                return bip;
            };
            int bip = eval(H);
            for (int st = 0; st < 300; st++) {
                int u = rng() % n, v = rng() % n;
                if (u == v || col[u] == col[v]) continue;
                Digraph H2 = H;
                int act = rng() % 3;
                if (act == 0) { H2.rem_arc(u, v); H2.rem_arc(v, u); }
                else if (act == 1) { H2.add_arc(u, v); H2.rem_arc(v, u); }
                else { H2.add_arc(v, u); H2.rem_arc(u, v); }
                int bip2 = eval(H2);
                if (bip2 <= bip || (rng() % 25 == 0)) {
                    H = H2; bip = bip2;
                    if (bip == 0) fail_bip++;
                    min_bip = min(min_bip, bip);
                }
            }
        }
        cout << "6-col n=12 sparse | fail_BIP=" << fail_bip << " min_BIP=" << min_bip << endl;
    }
    return 0;
}
