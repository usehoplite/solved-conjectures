#include <bits/stdc++.h>
using namespace std;

static inline bool is_acyclic_mask(int n, const uint16_t out_adj[9], int mask) {
    int rem = mask;
    while (rem) {
        int found = 0, m = rem;
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            if ((out_adj[v] & rem) == 0) found |= (1 << v);
        }
        if (!found) return false;
        rem ^= found;
    }
    return true;
}

static inline bool is_2_acyclic(int n, const uint16_t out_adj[9]) {
    int full = (1 << n) - 1;
    int half = 1 << (n - 1);
    for (int sub = 0; sub < half; ++sub) {
        int A = (sub << 1) | 1;
        int B = full ^ A;
        if (is_acyclic_mask(n, out_adj, A) && is_acyclic_mask(n, out_adj, B)) return true;
    }
    return false;
}

static inline bool is_strongly_connected(int n, const uint16_t out_adj[9]) {
    int full = (1 << n) - 1;
    int vis = 1, q = 1;
    while (q) {
        int u = __builtin_ctz(q); q &= q - 1;
        int nxt = out_adj[u] & ~vis;
        vis |= nxt; q |= nxt;
    }
    if (vis != full) return false;
    uint16_t in_adj[9] = {0};
    for (int u = 0; u < n; ++u) {
        int m = out_adj[u];
        while (m) { int v = __builtin_ctz(m); m &= m - 1; in_adj[v] |= (1u << u); }
    }
    vis = 1; q = 1;
    while (q) {
        int u = __builtin_ctz(q); q &= q - 1;
        int nxt = in_adj[u] & ~vis;
        vis |= nxt; q |= nxt;
    }
    return vis == full;
}

static inline bool is_2_connected(int n, const uint16_t out_adj[9]) {
    if (!is_strongly_connected(n, out_adj)) return false;
    for (int rem_v = 0; rem_v < n; ++rem_v) {
        int target = ((1 << n) - 1) ^ (1 << rem_v);
        int start = (rem_v == 0) ? 1 : 0;
        int vis = (1 << start), q = vis;
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            int nxt = (out_adj[u] & target) & ~vis;
            vis |= nxt; q |= nxt;
        }
        if (vis != target) return false;
        uint16_t in_adj[9] = {0};
        for (int u = 0; u < n; ++u) {
            if (u == rem_v) continue;
            int m = out_adj[u] & target;
            while (m) { int v = __builtin_ctz(m); m &= m - 1; in_adj[v] |= (1u << u); }
        }
        vis = (1 << start); q = vis;
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            int nxt = (in_adj[u] & target) & ~vis;
            vis |= nxt; q |= nxt;
        }
        if (vis != target) return false;
    }
    return true;
}

static inline int max_indeg(int n, const uint16_t out_adj[9]) {
    int indeg[9] = {0};
    for (int u = 0; u < n; ++u) {
        int m = out_adj[u];
        while (m) { int v = __builtin_ctz(m); m &= m - 1; indeg[v]++; }
    }
    int mx = 0;
    for (int v = 0; v < n; ++v) mx = max(mx, indeg[v]);
    return mx;
}

static inline bool has_2_cover(int n, const uint16_t out_adj[9]) {
    int full = (1 << n) - 1;
    vector<pair<uint16_t, uint16_t>> qks;
    for (int mask = 1; mask <= full; ++mask) {
        uint16_t nplus = 0;
        bool ok = true;
        int m = mask;
        while (m) {
            int u = __builtin_ctz(m); m &= m - 1;
            if (out_adj[u] & mask) { ok = false; break; }
            nplus |= out_adj[u];
        }
        if (!ok) continue;
        uint16_t nc = mask | nplus;
        uint16_t npp = nc;
        m = nplus;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; npp |= out_adj[u]; }
        if (npp == full) qks.push_back({(uint16_t)mask, nc});
    }
    for (size_t i = 0; i < qks.size(); ++i) {
        for (size_t j = i + 1; j < qks.size(); ++j) {
            if ((qks[i].first & qks[j].first) == 0 && ((qks[i].second | qks[j].second) == full))
                return true;
        }
    }
    return false;
}

uint64_t canonical_code_8(int n, const uint16_t out_adj[9]) {
    uint16_t in_adj[9] = {0};
    for (int u = 0; u < n; ++u) {
        int m = out_adj[u];
        while (m) { int v = __builtin_ctz(m); m &= m - 1; in_adj[v] |= (1u << u); }
    }
    int col[9];
    for (int u = 0; u < n; ++u)
        col[u] = (__builtin_popcount(out_adj[u]) << 4) | __builtin_popcount(in_adj[u]);
    for (int iter = 0; iter < 2; ++iter) {
        vector<pair<uint64_t, int>> sig(n);
        for (int u = 0; u < n; ++u) {
            vector<int> oc, ic;
            for (int v = 0; v < n; ++v) {
                if ((out_adj[u] >> v) & 1) oc.push_back(col[v]);
                if ((in_adj[u] >> v) & 1) ic.push_back(col[v]);
            }
            sort(oc.begin(), oc.end());
            sort(ic.begin(), ic.end());
            uint64_t h = (uint64_t)col[u] * 1000003ULL;
            for (int c : oc) h = h * 1315423911ULL + (uint64_t)(c + 1);
            h ^= 0x9e3779b97f4a7c15ULL;
            for (int c : ic) h = h * 2654435761ULL + (uint64_t)(c + 1);
            sig[u] = {h, u};
        }
        sort(sig.begin(), sig.end());
        int cid = 0;
        for (int i = 0; i < n; ++i) {
            if (i > 0 && sig[i].first != sig[i-1].first) cid++;
            col[sig[i].second] = cid;
        }
    }
    vector<vector<int>> groups(n);
    int maxc = 0;
    for (int u = 0; u < n; ++u) { groups[col[u]].push_back(u); maxc = max(maxc, col[u]); }
    groups.resize(maxc + 1);
    int perm[9];
    uint64_t best = UINT64_MAX;
    function<void(int, int)> dfs = [&](int g, int pos) {
        if (g == (int)groups.size()) {
            int inv[9];
            for (int i = 0; i < n; ++i) inv[perm[i]] = i;
            uint64_t code = 0;
            for (int i = 0; i < n; ++i) {
                int m = out_adj[perm[i]];
                uint8_t nm = 0;
                while (m) { int v = __builtin_ctz(m); m &= m - 1; nm |= (1u << inv[v]); }
                code |= (uint64_t)nm << (8 * i);
            }
            if (code < best) best = code;
            return;
        }
        auto &vec = groups[g];
        sort(vec.begin(), vec.end());
        do {
            for (size_t i = 0; i < vec.size(); ++i) perm[pos + i] = vec[i];
            dfs(g + 1, pos + (int)vec.size());
        } while (next_permutation(vec.begin(), vec.end()));
    };
    dfs(0, 0);
    return best;
}

int main() {
    vector<uint64_t> tourns = {0};
    for (int n = 2; n <= 8; ++n) {
        unordered_set<uint64_t> nxt;
        int np = n - 1;
        for (uint64_t code : tourns) {
            uint16_t base[9] = {0};
            for (int i = 0; i < np; ++i) base[i] = (code >> (8 * i)) & 0xFF;
            for (int mask = 0; mask < (1 << np); ++mask) {
                uint16_t adj[9] = {0};
                for (int i = 0; i < np; ++i) adj[i] = base[i];
                adj[n - 1] = mask;
                for (int i = 0; i < np; ++i) if (!((mask >> i) & 1)) adj[i] |= (1u << (n - 1));
                nxt.insert(canonical_code_8(n, adj));
            }
        }
        tourns.assign(nxt.begin(), nxt.end());
        if (n == 7 || n == 8) {
            unordered_set<uint64_t> vis;
            queue<uint64_t> q;
            for (uint64_t c : tourns) {
                uint16_t adj[9] = {0};
                for (int i = 0; i < n; ++i) adj[i] = (c >> (8 * i)) & 0xFF;
                if (!is_2_acyclic(n, adj)) {
                    if (vis.insert(c).second) q.push(c);
                }
            }
            while (!q.empty()) {
                uint64_t c = q.front(); q.pop();
                uint16_t adj[9] = {0};
                for (int i = 0; i < n; ++i) adj[i] = (c >> (8 * i)) & 0xFF;
                for (int u = 0; u < n; ++u) {
                    int m = adj[u];
                    while (m) {
                        int v = __builtin_ctz(m); m &= m - 1;
                        adj[u] ^= (1u << v);
                        if (!is_2_acyclic(n, adj)) {
                            uint64_t cc = canonical_code_8(n, adj);
                            if (vis.insert(cc).second) q.push(cc);
                        }
                        adj[u] ^= (1u << v);
                    }
                }
            }
            int din3_all = 0, din3_sc = 0, din3_2conn = 0, din3_non2cov = 0;
            for (uint64_t c : vis) {
                uint16_t adj[9] = {0};
                for (int i = 0; i < n; ++i) adj[i] = (c >> (8 * i)) & 0xFF;
                if (max_indeg(n, adj) <= 3) {
                    din3_all++;
                    if (is_strongly_connected(n, adj)) {
                        din3_sc++;
                        if (is_2_connected(n, adj)) din3_2conn++;
                        if (!has_2_cover(n, adj)) din3_non2cov++;
                    }
                }
            }
            cout << "[n=" << n << "] total non2acyc=" << vis.size()
                 << " | Delta^-<=3: all=" << din3_all
                 << " sc=" << din3_sc
                 << " 2conn=" << din3_2conn
                 << " sc_non2cov=" << din3_non2cov << "\n";
        }
    }

    mt19937 rng(12345);
    int sa_non2 = 0, sa_non2_2conn = 0, sa_non2cov = 0;
    vector<array<uint16_t, 9>> non2cov_list;

    array<uint16_t, 9> circ9 = {0};
    for (int i = 0; i < 9; ++i) {
        circ9[i] |= (1u << ((i + 1) % 9));
        circ9[i] |= (1u << ((i + 4) % 9));
        circ9[i] |= (1u << ((i + 6) % 9));
    }
    cout << "[Circ(9,{1,4,6})] 2-acyc=" << is_2_acyclic(9, circ9.data())
         << " 2-conn=" << is_2_connected(9, circ9.data())
         << " 2-Cover=" << has_2_cover(9, circ9.data()) << "\n";

    for (int restart = 0; restart < 200; ++restart) {
        uint16_t cur[9];
        if (restart % 2 == 0) {
            for (int i = 0; i < 9; ++i) cur[i] = circ9[i];
        } else {
            memset(cur, 0, sizeof(cur));
            for (int i = 0; i < 7; ++i) {
                cur[i] |= (1u << ((i + 1) % 7));
                cur[i] |= (1u << ((i + 2) % 7));
                cur[i] |= (1u << ((i + 4) % 7));
            }
            cur[0] ^= (1u << 1); cur[0] |= (1u << 7); cur[7] |= (1u << 1);
            cur[2] ^= (1u << 3); cur[2] |= (1u << 8); cur[8] |= (1u << 3);
            cur[4] |= (1u << 7); cur[5] |= (1u << 7);
            cur[6] |= (1u << 8); cur[7] |= (1u << 8);
        }
        for (int step = 0; step < 500; ++step) {
            uint16_t nxt[9];
            memcpy(nxt, cur, sizeof(cur));
            int u = rng() % 9, v = rng() % 9;
            if (u == v) continue;
            int mode = rng() % 3;
            if (mode == 0) {
                if ((nxt[u] >> v) & 1) nxt[u] ^= (1u << v);
                else if (!((nxt[v] >> u) & 1)) nxt[u] |= (1u << v);
            } else if (mode == 1) {
                if ((nxt[u] >> v) & 1) { nxt[u] ^= (1u << v); nxt[v] |= (1u << u); }
            } else {
                int u2 = rng() % 9, v2 = rng() % 9;
                if (u2 != v2 && ((nxt[u] >> v) & 1) && !((nxt[u2] >> v2) & 1) && !((nxt[v2] >> u2) & 1)) {
                    nxt[u] ^= (1u << v);
                    nxt[u2] |= (1u << v2);
                }
            }
            if (max_indeg(9, nxt) <= 3 && is_strongly_connected(9, nxt)) {
                bool n2 = !is_2_acyclic(9, nxt);
                if (n2 || (rng() % 100 < 15)) {
                    memcpy(cur, nxt, sizeof(cur));
                }
                if (n2) {
                    sa_non2++;
                    if (is_2_connected(9, nxt)) sa_non2_2conn++;
                    if (!has_2_cover(9, nxt)) {
                        sa_non2cov++;
                        if (non2cov_list.size() < 5) {
                            array<uint16_t, 9> a;
                            for (int i = 0; i < 9; ++i) a[i] = nxt[i];
                            non2cov_list.push_back(a);
                        }
                    }
                }
            }
        }
    }
    cout << "[SA n=9 oriented SC Delta^-<=3] non2acyc_hits=" << sa_non2
         << " 2conn_hits=" << sa_non2_2conn
         << " non2cov_hits=" << sa_non2cov << "\n";
    for (size_t i = 0; i < non2cov_list.size(); ++i) {
        cout << "  N9_NON2COV[" << i << "]: [";
        for (int u = 0; u < 9; ++u) cout << (u ? "," : "") << non2cov_list[i][u];
        cout << "]\n";
    }
    return 0;
}
