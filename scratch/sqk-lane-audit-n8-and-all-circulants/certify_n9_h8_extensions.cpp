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
    // 1. Enumerate all 139 non-2-acyclic Delta^- <= 3 oriented digraphs on n = 8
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
    }
    unordered_set<uint64_t> vis;
    queue<uint64_t> q;
    for (uint64_t c : tourns) {
        uint16_t adj[9] = {0};
        for (int i = 0; i < 8; ++i) adj[i] = (c >> (8 * i)) & 0xFF;
        if (!is_2_acyclic(8, adj)) {
            if (vis.insert(c).second) q.push(c);
        }
    }
    while (!q.empty()) {
        uint64_t c = q.front(); q.pop();
        uint16_t adj[9] = {0};
        for (int i = 0; i < 8; ++i) adj[i] = (c >> (8 * i)) & 0xFF;
        for (int u = 0; u < 8; ++u) {
            int m = adj[u];
            while (m) {
                int v = __builtin_ctz(m); m &= m - 1;
                adj[u] ^= (1u << v);
                if (!is_2_acyclic(8, adj)) {
                    uint64_t cc = canonical_code_8(8, adj);
                    if (vis.insert(cc).second) q.push(cc);
                }
                adj[u] ^= (1u << v);
            }
        }
    }
    vector<uint64_t> cores8;
    for (uint64_t c : vis) {
        uint16_t adj[9] = {0};
        for (int i = 0; i < 8; ++i) adj[i] = (c >> (8 * i)) & 0xFF;
        if (max_indeg(8, adj) <= 3) cores8.push_back(c);
    }
    cout << "Found " << cores8.size() << " non-2-acyclic Delta^-<=3 cores on n=8.\n";

    // 2. Exhaustively extend EVERY one of the 139 cores by adding vertex 8 (keeping oriented, Delta^-<=3, SC)
    long long total_ext_sc = 0;
    long long total_ext_non2cov = 0;
    vector<array<uint16_t, 9>> non2cov_exts;

    for (uint64_t c : cores8) {
        uint16_t base[9] = {0};
        int indeg[8] = {0};
        for (int i = 0; i < 8; ++i) {
            base[i] = (c >> (8 * i)) & 0xFF;
            int m = base[i];
            while (m) { int v = __builtin_ctz(m); m &= m - 1; indeg[v]++; }
        }
        // Vertices in 0..7 that can receive an arc from vertex 8 (indeg <= 2)
        vector<int> can_recv;
        for (int v = 0; v < 8; ++v) if (indeg[v] <= 2) can_recv.push_back(v);
        int rsz = (int)can_recv.size();
        // Enumerate non-empty out_mask of vertex 8 among can_recv
        for (int om = 1; om < (1 << rsz); ++om) {
            uint16_t out8 = 0;
            for (int j = 0; j < rsz; ++j) if ((om >> j) & 1) out8 |= (1u << can_recv[j]);
            // Enumerate non-empty in_mask of vertex 8 disjoint from out8 with popcount in {1, 2, 3}
            int avail = ((1 << 8) - 1) ^ out8;
            vector<int> av;
            for (int v = 0; v < 8; ++v) if ((avail >> v) & 1) av.push_back(v);
            int asz = (int)av.size();
            auto test_in = [&](uint16_t in8) {
                uint16_t adj[9];
                for (int i = 0; i < 8; ++i) adj[i] = base[i] | (((in8 >> i) & 1) ? (1u << 8) : 0);
                adj[8] = out8;
                if (!is_strongly_connected(9, adj)) return;
                total_ext_sc++;
                if (!has_2_cover(9, adj)) {
                    total_ext_non2cov++;
                    if (non2cov_exts.size() < 20) {
                        array<uint16_t, 9> a;
                        for (int i = 0; i < 9; ++i) a[i] = adj[i];
                        non2cov_exts.push_back(a);
                    }
                }
            };
            for (int i = 0; i < asz; ++i) {
                test_in(1u << av[i]);
                for (int j = i + 1; j < asz; ++j) {
                    test_in((1u << av[i]) | (1u << av[j]));
                    for (int k = j + 1; k < asz; ++k) {
                        test_in((1u << av[i]) | (1u << av[j]) | (1u << av[k]));
                    }
                }
            }
        }
    }
    cout << "Exhaustive n=9 SC Delta^-<=3 extensions of all 139 n=8 cores:\n";
    cout << "  Total SC extensions tested: " << total_ext_sc << "\n";
    cout << "  Total failing 2-Disjoint-QK N^+-Cover: " << total_ext_non2cov << "\n";
    for (size_t i = 0; i < non2cov_exts.size(); ++i) {
        cout << "  FAIL_EXT[" << i << "]: [";
        for (int u = 0; u < 9; ++u) cout << (u ? "," : "") << non2cov_exts[i][u];
        cout << "]\n";
    }
    return 0;
}
