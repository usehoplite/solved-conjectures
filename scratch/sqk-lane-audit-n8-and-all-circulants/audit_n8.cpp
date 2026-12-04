#include <bits/stdc++.h>
using namespace std;

// Independent audit of Lane 147 Theorem 3.1:
// All non-isomorphic tournaments on n=1..8 (OEIS A000568),
// arc-deletion BFS for all non-2-acyclic oriented digraphs on n=7, 8,
// 2-Disjoint-QK N^+-Cover check, and export of all source-free non-2-Cover classes.

static inline bool is_acyclic_mask(int n, const uint8_t out_adj[8], int mask) {
    int rem = mask;
    while (rem) {
        int found = 0;
        int m = rem;
        while (m) {
            int v = __builtin_ctz(m);
            m &= m - 1;
            if ((out_adj[v] & rem) == 0) {
                found |= (1 << v);
            }
        }
        if (!found) return false;
        rem ^= found;
    }
    return true;
}

static inline bool is_2_acyclic(int n, const uint8_t out_adj[8]) {
    int full = (1 << n) - 1;
    // Fix vertex 0 in A by symmetry
    int half = 1 << (n - 1);
    for (int sub = 0; sub < half; ++sub) {
        int A = (sub << 1) | 1;
        int B = full ^ A;
        if (is_acyclic_mask(n, out_adj, A) && is_acyclic_mask(n, out_adj, B)) {
            return true;
        }
    }
    return false;
}

static inline uint64_t pack_adj(int n, const uint8_t out_adj[8]) {
    uint64_t code = 0;
    for (int i = 0; i < n; ++i) {
        code |= (uint64_t)out_adj[i] << (8 * i);
    }
    return code;
}

// Exact canonical form using degree-signature partition refinement + permutation search
uint64_t canonical_code(int n, const uint8_t out_adj[8]) {
    uint8_t in_adj[8] = {0};
    for (int u = 0; u < n; ++u) {
        uint8_t m = out_adj[u];
        while (m) {
            int v = __builtin_ctz(m);
            m &= m - 1;
            in_adj[v] |= (1u << u);
        }
    }
    // 2-step WL color refinement (isomorphism invariant)
    int col[8];
    for (int u = 0; u < n; ++u) {
        col[u] = (__builtin_popcount(out_adj[u]) << 4) | __builtin_popcount(in_adj[u]);
    }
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
    for (int u = 0; u < n; ++u) {
        groups[col[u]].push_back(u);
        maxc = max(maxc, col[u]);
    }
    groups.resize(maxc + 1);

    int perm[8];
    uint64_t best = UINT64_MAX;
    function<void(int, int)> dfs = [&](int g, int pos) {
        if (g == (int)groups.size()) {
            int inv[8];
            for (int i = 0; i < n; ++i) inv[perm[i]] = i;
            uint64_t code = 0;
            for (int i = 0; i < n; ++i) {
                uint8_t m = out_adj[perm[i]];
                uint8_t nm = 0;
                while (m) {
                    int v = __builtin_ctz(m);
                    m &= m - 1;
                    nm |= (1u << inv[v]);
                }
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

static inline void unpack_adj(int n, uint64_t code, uint8_t out_adj[8]) {
    for (int i = 0; i < n; ++i) out_adj[i] = (code >> (8 * i)) & 0xFF;
}

static inline bool has_source(int n, const uint8_t out_adj[8]) {
    uint8_t has_in = 0;
    for (int u = 0; u < n; ++u) has_in |= out_adj[u];
    return has_in != ((1u << n) - 1);
}

static inline bool has_2_cover(int n, const uint8_t out_adj[8]) {
    int full = (1 << n) - 1;
    vector<pair<uint8_t, uint8_t>> qks; // (Q, N^+[Q])
    for (int mask = 1; mask <= full; ++mask) {
        // Check independent
        uint8_t nplus = 0;
        bool ok = true;
        int m = mask;
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            if (out_adj[u] & mask) { ok = false; break; }
            nplus |= out_adj[u];
        }
        if (!ok) continue;
        uint8_t nplus_closed = mask | nplus;
        uint8_t npp = nplus_closed;
        m = nplus;
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            npp |= out_adj[u];
        }
        if (npp == full) {
            qks.push_back({(uint8_t)mask, nplus_closed});
        }
    }
    for (size_t i = 0; i < qks.size(); ++i) {
        for (size_t j = i + 1; j < qks.size(); ++j) {
            if ((qks[i].first & qks[j].first) == 0 &&
                ((qks[i].second | qks[j].second) == full)) {
                return true;
            }
        }
    }
    return false;
}

int main() {
    // Build all non-isomorphic tournaments for n = 1..8 inductively (OEIS A000568)
    vector<uint64_t> tourns = {0}; // n=1
    cout << "n=1 tournaments: " << tourns.size() << "\n";
    for (int n = 2; n <= 8; ++n) {
        unordered_set<uint64_t> next_set;
        next_set.reserve(tourns.size() * 16);
        int nprev = n - 1;
        for (uint64_t code : tourns) {
            uint8_t base[8] = {0};
            unpack_adj(nprev, code, base);
            for (int mask = 0; mask < (1 << nprev); ++mask) {
                uint8_t adj[8] = {0};
                for (int i = 0; i < nprev; ++i) adj[i] = base[i];
                // mask bit i = 1 means (n-1) -> i, else i -> (n-1)
                adj[n - 1] = (uint8_t)mask;
                for (int i = 0; i < nprev; ++i) {
                    if (!((mask >> i) & 1)) adj[i] |= (1u << (n - 1));
                }
                next_set.insert(canonical_code(n, adj));
            }
        }
        tourns.assign(next_set.begin(), next_set.end());
        cout << "n=" << n << " tournaments: " << tourns.size() << "\n";
    }

    // BFS over all non-2-acyclic oriented digraphs on n = 8
    int n = 8;
    unordered_set<uint64_t> visited;
    queue<uint64_t> q;
    int non2_tourns = 0;
    for (uint64_t code : tourns) {
        uint8_t adj[8] = {0};
        unpack_adj(n, code, adj);
        if (!is_2_acyclic(n, adj)) {
            non2_tourns++;
            if (visited.insert(code).second) q.push(code);
        }
    }
    while (!q.empty()) {
        uint64_t code = q.front();
        q.pop();
        uint8_t adj[8] = {0};
        unpack_adj(n, code, adj);
        for (int u = 0; u < n; ++u) {
            uint8_t m = adj[u];
            while (m) {
                int v = __builtin_ctz(m);
                m &= m - 1;
                adj[u] ^= (1u << v);
                if (!is_2_acyclic(n, adj)) {
                    uint64_t cc = canonical_code(n, adj);
                    if (visited.insert(cc).second) q.push(cc);
                }
                adj[u] ^= (1u << v);
            }
        }
    }

    int cnt_2cov = 0, cnt_src = 0;
    vector<uint64_t> sf_non2cov;
    for (uint64_t code : visited) {
        uint8_t adj[8] = {0};
        unpack_adj(n, code, adj);
        if (has_2_cover(n, adj)) {
            cnt_2cov++;
        } else if (has_source(n, adj)) {
            cnt_src++;
        } else {
            sf_non2cov.push_back(code);
        }
    }
    sort(sf_non2cov.begin(), sf_non2cov.end());
    cout << "n=8 non-2-acyclic tournaments: " << non2_tourns << "\n";
    cout << "n=8 total non-2-acyclic oriented classes: " << visited.size() << "\n";
    cout << "  with 2-Disjoint-QK N^+-Cover: " << cnt_2cov << "\n";
    cout << "  without 2-Cover, with source: " << cnt_src << "\n";
    cout << "  without 2-Cover, source-free: " << sf_non2cov.size() << "\n";
    for (size_t i = 0; i < sf_non2cov.size(); ++i) {
        uint8_t adj[8] = {0};
        unpack_adj(n, sf_non2cov[i], adj);
        int arcs = 0;
        for (int u = 0; u < n; ++u) arcs += __builtin_popcount(adj[u]);
        cout << "  SF_CLASS[" << i << "] arcs=" << arcs << " masks=[";
        for (int u = 0; u < n; ++u) cout << (u ? "," : "") << (int)adj[u];
        cout << "]\n";
    }
    return 0;
}
