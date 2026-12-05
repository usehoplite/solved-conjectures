#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <unordered_set>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    array<uint32_t, 16> adj{};
    array<uint32_t, 16> radj{};
    void build_radj() {
        radj.fill(0);
        for (int u = 0; u < n; ++u) {
            uint32_t m = adj[u];
            while (m) {
                int v = __builtin_ctz(m);
                radj[v] |= (1u << u);
                m &= m - 1;
            }
        }
    }
};

bool is_sf(const Digraph& D) {
    for (int u = 0; u < D.n; ++u) if (D.radj[u] == 0) return false;
    return true;
}

bool is_sc(const Digraph& D) {
    if (D.n <= 1) return true;
    uint32_t full = (1u << D.n) - 1;
    for (int dir = 0; dir < 2; ++dir) {
        uint32_t vis = 1u, q = 1u;
        while (q) {
            uint32_t nxt = 0;
            while (q) {
                int u = __builtin_ctz(q);
                nxt |= (dir == 0 ? D.adj[u] : D.radj[u]);
                q &= q - 1;
            }
            q = nxt & ~vis; vis |= q;
        }
        if (vis != full) return false;
    }
    return true;
}

Digraph induced(const Digraph& D, uint32_t mask) {
    Digraph H;
    int map_v[16], idx = 0;
    for (int u = 0; u < D.n; ++u) map_v[u] = ((mask >> u) & 1) ? idx++ : -1;
    H.n = idx;
    for (int u = 0; u < D.n; ++u) {
        if (map_v[u] < 0) continue;
        uint32_t m = D.adj[u] & mask;
        while (m) {
            int v = __builtin_ctz(m);
            H.adj[map_v[u]] |= (1u << map_v[v]);
            m &= m - 1;
        }
    }
    H.build_radj();
    return H;
}

int girth(const Digraph& D) {
    int best = 99;
    for (int s = 0; s < D.n; ++s) {
        int dist[16]; fill(dist, dist + D.n, -1);
        vector<int> q;
        uint32_t m = D.adj[s];
        while (m) { int v = __builtin_ctz(m); dist[v] = 1; q.push_back(v); m &= m - 1; }
        for (size_t i = 0; i < q.size(); ++i) {
            int u = q[i];
            if (dist[u] + 1 >= best) continue;
            uint32_t m2 = D.adj[u];
            while (m2) {
                int v = __builtin_ctz(m2);
                if (v == s) best = min(best, dist[u] + 1);
                else if (dist[v] == -1) { dist[v] = dist[u] + 1; q.push_back(v); }
                m2 &= m2 - 1;
            }
        }
    }
    return best;
}

bool is_struct_hb(const Digraph& H, uint32_t S) {
    if (__builtin_popcount(S) <= 1) return true;
    for (int u = 0; u < H.n; ++u) {
        uint32_t T = H.radj[u] | (1u << u);
        if (T & S) continue;
        bool ok = true;
        uint32_t m = T;
        while (m) {
            int w = __builtin_ctz(m);
            uint32_t nbr = H.adj[w] | H.radj[w];
            if ((nbr & S) != S) { ok = false; break; }
            m &= m - 1;
        }
        if (ok) return true;
    }
    return false;
}

bool has_in_dom(const Digraph& D) {
    uint32_t full = (1u << D.n) - 1;
    for (int v = 0; v < D.n; ++v) {
        Digraph H = induced(D, full ^ (1u << v));
        if (!is_sf(H)) continue;
        for (int u = 0; u < D.n; ++u) {
            if (u == v) continue;
            // Adj in-dom: u -> v and N^-_H(u) <= N^-_D(v)
            uint32_t radj_u_H = D.radj[u] & ~(1u << v);
            if (((D.adj[u] >> v) & 1) && ((radj_u_H & ~D.radj[v]) == 0)) return true;
            // Non-adj in-dom: u not adj v, N^+(v) <= N^+(u), N^-_H(u) <= N^-_D(v)
            if (!((D.adj[u] >> v) & 1) && !((D.adj[v] >> u) & 1)) {
                if (((D.adj[v] & ~D.adj[u]) == 0) && ((radj_u_H & ~D.radj[v]) == 0)) return true;
            }
        }
    }
    return false;
}

uint64_t canonical_code_6(const Digraph& D) {
    array<int, 6> p = {0, 1, 2, 3, 4, 5};
    uint64_t best = ~0ULL;
    do {
        uint64_t code = 0;
        for (int i = 0; i < 6; ++i) {
            int u = p[i];
            for (int j = 0; j < 6; ++j)
                if ((D.adj[u] >> p[j]) & 1) code |= (1ULL << (i * 6 + j));
        }
        if (code < best) best = code;
    } while (next_permutation(p.begin(), p.end()));
    return best;
}

int main() {
    // Enumerate ALL n=6 strictly 2-out-regular oriented SC digraphs
    vector<uint32_t> opts[6];
    for (int u = 0; u < 6; ++u)
        for (int v = 0; v < 6; ++v) if (v != u)
            for (int w = v + 1; w < 6; ++w) if (w != u)
                opts[u].push_back((1u << v) | (1u << w));

    unordered_set<uint64_t> seen;
    vector<Digraph> reg2;
    Digraph D; D.n = 6;
    D.adj[0] = (1u << 1) | (1u << 2);
    for (uint32_t m1 : opts[1]) {
        if (m1 & 1u) continue;
        D.adj[1] = m1;
        for (uint32_t m2 : opts[2]) {
            if (m2 & 1u) continue;
            if ((m1 & 4u) && (m2 & 2u)) continue;
            D.adj[2] = m2;
            for (uint32_t m3 : opts[3]) {
                if ((m1 & 8u) && (m3 & 2u)) continue;
                if ((m2 & 8u) && (m3 & 4u)) continue;
                D.adj[3] = m3;
                for (uint32_t m4 : opts[4]) {
                    if ((m1 & 16u) && (m4 & 2u)) continue;
                    if ((m2 & 16u) && (m4 & 4u)) continue;
                    if ((m3 & 16u) && (m4 & 8u)) continue;
                    D.adj[4] = m4;
                    for (uint32_t m5 : opts[5]) {
                        if ((m1 & 32u) && (m5 & 2u)) continue;
                        if ((m2 & 32u) && (m5 & 4u)) continue;
                        if ((m3 & 32u) && (m5 & 8u)) continue;
                        if ((m4 & 32u) && (m5 & 16u)) continue;
                        D.adj[5] = m5;
                        D.build_radj();
                        if (!is_sc(D)) continue;
                        if (seen.insert(canonical_code_6(D)).second) reg2.push_back(D);
                    }
                }
            }
        }
    }

    cout << "ALL n=6 strictly 2-out-regular oriented SC digraphs: " << reg2.size() << "\n";
    for (size_t i = 0; i < reg2.size(); ++i) {
        const auto& G = reg2[i];
        int dmin = 99, dmax = 0;
        for (int u = 0; u < 6; ++u) {
            int d = __builtin_popcount(G.radj[u]);
            dmin = min(dmin, d); dmax = max(dmax, d);
        }
        bool ot = false, it = false, indom = has_in_dom(G);
        for (int u = 0; u < 6; ++u)
            for (int v = u + 1; v < 6; ++v) {
                if (G.adj[u] == G.adj[v]) ot = true;
                if (G.radj[u] == G.radj[v]) it = true;
            }
        // Check if any SVD_HB+ fires
        bool svd_hb = false;
        uint32_t full = 63;
        for (int k = 0; k < 6; ++k) {
            Digraph H = induced(G, full ^ (1u << k));
            if (!is_sf(H)) continue;
            int map_v[6], idx = 0;
            for (int u = 0; u < 6; ++u) map_v[u] = (u == k) ? -1 : idx++;
            uint32_t Ak = 0, Bk = 0;
            for (int u = 0; u < 6; ++u) if (u != k) {
                if ((G.radj[k] >> u) & 1) Ak |= (1u << map_v[u]);
                if ((G.adj[k] >> u) & 1) Bk |= (1u << map_v[u]);
            }
            uint32_t r2 = Ak;
            for (int a = 0; a < 5; ++a) if ((Ak >> a) & 1) r2 |= H.radj[a];
            if ((Bk & ~r2) == 0 && is_struct_hb(H, Bk)) svd_hb = true;
        }
        // Count 3-cycles
        int c3 = 0;
        for (int a = 0; a < 6; ++a)
            for (int b = a + 1; b < 6; ++b)
                for (int c = b + 1; c < 6; ++c) {
                    if (((G.adj[a]>>b)&1) && ((G.adj[b]>>c)&1) && ((G.adj[c]>>a)&1)) c3++;
                    if (((G.adj[a]>>c)&1) && ((G.adj[c]>>b)&1) && ((G.adj[b]>>a)&1)) c3++;
                }
        cout << "  #" << i << " g=" << girth(G) << " d-=[" << dmin << ".." << dmax << "] c3=" << c3
             << " ot=" << ot << " it=" << it << " indom=" << indom << " svd_hb=" << svd_hb << " |";
        for (int u = 0; u < 6; ++u)
            for (int v = 0; v < 6; ++v)
                if ((G.adj[u] >> v) & 1) cout << " " << u << "->" << v;
        cout << "\n";
    }
    return 0;
}
