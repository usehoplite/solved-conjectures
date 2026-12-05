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
            while (m) { int v = __builtin_ctz(m); radj[v] |= (1u << u); m &= m - 1; }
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
            while (q) { int u = __builtin_ctz(q); nxt |= (dir == 0 ? D.adj[u] : D.radj[u]); q &= q - 1; }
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
        while (m) { int v = __builtin_ctz(m); H.adj[map_v[u]] |= (1u << map_v[v]); m &= m - 1; }
    }
    H.build_radj();
    return H;
}

vector<pair<uint32_t, uint32_t>> get_sp_pairs(const Digraph& D) {
    uint32_t full = (1u << D.n) - 1;
    vector<pair<uint32_t, uint32_t>> qks;
    for (uint32_t mask = 1; mask <= full; ++mask) {
        bool ind = true;
        uint32_t m = mask;
        while (m) { int u = __builtin_ctz(m); if (D.adj[u] & mask) { ind = false; break; } m &= m - 1; }
        if (!ind) continue;
        uint32_t n1 = mask;
        m = mask;
        while (m) { int u = __builtin_ctz(m); n1 |= D.adj[u]; m &= m - 1; }
        uint32_t n2 = n1, fr = n1 & ~mask;
        while (fr) { int u = __builtin_ctz(fr); n2 |= D.adj[u]; fr &= fr - 1; }
        if (n2 == full) qks.push_back({mask, n1});
    }
    vector<pair<uint32_t, uint32_t>> sp;
    for (size_t i = 0; i < qks.size(); ++i)
        for (size_t j = i + 1; j < qks.size(); ++j)
            if ((qks[i].first & qks[j].first) == 0 && (qks[i].second | qks[j].second) == full)
                sp.push_back({qks[i].first, qks[j].first});
    return sp;
}

// Check if EVERY Strong-P pair on H = D[keep_mask] lifts (by adding subsets of ~keep_mask) to a Strong-P pair on D!
bool all_sp_lift_del(const Digraph& D, uint32_t keep_mask) {
    Digraph H = induced(D, keep_mask);
    if (!is_sf(H)) return false;
    auto spH = get_sp_pairs(H);
    if (spH.empty()) return false;
    auto spD = get_sp_pairs(D);
    // Map H vertices back to D vertices
    int unmap[16], idx = 0;
    for (int u = 0; u < D.n; ++u) if ((keep_mask >> u) & 1) unmap[idx++] = u;
    for (auto [q1h, q2h] : spH) {
        uint32_t q1 = 0, q2 = 0;
        for (int i = 0; i < H.n; ++i) {
            if ((q1h >> i) & 1) q1 |= (1u << unmap[i]);
            if ((q2h >> i) & 1) q2 |= (1u << unmap[i]);
        }
        bool ok = false;
        for (auto [d1, d2] : spD) {
            if (((d1 & keep_mask) == q1 && (d2 & keep_mask) == q2) ||
                ((d1 & keep_mask) == q2 && (d2 & keep_mask) == q1)) {
                ok = true; break;
            }
        }
        if (!ok) return false;
    }
    return true;
}

// Check if deleting an arc u -> v gives SF H where EVERY Strong-P pair on H is ALSO (or lifts to) Strong-P on D?
// Wait: deleting an arc u->v makes H have FEWER arcs, so QKs of H might NOT be independent in D if u,v in Q1!
// Wait: if u,v in Q1 in H, we can't keep both u and v in D!
// Instead, what about ADDING an arc u -> v? Adding an arc makes H have MORE arcs: every independent set of H is independent in D,
// wait: adding an arc u->v means QKs of H might use u->v to 2-reach something that D doesn't 2-reach!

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
    // Test the 9 remaining 2-out-regular n=6 graphs + all girth>=4 n=6 ori SC Delta+<=2 graphs!
    vector<uint32_t> opts[6];
    for (int u = 0; u < 6; ++u) {
        for (int v = 0; v < 6; ++v) if (v != u) opts[u].push_back(1u << v);
        for (int v = 0; v < 6; ++v) if (v != u)
            for (int w = v + 1; w < 6; ++w) if (w != u)
                opts[u].push_back((1u << v) | (1u << w));
    }
    unordered_set<uint64_t> seen;
    vector<Digraph> reg2, g4;
    Digraph D; D.n = 6;
    for (uint32_t m0 : {1u << 1, (1u << 1) | (1u << 2)}) {
        D.adj[0] = m0;
        for (uint32_t m1 : opts[1]) {
            if ((m0 & 2) && (m1 & 1)) continue;
            D.adj[1] = m1;
            for (uint32_t m2 : opts[2]) {
                if (((m0 & 4) && (m2 & 1)) || ((m1 & 4) && (m2 & 2))) continue;
                D.adj[2] = m2;
                for (uint32_t m3 : opts[3]) {
                    if (((m0 & 8) && (m3 & 1)) || ((m1 & 8) && (m3 & 2)) || ((m2 & 8) && (m3 & 4))) continue;
                    D.adj[3] = m3;
                    for (uint32_t m4 : opts[4]) {
                        if (((m0 & 16) && (m4 & 1)) || ((m1 & 16) && (m4 & 2)) || ((m2 & 16) && (m4 & 4)) || ((m3 & 16) && (m4 & 8))) continue;
                        D.adj[4] = m4;
                        for (uint32_t m5 : opts[5]) {
                            if (((m0 & 32) && (m5 & 1)) || ((m1 & 32) && (m5 & 2)) || ((m2 & 32) && (m5 & 4)) || ((m3 & 32) && (m5 & 8)) || ((m4 & 32) && (m5 & 16))) continue;
                            D.adj[5] = m5;
                            D.build_radj();
                            if (!is_sc(D)) continue;
                            if (!seen.insert(canonical_code_6(D)).second) continue;
                            bool all2 = true;
                            for (int u = 0; u < 6; ++u) if (__builtin_popcount(D.adj[u]) != 2) all2 = false;
                            if (all2) reg2.push_back(D);
                            if (girth(D) >= 4) g4.push_back(D);
                        }
                    }
                }
            }
        }
    }

    auto analyze = [&](const string& name, const vector<Digraph>& gs) {
        int hit_1vd = 0, hit_2vd = 0, hit_peel = 0, hit_any = 0;
        for (const auto& G : gs) {
            uint32_t full = 63;
            bool h1 = false, h2 = false, hp = false;
            for (int k = 0; k < 6; ++k)
                if (all_sp_lift_del(G, full ^ (1u << k))) { h1 = true; break; }
            for (int u = 0; u < 6 && !h2; ++u)
                for (int v = u + 1; v < 6; ++v)
                    if (all_sp_lift_del(G, full ^ (1u << u) ^ (1u << v))) { h2 = true; break; }
            for (int u = 0; u < 6 && !hp; ++u) {
                uint32_t M = (1u << u) | G.adj[u];
                if (M != full && all_sp_lift_del(G, full ^ M)) hp = true;
            }
            if (h1) hit_1vd++;
            if (h2) hit_2vd++;
            if (hp) hit_peel++;
            if (h1 || h2 || hp) hit_any++;
        }
        cout << name << " (N=" << gs.size() << "): 1VD_exact=" << hit_1vd
             << ", 2VD_exact=" << hit_2vd << ", PeelN+_exact=" << hit_peel
             << ", ANY=" << hit_any << "\n";
    };

    analyze("2-out-reg n=6", reg2);
    analyze("girth>=4 n=6", g4);

    // Print details of 2-out-reg n=6 graphs where 1VD_exact or 2VD_exact or PeelN+_exact works on the 9 hard ones
    cout << "\nChecking 2-regular n=6 (#19=C6(1,2), #20, #21):\n";
    for (size_t i = 0; i < reg2.size(); ++i) {
        const auto& G = reg2[i];
        bool reg = true;
        for (int u = 0; u < 6; ++u) if (__builtin_popcount(G.radj[u]) != 2) reg = false;
        if (!reg) continue;
        uint32_t full = 63;
        vector<int> v1;
        for (int k = 0; k < 6; ++k) if (all_sp_lift_del(G, full ^ (1u << k))) v1.push_back(k);
        vector<pair<int,int>> v2;
        for (int u = 0; u < 6; ++u)
            for (int v = u + 1; v < 6; ++v)
                if (all_sp_lift_del(G, full ^ (1u << u) ^ (1u << v))) v2.push_back({u, v});
        vector<int> vp;
        for (int u = 0; u < 6; ++u) {
            uint32_t M = (1u << u) | G.adj[u];
            if (M != full && all_sp_lift_del(G, full ^ M)) vp.push_back(u);
        }
        cout << "  2-reg #" << i << ": 1VD=" << v1.size() << " 2VD=" << v2.size() << " PeelN+=" << vp.size();
        if (!v2.empty()) cout << " (e.g. del {" << v2[0].first << "," << v2[0].second << "})";
        if (!vp.empty()) cout << " (e.g. peel u=" << vp[0] << ")";
        cout << "\n";
    }
    return 0;
}
