#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <unordered_set>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    array<uint32_t, 16> adj{}; // out-neighbors
    array<uint32_t, 16> radj{}; // in-neighbors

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
    for (int u = 0; u < D.n; ++u)
        if (D.radj[u] == 0) return false;
    return true;
}

bool is_sc(const Digraph& D) {
    if (D.n <= 1) return true;
    uint32_t full = (1u << D.n) - 1;
    // BFS from 0 in adj
    uint32_t vis = 1u, q = 1u;
    while (q) {
        uint32_t nxt = 0;
        while (q) {
            int u = __builtin_ctz(q);
            nxt |= D.adj[u];
            q &= q - 1;
        }
        q = nxt & ~vis;
        vis |= q;
    }
    if (vis != full) return false;
    // BFS from 0 in radj
    vis = 1u; q = 1u;
    while (q) {
        uint32_t nxt = 0;
        while (q) {
            int u = __builtin_ctz(q);
            nxt |= D.radj[u];
            q &= q - 1;
        }
        q = nxt & ~vis;
        vis |= q;
    }
    return vis == full;
}

Digraph induced(const Digraph& D, uint32_t mask) {
    Digraph H;
    int map_v[16], idx = 0;
    for (int u = 0; u < D.n; ++u) {
        if ((mask >> u) & 1) map_v[u] = idx++;
        else map_v[u] = -1;
    }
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

// Structural half-blocked check in H:
// S is structurally HB if |S| <= 1 OR exists u in V(H) with N^-_H[u] disjoint from S and complete to S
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

// Exact QKs of D (for small n <= 12)
vector<pair<uint32_t, uint32_t>> get_qks(const Digraph& D) {
    vector<pair<uint32_t, uint32_t>> res;
    uint32_t full = (1u << D.n) - 1;
    for (uint32_t mask = 1; mask <= full; ++mask) {
        bool ind = true;
        uint32_t m = mask;
        while (m) {
            int u = __builtin_ctz(m);
            if (D.adj[u] & mask) { ind = false; break; }
            m &= m - 1;
        }
        if (!ind) continue;
        uint32_t n1 = mask;
        m = mask;
        while (m) {
            int u = __builtin_ctz(m);
            n1 |= D.adj[u];
            m &= m - 1;
        }
        uint32_t n2 = n1;
        uint32_t frontier = n1 & ~mask;
        while (frontier) {
            int u = __builtin_ctz(frontier);
            n2 |= D.adj[u];
            frontier &= frontier - 1;
        }
        if (n2 == full) res.push_back({mask, n1});
    }
    return res;
}

// Check if D is reducible to base n <= 4 using Lane 221's pure deterministic Strong-P toolkit:
// - Base n <= 4
// - Disconnected / Sink-Vertex / Sink-C2 / Sink-C3
// - SVD_HB+ (local 2-reach B_k <= A_k U N^-_H(A_k) + struct HB B_k)
// - Repaired DigonDel (for digons)
bool det_sp_l221(const Digraph& D, bool use_covA = false) {
    if (D.n <= 4) return true;
    uint32_t full = (1u << D.n) - 1;

    // 1. Check sink-vertex / sink-C2 / sink-C3 / disconnected
    // Compute reachability to find sink SCCs
    for (int u = 0; u < D.n; ++u) {
        if (D.adj[u] == 0) {
            Digraph H = induced(D, full ^ (1u << u));
            if (is_sf(H) && det_sp_l221(H, use_covA)) return true;
        }
    }
    // Sink SCCs of size 2 or 3
    uint32_t reach[16];
    for (int u = 0; u < D.n; ++u) {
        uint32_t vis = 1u << u, q = 1u << u;
        while (q) {
            uint32_t nxt = 0;
            while (q) { int v = __builtin_ctz(q); nxt |= D.adj[v]; q &= q - 1; }
            q = nxt & ~vis; vis |= q;
        }
        reach[u] = vis;
    }
    bool seen[16] = {};
    for (int u = 0; u < D.n; ++u) {
        if (seen[u]) continue;
        uint32_t scc = 0;
        for (int v = 0; v < D.n; ++v)
            if (((reach[u] >> v) & 1) && ((reach[v] >> u) & 1)) {
                scc |= (1u << v);
                seen[v] = true;
            }
        if (scc == full) continue;
        // Check if sink SCC (no arcs out of scc)
        bool is_sink = true;
        uint32_t m = scc;
        while (m) {
            int v = __builtin_ctz(m);
            if (D.adj[v] & ~scc) { is_sink = false; break; }
            m &= m - 1;
        }
        if (is_sink) {
            int sz = __builtin_popcount(scc);
            Digraph H = induced(D, full ^ scc);
            if (sz <= 3 && is_sf(H)) {
                // Sink-1, Sink-C2, Sink-C3 (note: any SF 2-vertex SCC is C2; any SF 3-vertex SCC contains C3 or C2 and has Strong-P?
                // Actually Sink-C2/C3 requires induced C2 or C3; for oriented it's C3!)
                if (det_sp_l221(H, use_covA)) return true;
            }
        }
    }

    // 2. SVD_HB+ (and optionally SVD_CovA)
    for (int k = 0; k < D.n; ++k) {
        uint32_t rem = full ^ (1u << k);
        Digraph H = induced(D, rem);
        if (!is_sf(H)) continue;
        // Map A_k, B_k into H's vertex indices
        int map_v[16], idx = 0;
        for (int u = 0; u < D.n; ++u) map_v[u] = (u == k) ? -1 : idx++;
        uint32_t Ak = 0, Bk = 0;
        for (int u = 0; u < D.n; ++u) {
            if (u == k) continue;
            if ((D.radj[k] >> u) & 1) Ak |= (1u << map_v[u]);
            if ((D.adj[k] >> u) & 1) Bk |= (1u << map_v[u]);
        }
        // Check local 2-reach: Bk <= Ak U N^-_H(Ak)
        uint32_t reach2 = Ak;
        uint32_t m = Ak;
        while (m) {
            int a = __builtin_ctz(m);
            reach2 |= H.radj[a];
            m &= m - 1;
        }
        if ((Bk & ~reach2) != 0) continue;
        if (is_struct_hb(H, Bk)) {
            if (det_sp_l221(H, use_covA)) return true;
        }
        if (use_covA) {
            // Check if exists u in Ak with N^-_H(u) <= Ak
            bool covA = false;
            m = Ak;
            while (m) {
                int u = __builtin_ctz(m);
                if ((H.radj[u] & ~Ak) == 0) { covA = true; break; }
                m &= m - 1;
            }
            if (covA && det_sp_l221(H, use_covA)) return true;
        }
    }
    return false;
}

int girth(const Digraph& D) {
    int best = 99;
    for (int s = 0; s < D.n; ++s) {
        int dist[16];
        fill(dist, dist + D.n, -1);
        vector<int> q;
        uint32_t m = D.adj[s];
        while (m) {
            int v = __builtin_ctz(m);
            dist[v] = 1;
            q.push_back(v);
            m &= m - 1;
        }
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
            for (int j = 0; j < 6; ++j) {
                if ((D.adj[u] >> p[j]) & 1) code |= (1ULL << (i * 6 + j));
            }
        }
        if (code < best) best = code;
    } while (next_permutation(p.begin(), p.end()));
    return best;
}

int main() {
    // Enumerate ALL n=6 oriented SC Delta^+ <= 2 digraphs up to isomorphism
    // Symmetry break: vertex 0 has out-neighbors either {1} or {1,2}
    vector<uint32_t> opts[6];
    for (int u = 0; u < 6; ++u) {
        for (int v = 0; v < 6; ++v) {
            if (v == u) continue;
            opts[u].push_back(1u << v);
        }
        for (int v = 0; v < 6; ++v) if (v != u)
            for (int w = v + 1; w < 6; ++w) if (w != u)
                opts[u].push_back((1u << v) | (1u << w));
    }

    unordered_set<uint64_t> seen_iso;
    vector<Digraph> all_n6;

    vector<uint32_t> opts0 = {1u << 1, (1u << 1) | (1u << 2)};
    Digraph D;
    D.n = 6;
    for (uint32_t m0 : opts0) {
        D.adj[0] = m0;
        for (uint32_t m1 : opts[1]) {
            if ((m0 & (1u << 1)) && (m1 & (1u << 0))) continue;
            D.adj[1] = m1;
            for (uint32_t m2 : opts[2]) {
                if ((m0 & (1u << 2)) && (m2 & (1u << 0))) continue;
                if ((m1 & (1u << 2)) && (m2 & (1u << 1))) continue;
                D.adj[2] = m2;
                for (uint32_t m3 : opts[3]) {
                    if ((m0 & (1u << 3)) && (m3 & (1u << 0))) continue;
                    if ((m1 & (1u << 3)) && (m3 & (1u << 1))) continue;
                    if ((m2 & (1u << 3)) && (m3 & (1u << 2))) continue;
                    D.adj[3] = m3;
                    for (uint32_t m4 : opts[4]) {
                        if ((m0 & (1u << 4)) && (m4 & (1u << 0))) continue;
                        if ((m1 & (1u << 4)) && (m4 & (1u << 1))) continue;
                        if ((m2 & (1u << 4)) && (m4 & (1u << 2))) continue;
                        if ((m3 & (1u << 4)) && (m4 & (1u << 3))) continue;
                        D.adj[4] = m4;
                        for (uint32_t m5 : opts[5]) {
                            if ((m0 & (1u << 5)) && (m5 & (1u << 0))) continue;
                            if ((m1 & (1u << 5)) && (m5 & (1u << 1))) continue;
                            if ((m2 & (1u << 5)) && (m5 & (1u << 2))) continue;
                            if ((m3 & (1u << 5)) && (m5 & (1u << 3))) continue;
                            if ((m4 & (1u << 5)) && (m5 & (1u << 4))) continue;
                            D.adj[5] = m5;
                            D.build_radj();
                            if (!is_sc(D)) continue;
                            uint64_t code = canonical_code_6(D);
                            if (seen_iso.insert(code).second) {
                                all_n6.push_back(D);
                            }
                        }
                    }
                }
            }
        }
    }

    cout << "Total n=6 oriented SC Delta^+<=2 iso classes: " << all_n6.size() << "\n";

    int esc_l221 = 0, esc_covA = 0;
    int esc_2outreg = 0, esc_girth3 = 0, esc_girth4 = 0, esc_girth5 = 0, esc_girth6 = 0;
    int esc_has_outtwin = 0, esc_has_intwin = 0;

    // Target 3 stats on n=6
    int t3_no_sp_mate_any = 0, t3_no_sp_mate_min = 0, t3_no_sp_mate_max = 0;
    bool printed_t3_ce = false;

    vector<Digraph> escapers;
    for (const auto& G : all_n6) {
        bool r1 = det_sp_l221(G, false);
        bool r2 = det_sp_l221(G, true);
        if (!r1) {
            esc_l221++;
            escapers.push_back(G);
            bool all2 = true;
            for (int u = 0; u < 6; ++u) if (__builtin_popcount(G.adj[u]) != 2) all2 = false;
            if (all2) esc_2outreg++;
            int g = girth(G);
            if (g == 3) esc_girth3++;
            else if (g == 4) esc_girth4++;
            else if (g == 5) esc_girth5++;
            else esc_girth6++;
            bool ot = false, it = false;
            for (int u = 0; u < 6; ++u)
                for (int v = u + 1; v < 6; ++v) {
                    if (G.adj[u] == G.adj[v]) ot = true;
                    if (G.radj[u] == G.radj[v]) it = true;
                }
            if (ot) esc_has_outtwin++;
            if (it) esc_has_intwin++;
        }
        if (!r2) esc_covA++;

        // Target 3 check
        auto qks = get_qks(G);
        uint32_t full = (1u << 6) - 1;
        int min_sz = 99, max_sz = 0;
        for (auto& [q, c] : qks) {
            int sz = __builtin_popcount(q);
            min_sz = min(min_sz, sz);
            max_sz = max(max_sz, sz);
        }
        bool any_fail = false, min_fail = false, max_fail = false;
        uint32_t bad_q = 0;
        for (size_t i = 0; i < qks.size(); ++i) {
            auto [q1, c1] = qks[i];
            bool has_mate = false;
            for (size_t j = 0; j < qks.size(); ++j) {
                auto [q2, c2] = qks[j];
                if ((q1 & q2) == 0 && (c1 | c2) == full) { has_mate = true; break; }
            }
            if (!has_mate) {
                any_fail = true;
                bad_q = q1;
                int sz = __builtin_popcount(q1);
                if (sz == min_sz) min_fail = true;
                if (sz == max_sz) max_fail = true;
            }
        }
        if (any_fail) {
            t3_no_sp_mate_any++;
            if (!printed_t3_ce) {
                printed_t3_ce = true;
                cout << "\n[T3 WITNESS n=6] Q0=" << bad_q << " has NO Strong-P mate! Arcs:";
                for (int u = 0; u < 6; ++u)
                    for (int v = 0; v < 6; ++v)
                        if ((G.adj[u] >> v) & 1) cout << " " << u << "->" << v;
                cout << "\n";
            }
        }
        if (min_fail) t3_no_sp_mate_min++;
        if (max_fail) t3_no_sp_mate_max++;
    }

    cout << "L221 toolkit escapers (n=6 ori SC Delta+<=2): " << esc_l221 << " / " << all_n6.size()
         << " (" << (100.0 * (all_n6.size() - esc_l221) / all_n6.size()) << "% hit)\n";
    cout << "With +SVD_CovA escapers: " << esc_covA << " / " << all_n6.size()
         << " (" << (100.0 * (all_n6.size() - esc_covA) / all_n6.size()) << "% hit)\n";
    cout << "Escaper breakdown: 2-out-reg=" << esc_2outreg
         << ", girth3=" << esc_girth3 << ", girth4=" << esc_girth4
         << ", girth5=" << esc_girth5 << ", girth6=" << esc_girth6
         << ", has_outtwin=" << esc_has_outtwin << ", has_intwin=" << esc_has_intwin << "\n";
    cout << "T3 (n=6 ori SC Delta+<=2): graphs with ANY QK lacking SP mate=" << t3_no_sp_mate_any
         << ", min-QK lacking mate=" << t3_no_sp_mate_min
         << ", max-QK lacking mate=" << t3_no_sp_mate_max << "\n";

    cout << "\nFirst 10 L221 escapers (n=6):\n";
    for (size_t idx = 0; idx < min<size_t>(10, escapers.size()); ++idx) {
        const auto& G = escapers[idx];
        cout << "  Esc#" << idx << " (girth=" << girth(G) << ", d+:";
        for (int u = 0; u < 6; ++u) cout << __builtin_popcount(G.adj[u]);
        cout << ", d-:";
        for (int u = 0; u < 6; ++u) cout << __builtin_popcount(G.radj[u]);
        cout << "):";
        for (int u = 0; u < 6; ++u)
            for (int v = 0; v < 6; ++v)
                if ((G.adj[u] >> v) & 1) cout << " " << u << "->" << v;
        cout << "\n";
    }
    return 0;
}
