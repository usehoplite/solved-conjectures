#include <algorithm>
#include <array>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <random>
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

bool is_pair_hit(const Digraph& H, uint32_t S) {
    uint32_t m = S;
    while (m) {
        int u = __builtin_ctz(m);
        if ((H.radj[u] & ~S) == 0) return true;
        m &= m - 1;
    }
    return false;
}

// Pure deterministic Strong-P reducer (base n <= 4)
// mode 0: L221 baseline (Sink-1/C2/C3, Path3, SVD_HB+, Repaired DigonDel)
// mode 1: L221 + NEW (Adj-ID, NID-SP, Peel-DomN+)
bool reduce_det_sp(const Digraph& D, int mode, int& budget) {
    if (D.n <= 4) return true;
    if (budget <= 0) return false;
    budget--;
    uint32_t full = (1u << D.n) - 1;

    // 1. Sink vertex
    for (int u = 0; u < D.n; ++u) {
        if (D.adj[u] == 0) {
            Digraph H = induced(D, full ^ (1u << u));
            if (is_sf(H) && reduce_det_sp(H, mode, budget)) return true;
        }
    }

    // 2. Sink-C2 / Sink-C3 / Disconnected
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
            if (((reach[u] >> v) & 1) && ((reach[v] >> u) & 1)) { scc |= (1u << v); seen[v] = true; }
        if (scc == full) continue;
        bool is_sink = true;
        uint32_t m = scc;
        while (m) { int v = __builtin_ctz(m); if (D.adj[v] & ~scc) { is_sink = false; break; } m &= m - 1; }
        if (is_sink) {
            int sz = __builtin_popcount(scc);
            if (sz <= 3) {
                Digraph H = induced(D, full ^ scc);
                if (is_sf(H)) {
                    // Check if scc is C2 or C3 (or any 2/3-vertex SC with C2/C3)
                    // For sz=2, SC implies C2. For sz=3, check if induced is C3 (no digon) or has a vertex 1-covering all 3 (kernel)
                    bool ok_scc = (sz <= 2);
                    if (sz == 3) {
                        Digraph C = induced(D, scc);
                        // Either C3 (all d+=1) or has a dominating vertex (kernel of size 1)
                        bool all1 = true, has_dom = false;
                        for (int i = 0; i < 3; ++i) {
                            int d = __builtin_popcount(C.adj[i]);
                            if (d != 1) all1 = false;
                            if (d == 2) has_dom = true;
                        }
                        ok_scc = all1 || has_dom; // note: if has_dom, every 3v SC has C3 or digon+dom; Wait: strictly Sink-C3 is all1!
                        ok_scc = all1;
                    }
                    if (ok_scc && reduce_det_sp(H, mode, budget)) return true;
                }
            }
        }
    }

    // 3. Path-3 contraction (Thm B): p -> u1 -> u2 -> u3 -> w, d+(ui)=d-(ui)=1, p != w
    for (int u1 = 0; u1 < D.n; ++u1) {
        if (__builtin_popcount(D.adj[u1]) != 1 || __builtin_popcount(D.radj[u1]) != 1) continue;
        int p = __builtin_ctz(D.radj[u1]);
        int u2 = __builtin_ctz(D.adj[u1]);
        if (u2 == p || __builtin_popcount(D.adj[u2]) != 1 || __builtin_popcount(D.radj[u2]) != 1) continue;
        int u3 = __builtin_ctz(D.adj[u2]);
        if (u3 == p || u3 == u1 || __builtin_popcount(D.adj[u3]) != 1 || __builtin_popcount(D.radj[u3]) != 1) continue;
        int w = __builtin_ctz(D.adj[u3]);
        if (w == p || w == u1 || w == u2) continue;
        uint32_t keep = full ^ (1u << u1) ^ (1u << u2) ^ (1u << u3);
        int map_v[16], idx = 0;
        for (int i = 0; i < D.n; ++i) map_v[i] = ((keep >> i) & 1) ? idx++ : -1;
        Digraph H = induced(D, keep);
        H.adj[map_v[p]] |= (1u << map_v[w]);
        H.build_radj();
        if (is_sf(H) && reduce_det_sp(H, mode, budget)) return true;
    }

    // 4. NEW (mode >= 1): Adj-ID and NID-SP (single-vertex deletion, O(n^2) check, always try first!)
    if (mode >= 1) {
        for (int v = 0; v < D.n; ++v) {
            Digraph H = induced(D, full ^ (1u << v));
            if (!is_sf(H)) continue;
            bool hit = false;
            for (int u = 0; u < D.n; ++u) {
                if (u == v) continue;
                uint32_t radj_u_H = D.radj[u] & ~(1u << v);
                // Adj-ID: u -> v and N^-_H(u) <= N^-_D(v)
                if (((D.adj[u] >> v) & 1) && ((radj_u_H & ~D.radj[v]) == 0)) { hit = true; break; }
                // NID-SP: u not adj v, N^-_H(u) <= N^-_D(v), N^+(v) <= N^+(u)
                if (!((D.adj[u] >> v) & 1) && !((D.adj[v] >> u) & 1)) {
                    if (((radj_u_H & ~D.radj[v]) == 0) && ((D.adj[v] & ~D.adj[u]) == 0)) { hit = true; break; }
                }
            }
            if (hit && reduce_det_sp(H, mode, budget)) return true;
        }
    }

    // 5. SVD_HB+
    for (int k = 0; k < D.n; ++k) {
        Digraph H = induced(D, full ^ (1u << k));
        if (!is_sf(H)) continue;
        int map_v[16], idx = 0;
        for (int u = 0; u < D.n; ++u) map_v[u] = (u == k) ? -1 : idx++;
        uint32_t Ak = 0, Bk = 0;
        for (int u = 0; u < D.n; ++u) if (u != k) {
            if ((D.radj[k] >> u) & 1) Ak |= (1u << map_v[u]);
            if ((D.adj[k] >> u) & 1) Bk |= (1u << map_v[u]);
        }
        uint32_t r2 = Ak;
        uint32_t m = Ak;
        while (m) { int a = __builtin_ctz(m); r2 |= H.radj[a]; m &= m - 1; }
        if ((Bk & ~r2) == 0 && is_struct_hb(H, Bk)) {
            if (reduce_det_sp(H, mode, budget)) return true;
        }
    }

    // 6. Repaired DigonDel
    for (int u = 0; u < D.n; ++u) {
        for (int v = u + 1; v < D.n; ++v) {
            if (!(((D.adj[u] >> v) & 1) && ((D.adj[v] >> u) & 1))) continue;
            uint32_t keep = full ^ (1u << u) ^ (1u << v);
            if (keep == 0) continue;
            Digraph H = induced(D, keep);
            if (!is_sf(H)) continue;
            int map_v[16], idx = 0;
            for (int x = 0; x < D.n; ++x) map_v[x] = ((keep >> x) & 1) ? idx++ : -1;
            uint32_t A0 = 0, B0 = 0, A1 = 0, B1 = 0;
            for (int x = 0; x < D.n; ++x) if (map_v[x] >= 0) {
                int mx = map_v[x];
                if ((D.radj[u] >> x) & 1) A0 |= (1u << mx);
                if ((D.adj[u] >> x) & 1) B0 |= (1u << mx);
                if ((D.radj[v] >> x) & 1) A1 |= (1u << mx);
                if ((D.adj[v] >> x) & 1) B1 |= (1u << mx);
            }
            uint32_t S0 = A0 | B0, S1 = A1 | B1;
            if (!is_struct_hb(H, S0) || !is_struct_hb(H, S1)) continue;
            // Cond (i): (B0 \ (A0 U A1)) perp (B1 \ (A0 U A1))
            uint32_t X0 = B0 & ~(A0 | A1), X1 = B1 & ~(A0 | A1);
            bool cond1 = ((X0 & X1) == 0);
            if (cond1) {
                uint32_t m0 = X0;
                while (m0 && cond1) {
                    int b0 = __builtin_ctz(m0);
                    if (((H.adj[b0] | H.radj[b0]) & X1) != X1) cond1 = false;
                    m0 &= m0 - 1;
                }
            }
            // Repaired Cond (ii): B0 <= A1 U N^-_H[A0] AND B1 <= A0 U N^-_H[A1]
            uint32_t r0 = A0 | A1, r1 = A0 | A1;
            uint32_t m = A0; while (m) { r0 |= H.radj[__builtin_ctz(m)]; m &= m - 1; }
            m = A1; while (m) { r1 |= H.radj[__builtin_ctz(m)]; m &= m - 1; }
            bool cond2 = ((B0 & ~r0) == 0) && ((B1 & ~r1) == 0);
            if ((cond1 || cond2) && reduce_det_sp(H, mode, budget)) return true;
        }
    }

    // 7. NEW (mode >= 1): Peel-DomN+ (Dominated-Out-Neighborhood Peeling)
    if (mode >= 1) {
        for (int u = 0; u < D.n; ++u) {
            uint32_t Bu_D = D.adj[u];
            if (Bu_D == 0) continue;
            uint32_t M = (1u << u) | Bu_D;
            uint32_t keep = full ^ M;
            if (__builtin_popcount(keep) < 2) continue;
            Digraph H = induced(D, keep);
            if (!is_sf(H)) continue;
            int map_v[16], idx = 0;
            for (int x = 0; x < D.n; ++x) map_v[x] = ((keep >> x) & 1) ? idx++ : -1;
            uint32_t Au = 0;
            for (int x = 0; x < D.n; ++x) if (map_v[x] >= 0 && ((D.radj[u] >> x) & 1)) Au |= (1u << map_v[x]);
            if (Au == 0 || !is_pair_hit(H, Au)) continue;
            // Check if Au is HB (then unconditional Peel-N+! No b1 needed!)
            if (is_struct_hb(H, Au)) {
                if (reduce_det_sp(H, mode, budget)) return true;
                continue;
            }
            // Otherwise check for dominating b1 in Bu_D
            uint32_t mb = Bu_D;
            while (mb) {
                int b1 = __builtin_ctz(mb);
                mb &= mb - 1;
                if ((Bu_D & ~((1u << b1) | D.adj[b1])) != 0) continue;
                // Compute Sb1 in H (or only N^+(b1) cap H if |Bu_D| == 1)
                uint32_t Sb1 = 0;
                bool single_b = (__builtin_popcount(Bu_D) == 1);
                for (int x = 0; x < D.n; ++x) if (map_v[x] >= 0) {
                    if ((D.adj[b1] >> x) & 1) Sb1 |= (1u << map_v[x]);
                    if (!single_b && ((D.radj[b1] >> x) & 1)) Sb1 |= (1u << map_v[x]);
                }
                bool ok3 = is_struct_hb(H, Sb1);
                if (!ok3) {
                    // Cond (3b): exists a* in Au \ Sb1 with (Au \ {a*}) struct HB and a* adj to all of Sb1
                    uint32_t cand = Au & ~Sb1;
                    while (cand) {
                        int astar = __builtin_ctz(cand);
                        cand &= cand - 1;
                        uint32_t nbr = H.adj[astar] | H.radj[astar];
                        if ((nbr & Sb1) == Sb1 && is_struct_hb(H, Au ^ (1u << astar))) {
                            ok3 = true; break;
                        }
                    }
                }
                if (ok3 && reduce_det_sp(H, mode, budget)) return true;
            }
        }
    }

    return false;
}

Digraph random_sc(int n, bool delta_plus_2, bool oriented, mt19937& rng) {
    Digraph D; D.n = n;
    while (true) {
        D.adj.fill(0);
        if (delta_plus_2) {
            for (int u = 0; u < n; ++u) {
                int deg = (rng() % 2 == 0) ? 1 : 2;
                int added = 0;
                for (int tries = 0; tries < 20 && added < deg; ++tries) {
                    int v = rng() % n;
                    if (v == u || ((D.adj[u] >> v) & 1)) continue;
                    if (oriented && ((D.adj[v] >> u) & 1)) continue;
                    D.adj[u] |= (1u << v);
                    added++;
                }
            }
        } else {
            // Delta^- <= 2
            for (int v = 0; v < n; ++v) {
                int deg = (rng() % 2 == 0) ? 1 : 2;
                int added = 0;
                for (int tries = 0; tries < 20 && added < deg; ++tries) {
                    int u = rng() % n;
                    if (u == v || ((D.adj[u] >> v) & 1)) continue;
                    if (oriented && ((D.adj[v] >> u) & 1)) continue;
                    D.adj[u] |= (1u << v);
                    added++;
                }
            }
        }
        D.build_radj();
        if (is_sc(D)) return D;
    }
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
    // 1. Exhaustive n=6 oriented SC Delta^+ <= 2
    vector<uint32_t> opts[6];
    for (int u = 0; u < 6; ++u) {
        for (int v = 0; v < 6; ++v) if (v != u) opts[u].push_back(1u << v);
        for (int v = 0; v < 6; ++v) if (v != u)
            for (int w = v + 1; w < 6; ++w) if (w != u)
                opts[u].push_back((1u << v) | (1u << w));
    }
    unordered_set<uint64_t> seen;
    vector<Digraph> all_n6;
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
                            if (seen.insert(canonical_code_6(D)).second) all_n6.push_back(D);
                        }
                    }
                }
            }
        }
    }
    int h0 = 0, h1 = 0;
    for (const auto& G : all_n6) {
        int b0 = 200, b1 = 200;
        if (reduce_det_sp(G, 0, b0)) h0++;
        if (reduce_det_sp(G, 1, b1)) h1++;
    }
    cout << fixed << setprecision(1);
    cout << "EXHAUSTIVE n=6 ori SC Delta+<=2 (N=" << all_n6.size() << "): "
         << "L221=" << h0 << " (" << 100.0*h0/all_n6.size() << "%), "
         << "+NEW=" << h1 << " (" << 100.0*h1/all_n6.size() << "%)\n\n";

    // 2. Random benchmarks n=6..12 (N=1000 per (class, n))
    mt19937 rng(20261205);
    struct Spec { string name; bool dp2; bool ori; };
    vector<Spec> specs = {
        {"Delta+<=2 OriSC", true, true},
        {"Delta+<=2 GenSC", true, false},
        {"Delta-<=2 OriSC", false, true},
        {"Delta-<=2 GenSC", false, false},
    };
    cout << "Class             |  n=6 (L221->NEW) |  n=7 (L221->NEW) |  n=8 (L221->NEW) |  n=9 (L221->NEW) | n=10 (L221->NEW) | n=11 (L221->NEW) | n=12 (L221->NEW)\n";
    for (const auto& sp : specs) {
        cout << left << setw(17) << sp.name;
        for (int n = 6; n <= 12; ++n) {
            int N = 1000;
            int c0 = 0, c1 = 0;
            for (int t = 0; t < N; ++t) {
                Digraph G = random_sc(n, sp.dp2, sp.ori, rng);
                int b0 = 150, b1 = 150;
                if (reduce_det_sp(G, 0, b0)) c0++;
                if (reduce_det_sp(G, 1, b1)) c1++;
            }
            cout << " | " << setw(4) << (100.0*c0/N) << "%->" << setw(4) << (100.0*c1/N) << "%";
        }
        cout << "\n";
    }
    return 0;
}
