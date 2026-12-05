#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    int out_deg(int u) const { return __builtin_popcount(out[u]); }
    int in_deg(int u) const { return __builtin_popcount(in[u]); }
    bool is_sf() const {
        for (int u = 0; u < n; ++u) if (in[u] == 0) return false;
        return true;
    }
    bool is_sc() const {
        if (n <= 1) return true;
        auto reach = [&](const vector<uint32_t>& adj) {
            uint32_t vis = 1u, q = 1u;
            while (q) {
                int u = __builtin_ctz(q);
                q &= q - 1;
                uint32_t nxt = adj[u] & ~vis;
                vis |= nxt;
                q |= nxt;
            }
            return vis == ((1u << n) - 1u);
        };
        return reach(out) && reach(in);
    }
    Digraph induced(uint32_t mask) const {
        vector<int> verts;
        for (int u = 0; u < n; ++u) if ((mask >> u) & 1u) verts.push_back(u);
        int m = (int)verts.size();
        Digraph H(m);
        int pos[32];
        memset(pos, -1, sizeof(pos));
        for (int i = 0; i < m; ++i) pos[verts[i]] = i;
        for (int i = 0; i < m; ++i) {
            uint32_t o = out[verts[i]] & mask;
            while (o) {
                int v = __builtin_ctz(o);
                o &= o - 1;
                H.add_arc(i, pos[v]);
            }
        }
        return H;
    }
};

// Sufficient combinatorial half-blocker check for subset S in H:
// Returns true if Pr_mu[Q cap S != empty] <= 1/2 for every mu in JSS(H).
// Checks: |S| <= 1, OR S is a clique (tournament/digon-clique), OR exists c in V(H) with S <= N^-[c] or S <= N^+[c].
bool is_half_blocked(const Digraph& H, uint32_t S) {
    if (__builtin_popcount(S) <= 1) return true;
    // Check if S is a tournament/clique (every pair in S is adjacent)
    bool clique = true;
    uint32_t tmp = S;
    while (tmp) {
        int u = __builtin_ctz(tmp);
        tmp &= tmp - 1;
        uint32_t others = S & ~(1u << u);
        if (((H.out[u] | H.in[u]) & others) != others) {
            clique = false;
            break;
        }
    }
    if (clique) return true;
    // Check exists c with S subset N^-[c] or S subset N^+[c]
    // Wait: if S subset N^-[c], then whenever Q hits S, c is 1-covered? No:
    // For QK incompatibility: if c in Q, Q misses N^+[c] U N^-[c], so Q hits S => c not in Q!
    // Wait: c not in Q gives Pr[Q hits S] <= 1 - p(c), which is NOT <= 1/2!
    // Correct HB condition: exists c with Pr[c in N^+[Q]] >= 1/2 and Q hits S => c not in N^+[Q]!
    // That holds iff N^-[c] <= N^pm[s] for every s in S, i.e., for every s in S, N^-[c] <= (H.out[s] | H.in[s] | (1u<<s))!
    // Wait: if s in N^-[c], then s -> c so s in Q DOES 1-cover c! We need s NOT in N^-[c] AND N^-[c] <= N^pm(s)!
    // Let's check exact condition: forall s in S, (c != s) and (s not-> c) and (N^-[c] subset (out[s] | in[s]))!
    for (int c = 0; c < H.n; ++c) {
        uint32_t Nmc = H.in[c] | (1u << c);
        // Check if every s in S is incompatible with EVERY x in Nmc (i.e. s != x and s adj x, so s not in Nmc and Nmc subset N^pm(s))
        if (S & Nmc) continue;
        bool ok = true;
        uint32_t t = S;
        while (t) {
            int s = __builtin_ctz(t);
            t &= t - 1;
            uint32_t adj_s = H.out[s] | H.in[s];
            if ((Nmc & adj_s) != Nmc) { ok = false; break; }
        }
        if (ok) return true;
    }
    return false;
}

// Check if two sets A, B are mutually adjacent (A perp B: no indep set hits both)
bool is_perp(const Digraph& H, uint32_t A, uint32_t B) {
    uint32_t t = A;
    while (t) {
        int u = __builtin_ctz(t);
        t &= t - 1;
        uint32_t adj_u = H.out[u] | H.in[u] | (1u << u);
        if ((B & adj_u) != B) return false;
    }
    return true;
}

// Try one step of pure deterministic Strong-P reduction.
// Returns true and sets next_graphs (usually 1 smaller graph, or 2 if disconnected) and rule_name.
bool reduce_step(const Digraph& D, vector<Digraph>& next_graphs, string& rule) {
    int n = D.n;
    uint32_t all = (1u << n) - 1u;
    next_graphs.clear();

    // 0. Disconnected check (weakly connected components)
    {
        uint32_t vis = 1u, q = 1u;
        while (q) {
            int u = __builtin_ctz(q);
            q &= q - 1;
            uint32_t nxt = (D.out[u] | D.in[u]) & ~vis;
            vis |= nxt;
            q |= nxt;
        }
        if (vis != all) {
            next_graphs.push_back(D.induced(vis));
            next_graphs.push_back(D.induced(all & ~vis));
            rule = "Disconn";
            return true;
        }
    }

    // 1. Sink-Vertex (|B|=1), Sink-Digon (C2), Sink-C3
    for (int s = 0; s < n; ++s) {
        if (D.out[s] == 0) {
            Digraph H = D.induced(all & ~(1u << s));
            if (H.is_sf()) {
                next_graphs.push_back(H);
                rule = "Sink";
                return true;
            }
        }
    }
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            if (D.has_arc(u, v) && D.has_arc(v, u)) {
                uint32_t B = (1u << u) | (1u << v);
                if (((D.out[u] | D.out[v]) & ~B) == 0 && n > 2) {
                    Digraph H = D.induced(all & ~B);
                    if (H.is_sf()) {
                        next_graphs.push_back(H);
                        rule = "SinkC2";
                        return true;
                    }
                }
            }
        }
    }
    for (int a = 0; a < n; ++a) {
        uint32_t oa = D.out[a];
        while (oa) {
            int b = __builtin_ctz(oa); oa &= oa - 1;
            uint32_t ob = D.out[b];
            while (ob) {
                int c = __builtin_ctz(ob); ob &= ob - 1;
                if (c != a && D.has_arc(c, a) && a < b && a < c) {
                    uint32_t B = (1u << a) | (1u << b) | (1u << c);
                    if (n > 3 && ((D.out[a] | D.out[b] | D.out[c]) & ~B) == 0) {
                        // Ensure B is induced C3 (no chords, or even with chords? C3 proof used C3)
                        if (!D.has_arc(b, a) && !D.has_arc(c, b) && !D.has_arc(a, c)) {
                            Digraph H = D.induced(all & ~B);
                            if (H.is_sf()) {
                                next_graphs.push_back(H);
                                rule = "SinkC3";
                                return true;
                            }
                        }
                    }
                }
            }
        }
    }

    // 2. Strong-P Single-Vertex Deletion (Unified HB+: H=D-k SF, B_k <= N^-_H[A_k], B_k half-blocked in H)
    for (int k = 0; k < n; ++k) {
        uint32_t hmask = all & ~(1u << k);
        // Quick SF check
        bool sf = true;
        uint32_t Bk = D.out[k];
        uint32_t t = Bk;
        while (t) {
            int b = __builtin_ctz(t); t &= t - 1;
            if ((D.in[b] & hmask) == 0) { sf = false; break; }
        }
        if (!sf) continue;
        Digraph H = D.induced(hmask);
        // Map Ak and Bk into H indices
        int pos[32]; int idx = 0;
        for (int u = 0; u < n; ++u) if ((hmask >> u) & 1u) pos[u] = idx++; else pos[u] = -1;
        uint32_t AkH = 0, BkH = 0;
        for (int u = 0; u < n; ++u) {
            if ((D.in[k] >> u) & 1u) AkH |= (1u << pos[u]);
            if ((D.out[k] >> u) & 1u) BkH |= (1u << pos[u]);
        }
        // Check BkH <= N^-_H[AkH]
        uint32_t reach2 = AkH;
        uint32_t ta = AkH;
        while (ta) {
            int a = __builtin_ctz(ta); ta &= ta - 1;
            reach2 |= H.in[a];
        }
        if ((BkH & ~reach2) != 0) continue;
        if (is_half_blocked(H, BkH)) {
            next_graphs.push_back(H);
            rule = "SVD_HB+";
            return true;
        }
    }

    // 3. Theorem B+ (L >= 3 subdivision path contraction) & Theorem E (3-ear deletion when d^-(w) >= 2)
    for (int u1 = 0; u1 < n; ++u1) {
        if (D.in_deg(u1) != 1 || D.out_deg(u1) != 1) continue;
        int p = __builtin_ctz(D.in[u1]);
        if (D.in_deg(p) == 1 && D.out_deg(p) == 1) continue; // start at first (1,1) vertex
        vector<int> path = {u1};
        int cur = __builtin_ctz(D.out[u1]);
        uint32_t pmask = (1u << u1);
        while (cur != p && D.in_deg(cur) == 1 && D.out_deg(cur) == 1 && !((pmask >> cur) & 1u)) {
            path.push_back(cur);
            pmask |= (1u << cur);
            cur = __builtin_ctz(D.out[cur]);
        }
        int w = cur;
        int L = (int)path.size();
        if (L >= 3 && p != w) {
            // Theorem B+ contraction
            uint32_t keep = all & ~pmask;
            Digraph Dp = D.induced(keep);
            int pos[32]; int idx = 0;
            for (int u = 0; u < n; ++u) if ((keep >> u) & 1u) pos[u] = idx++; else pos[u] = -1;
            Dp.add_arc(pos[p], pos[w]);
            next_graphs.push_back(Dp);
            rule = "ThmB+";
            return true;
        }
        if (L == 3 && D.in_deg(w) >= 2) {
            // Theorem E (also covers p == w!)
            Digraph H = D.induced(all & ~pmask);
            if (H.is_sf()) {
                next_graphs.push_back(H);
                rule = "ThmE";
                return true;
            }
        }
        if (L == 2 && p != w) {
            // Theorem C: contract {u1, u2} to p -> w, check witness v in V(D')\{w}
            uint32_t keep = all & ~pmask;
            int pos[32]; int idx = 0;
            for (int u = 0; u < n; ++u) if ((keep >> u) & 1u) pos[u] = idx++; else pos[u] = -1;
            Digraph Dp = D.induced(keep);
            Dp.add_arc(pos[p], pos[w]);
            int pp = pos[p], pw = pos[w];
            uint32_t allowed = ((Dp.in[pp] | (1u << pp)) & ~(1u << pw)) & (Dp.out[pw] | Dp.in[pw]);
            for (int v = 0; v < Dp.n; ++v) {
                if (v == pw) continue;
                uint32_t Nmv = Dp.in[v] | (1u << v);
                if ((Nmv & allowed) == Nmv) {
                    next_graphs.push_back(Dp);
                    rule = "ThmC";
                    return true;
                }
            }
            // Theorem C+: if w -> p and d^-(p) >= 2, reverse w -> p to p -> w in D''
            if (D.has_arc(w, p) && D.in_deg(p) >= 2) {
                Digraph Dpp = Dp;
                Dpp.out[pw] &= ~(1u << pp);
                Dpp.in[pp] &= ~(1u << pw);
                uint32_t allowed2 = ((Dpp.in[pp] | (1u << pp)) & ~(1u << pw)) & (Dpp.out[pw] | Dpp.in[pw]);
                for (int v = 0; v < Dpp.n; ++v) {
                    if (v == pw) continue;
                    uint32_t Nmv = Dpp.in[v] | (1u << v);
                    if ((Nmv & allowed2) == Nmv) {
                        next_graphs.push_back(Dpp);
                        rule = "ThmC+";
                        return true;
                    }
                }
            }
        }
    }

    // 4. Theorems A / A+ / A++ and D / D+ (2-step bridge u1 -> u2 -> W with iterative peeling)
    for (int u1 = 0; u1 < n; ++u1) {
        uint32_t ou1 = D.out[u1];
        while (ou1) {
            int u2 = __builtin_ctz(ou1); ou1 &= ou1 - 1;
            uint32_t W = D.out[u2] & ~(1u << u1);
            uint32_t Z = (1u << u1) | (1u << u2) | W;
            // Must have N^+(u1) <= Z
            if ((D.out[u1] & ~Z) != 0) continue;
            // Iteratively peel sources from D - Z
            uint32_t rem = all & ~Z;
            uint32_t S = 0;
            bool changed = true;
            while (changed) {
                changed = false;
                uint32_t t = rem;
                while (t) {
                    int x = __builtin_ctz(t); t &= t - 1;
                    if ((D.in[x] & rem) == 0) {
                        rem &= ~(1u << x);
                        S |= (1u << x);
                        changed = true;
                    }
                }
            }
            if (rem == 0) continue; // H must be nonempty
            uint32_t A1 = D.in[u1] & rem;
            if (A1 == 0) continue;
            uint32_t A2 = D.in[u2] & rem;

            // Check if S can be partitioned into S_cov U S_add
            // All s in S must be 2-reached by u2 in D[Z U S]
            uint32_t ZS = Z | S;
            uint32_t r1_u2 = (1u << u2) | (D.out[u2] & ZS);
            uint32_t r2_u2 = r1_u2;
            {
                uint32_t t = r1_u2;
                while (t) { int x = __builtin_ctz(t); t &= t - 1; r2_u2 |= (D.out[x] & ZS); }
            }
            if ((S & ~r2_u2) != 0) continue;

            // Vertices in S not 1-covered by u1 (or u2, though u2's out-neighbors are in W) need S_add
            uint32_t cov_u1 = D.out[u1] & S;
            uint32_t must_add = S & ~cov_u1;
            // Try S_add = must_add (smallest) — check if S_add is indep and non-adj to u1
            bool sadd_ok = true;
            if (must_add) {
                uint32_t t = must_add;
                while (t) {
                    int s = __builtin_ctz(t); t &= t - 1;
                    if (((D.out[s] | D.in[s]) & (must_add | (1u << u1))) != 0) {
                        sadd_ok = false; break;
                    }
                }
            }
            if (!sadd_ok) continue;
            uint32_t Sadd = must_add;
            uint32_t B_add = 0;
            {
                uint32_t t = Sadd;
                while (t) { int s = __builtin_ctz(t); t &= t - 1; B_add |= (D.out[s] & rem); }
            }

            Digraph H = D.induced(rem);
            int pos[32]; int idx = 0;
            for (int u = 0; u < n; ++u) if ((rem >> u) & 1u) pos[u] = idx++; else pos[u] = -1;
            auto map_mask = [&](uint32_t M) {
                uint32_t res = 0;
                while (M) { int u = __builtin_ctz(M); M &= M - 1; res |= (1u << pos[u]); }
                return res;
            };
            uint32_t A1H = map_mask(A1);
            uint32_t A2H = map_mask(A2);
            uint32_t BH = map_mask(B_add);

            if (A2H == 0) {
                // Theorem A / A+ / A++
                uint32_t NmA1 = A1H;
                uint32_t ta = A1H;
                while (ta) { int a = __builtin_ctz(ta); ta &= ta - 1; NmA1 |= H.in[a]; }
                if ((BH & ~NmA1) == 0 && is_half_blocked(H, A1H | BH)) {
                    next_graphs.push_back(H);
                    rule = (S == 0 ? "ThmA" : (BH == 0 ? "ThmA+" : "ThmA++"));
                    return true;
                }
            } else {
                // Theorem D / D+
                if (BH != 0) continue; // D+ with B_add=0
                if (S != 0 && !is_perp(H, A1H, A2H)) continue;
                if (!is_half_blocked(H, A1H)) continue;
                // Subcase D1: u2 ->^{<=2} u1 in D[Z] and A2 half-blocked in H
                bool u2_to_u1 = D.has_arc(u2, u1) || ((D.out[u2] & D.in[u1] & Z) != 0);
                if (u2_to_u1 && is_half_blocked(H, A2H)) {
                    next_graphs.push_back(H);
                    rule = (S == 0 ? "ThmD1" : "ThmD1+");
                    return true;
                }
                // Subcase D2: exists v in A1 such that N^-_H[v] subset N^pm_H(a2) for all a2 in A2
                uint32_t tv = A1H;
                while (tv) {
                    int v = __builtin_ctz(tv); tv &= tv - 1;
                    uint32_t Nmv = H.in[v] | (1u << v);
                    if (Nmv & A2H) continue;
                    bool ok = true;
                    uint32_t t2 = A2H;
                    while (t2) {
                        int a2 = __builtin_ctz(t2); t2 &= t2 - 1;
                        uint32_t adj2 = H.out[a2] | H.in[a2];
                        if ((Nmv & adj2) != Nmv) { ok = false; break; }
                    }
                    if (ok) {
                        next_graphs.push_back(H);
                        rule = (S == 0 ? "ThmD2" : "ThmD2+");
                        return true;
                    }
                }
            }
        }
    }

    // 5. Strong-P Digon Deletion (0<->1, H=D-{0,1} SF, S0 HB, S1 HB, and B0 perp B1 or B0 U B1 <= N^-_H[A0 U A1])
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            if (!D.has_arc(u, v) || !D.has_arc(v, u)) continue;
            uint32_t hmask = all & ~((1u << u) | (1u << v));
            if (hmask == 0) continue;
            Digraph H = D.induced(hmask);
            if (!H.is_sf()) continue;
            int pos[32]; int idx = 0;
            for (int x = 0; x < n; ++x) if ((hmask >> x) & 1u) pos[x] = idx++; else pos[x] = -1;
            auto map_mask = [&](uint32_t M) {
                uint32_t res = 0;
                while (M) { int x = __builtin_ctz(M); M &= M - 1; res |= (1u << pos[x]); }
                return res;
            };
            uint32_t A0 = map_mask(D.in[u] & hmask), B0 = map_mask(D.out[u] & hmask);
            uint32_t A1 = map_mask(D.in[v] & hmask), B1 = map_mask(D.out[v] & hmask);
            if (!is_half_blocked(H, A0 | B0) || !is_half_blocked(H, A1 | B1)) continue;
            bool cond3 = ((B0 & B1) == 0 && is_perp(H, B0, B1));
            if (!cond3) {
                uint32_t A01 = A0 | A1;
                uint32_t reach2 = A01;
                uint32_t t = A01;
                while (t) { int a = __builtin_ctz(t); t &= t - 1; reach2 |= H.in[a]; }
                if (((B0 | B1) & ~reach2) == 0) cond3 = true;
            }
            if (cond3) {
                next_graphs.push_back(H);
                rule = "DigonDel";
                return true;
            }
        }
    }

    // 6. Kernel-Module Collapse (2-vertex twin module M={u,v} with u->v or u<->v or non-adj: every 2-vertex graph has a kernel!)
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            uint32_t ext = all & ~((1u << u) | (1u << v));
            if ((D.out[u] & ext) == (D.out[v] & ext) && (D.in[u] & ext) == (D.in[v] & ext)) {
                // {u, v} is a 2-vertex module! Every 2-vertex digraph has a kernel ({u} if u->v, {v} if v->u, {u,v} if non-adj)
                // Collapse {u, v} to u (delete v)
                Digraph H = D.induced(all & ~(1u << v));
                if (H.is_sf()) {
                    next_graphs.push_back(H);
                    rule = "TwinMod";
                    return true;
                }
            }
        }
    }

    return false;
}

bool fully_reduces(const Digraph& D, map<string, int>& rule_counts, int base_n = 4) {
    if (D.n <= base_n) return true;
    vector<Digraph> nxt;
    string rule;
    if (!reduce_step(D, nxt, rule)) return false;
    rule_counts[rule]++;
    for (const auto& G : nxt) {
        if (!fully_reduces(G, rule_counts, base_n)) return false;
    }
    return true;
}

void collect_reductions(const Digraph& D, vector<pair<string, vector<Digraph>>>& cands, int max_cands = 4) {
    vector<Digraph> nxt; string r;
    if (reduce_step(D, nxt, r)) cands.push_back({r, nxt});
    if ((int)cands.size() >= max_cands) return;
    int n = D.n;
    uint32_t all = (1u << n) - 1u;
    for (int k = 0; k < n && (int)cands.size() < max_cands; ++k) {
        uint32_t hmask = all & ~(1u << k);
        bool sf = true;
        uint32_t t = D.out[k];
        while (t) { int b = __builtin_ctz(t); t &= t - 1; if ((D.in[b] & hmask) == 0) { sf = false; break; } }
        if (!sf) continue;
        Digraph H = D.induced(hmask);
        int pos[32]; int idx = 0;
        for (int u = 0; u < n; ++u) if ((hmask >> u) & 1u) pos[u] = idx++; else pos[u] = -1;
        uint32_t AkH = 0, BkH = 0;
        for (int u = 0; u < n; ++u) {
            if ((D.in[k] >> u) & 1u) AkH |= (1u << pos[u]);
            if ((D.out[k] >> u) & 1u) BkH |= (1u << pos[u]);
        }
        uint32_t reach2 = AkH, ta = AkH;
        while (ta) { int a = __builtin_ctz(ta); ta &= ta - 1; reach2 |= H.in[a]; }
        if ((BkH & ~reach2) != 0) continue;
        if (is_half_blocked(H, BkH)) {
            bool dup = (!cands.empty() && cands[0].second.size() == 1 && cands[0].second[0].out == H.out);
            if (!dup) cands.push_back({"SVD_HB+", {H}});
        }
    }
}

bool fully_reduces_bt(const Digraph& D, int base_n, int& budget) {
    if (D.n <= base_n) return true;
    if (budget <= 0) return false;
    vector<pair<string, vector<Digraph>>> cands;
    collect_reductions(D, cands, 4);
    for (auto& [r, nxt] : cands) {
        if (budget <= 0) return false;
        budget--;
        bool ok = true;
        for (const auto& G : nxt) {
            if (!fully_reduces_bt(G, base_n, budget)) { ok = false; break; }
        }
        if (ok) return true;
    }
    return false;
}

Digraph sample_sc_bounded(int n, bool bound_out, bool allow_digons, mt19937& rng) {
    // Build a random SC digraph with max out-deg <= 2 (if bound_out) or max in-deg <= 2 (if !bound_out)
    // Start with a random Hamiltonian cycle (guarantees SC, all degs = 1) and add random valid arcs.
    vector<int> perm(n);
    iota(perm.begin(), perm.end(), 0);
    shuffle(perm.begin(), perm.end(), rng);
    Digraph D(n);
    for (int i = 0; i < n; ++i) D.add_arc(perm[i], perm[(i + 1) % n]);
    vector<pair<int,int>> cand;
    for (int u = 0; u < n; ++u)
        for (int v = 0; v < n; ++v)
            if (u != v && !D.has_arc(u, v)) cand.push_back({u, v});
    shuffle(cand.begin(), cand.end(), rng);
    uniform_real_distribution<double> prob(0.0, 1.0);
    double p_add = 0.25 + 0.55 * prob(rng); // vary density
    for (auto [u, v] : cand) {
        if (!allow_digons && D.has_arc(v, u)) continue;
        if (bound_out && D.out_deg(u) >= 2) continue;
        if (!bound_out && D.in_deg(v) >= 2) continue;
        if (prob(rng) < p_add) D.add_arc(u, v);
    }
    return D;
}

int main() {
    mt19937 rng(20261205);
    const int N_SAMPLES = 2000;
    cout << "=== Pure Deterministic Strong-P Reduction Screen (Base n <= 4, N=" << N_SAMPLES << "/n) ===\n\n";

    for (int mode = 0; mode < 4; ++mode) {
        bool bound_out = (mode < 2);
        bool allow_dig = (mode % 2 == 1);
        string label = string(bound_out ? "Delta+<=2 " : "Delta-<=2 ") + (allow_dig ? "GenSC" : "OriSC");
        cout << "--- " << label << " ---\n";
        vector<Digraph> esc6, esc7;
        for (int n = 6; n <= 12; ++n) {
            int hit1 = 0, full4 = 0, full4_bt = 0, full5_bt = 0;
            map<string, int> rcounts;
            for (int t = 0; t < N_SAMPLES; ++t) {
                Digraph D = sample_sc_bounded(n, bound_out, allow_dig, rng);
                vector<Digraph> nxt; string r;
                if (reduce_step(D, nxt, r)) hit1++;
                else {
                    if (n == 6 && esc6.size() < 2) esc6.push_back(D);
                    if (n == 7 && esc7.size() < 2) esc7.push_back(D);
                }
                map<string, int> loc;
                if (fully_reduces(D, loc, 4)) {
                    full4++;
                    for (auto& [k, v] : loc) rcounts[k] += v;
                }
                int b4 = 24;
                if (fully_reduces_bt(D, 4, b4)) full4_bt++;
                int b5 = 24;
                if (fully_reduces_bt(D, 5, b5)) full5_bt++;
            }
            cout << "  n=" << setw(2) << n
                 << ": 1-step=" << fixed << setprecision(1) << (100.0 * hit1 / N_SAMPLES) << "%"
                 << ", FULL(n<=4)=" << (100.0 * full4 / N_SAMPLES) << "%"
                 << ", BT(n<=4)=" << (100.0 * full4_bt / N_SAMPLES) << "%"
                 << ", BT(n<=5)=" << (100.0 * full5_bt / N_SAMPLES) << "%";
            cout << "  [top:";
            vector<pair<int,string>> top;
            for (auto& [k, v] : rcounts) top.push_back({v, k});
            sort(top.rbegin(), top.rend());
            for (int i = 0; i < min(4, (int)top.size()); ++i)
                cout << " " << top[i].second << "=" << top[i].first;
            cout << "]\n";
        }
        if (!esc6.empty()) {
            cout << "  Genuine 1-step n=6 escaper arcs: ";
            auto& E = esc6[0];
            for (int u = 0; u < E.n; ++u)
                for (int v = 0; v < E.n; ++v)
                    if (E.has_arc(u, v)) cout << u << "->" << v << " ";
            cout << "\n";
        }
        if (!esc7.empty()) {
            cout << "  Genuine 1-step n=7 escaper arcs: ";
            auto& E = esc7[0];
            for (int u = 0; u < E.n; ++u)
                for (int v = 0; v < E.n; ++v)
                    if (E.has_arc(u, v)) cout << u << "->" << v << " ";
            cout << "\n";
        }
        cout << "\n";
    }
    return 0;
}
