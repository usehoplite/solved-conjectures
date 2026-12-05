#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool is_sf() const { for (int i = 0; i < n; ++i) if (!in[i]) return false; return true; }
    bool is_sc() const {
        if (n <= 1) return true;
        uint32_t vis = 1u, q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = out[u] & ~vis; vis |= nxt; q |= nxt; }
        if (vis != ((1u << n) - 1u)) return false;
        vis = 1u; q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = in[u] & ~vis; vis |= nxt; q |= nxt; }
        return vis == ((1u << n) - 1u);
    }
    Digraph induced(uint32_t mask) const {
        vector<int> idx;
        for (int i = 0; i < n; ++i) if (mask & (1u << i)) idx.push_back(i);
        int m = idx.size();
        Digraph H(m);
        for (int i = 0; i < m; ++i)
            for (int j = 0; j < m; ++j)
                if (out[idx[i]] & (1u << idx[j])) { H.out[i] |= (1u << j); H.in[j] |= (1u << i); }
        return H;
    }
};

// Coupled Strong-P Unit Propagation (SP-Prop):
// Returns false if it PROVES no Strong-P pair (Q1, Q2) of H satisfies:
//   in1 <= Q1, out1 cap Q1 = empty, in2 <= Q2, out2 cap Q2 = empty.
bool sp_prop_feasible(const Digraph& H, uint32_t in1, uint32_t out1, uint32_t in2, uint32_t out2) {
    int n = H.n;
    vector<uint32_t> r2in(n, 0), nm(n, 0);
    for (int v = 0; v < n; ++v) {
        uint32_t r1 = H.in[v] | (1u << v), r2 = r1, m = r1;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; r2 |= H.in[u]; }
        nm[v] = r1;
        r2in[v] = r2;
    }
    auto add_in = [&](int idx, int x) -> bool {
        uint32_t bit = (1u << x);
        uint32_t adj = H.out[x] | H.in[x];
        if (idx == 0) {
            if (out1 & bit) return false;
            if (in1 & bit) return true;
            in1 |= bit;
            out1 |= adj;
            out2 |= bit; // disjointness
        } else {
            if (out2 & bit) return false;
            if (in2 & bit) return true;
            in2 |= bit;
            out2 |= adj;
            out1 |= bit; // disjointness
        }
        if ((in1 & out1) || (in2 & out2) || (in1 & in2)) return false;
        return true;
    };

    // Initialize neighborhoods and disjointness for initial in1, in2
    uint32_t m = in1; in1 = 0;
    while (m) { int x = __builtin_ctz(m); m &= m - 1; if (!add_in(0, x)) return false; }
    m = in2; in2 = 0;
    while (m) { int x = __builtin_ctz(m); m &= m - 1; if (!add_in(1, x)) return false; }

    bool changed = true;
    while (changed) {
        changed = false;
        // 2-reachability unit propagation for Q1 and Q2
        for (int v = 0; v < n; ++v) {
            if (!(r2in[v] & in1)) {
                uint32_t c1 = r2in[v] & ~out1;
                if (!c1) return false;
                if (__builtin_popcount(c1) == 1) {
                    int x = __builtin_ctz(c1);
                    if (!add_in(0, x)) return false;
                    changed = true;
                }
            }
            if (!(r2in[v] & in2)) {
                uint32_t c2 = r2in[v] & ~out2;
                if (!c2) return false;
                if (__builtin_popcount(c2) == 1) {
                    int x = __builtin_ctz(c2);
                    if (!add_in(1, x)) return false;
                    changed = true;
                }
            }
            // 1-coverage unit propagation for Q1 U Q2
            if (!(nm[v] & (in1 | in2))) {
                uint32_t d1 = nm[v] & ~out1;
                uint32_t d2 = nm[v] & ~out2;
                if ((d1 | d2) == 0) return false;
                if (d1 == 0 && __builtin_popcount(d2) == 1) {
                    int x = __builtin_ctz(d2);
                    if (!add_in(1, x)) return false;
                    changed = true;
                } else if (d2 == 0 && __builtin_popcount(d1) == 1) {
                    int x = __builtin_ctz(d1);
                    if (!add_in(0, x)) return false;
                    changed = true;
                }
            }
        }
    }
    return true;
}

bool can_reduce_spprop(const Digraph& D, int depth = 0, string* reason = nullptr) {
    int n = D.n;
    if (n <= 4) { if (reason) *reason = "Base"; return true; }
    uint32_t full = (1u << n) - 1u;

    // 1. SubPath-3 (unconditional!)
    for (int u1 = 0; u1 < n; ++u1) {
        if (__builtin_popcount(D.in[u1]) != 1 || __builtin_popcount(D.out[u1]) != 1) continue;
        int p = __builtin_ctz(D.in[u1]), u2 = __builtin_ctz(D.out[u1]);
        if (u2 == p || __builtin_popcount(D.in[u2]) != 1 || __builtin_popcount(D.out[u2]) != 1) continue;
        int u3 = __builtin_ctz(D.out[u2]);
        if (u3 == p || u3 == u1 || __builtin_popcount(D.in[u3]) != 1 || __builtin_popcount(D.out[u3]) != 1) continue;
        int w = __builtin_ctz(D.out[u3]);
        if (w == p || w == u1 || w == u2) continue;
        uint32_t hmask = full ^ (1u << u1) ^ (1u << u2) ^ (1u << u3);
        vector<int> mp(n, -1); int idx = 0;
        for (int i = 0; i < n; ++i) if (hmask & (1u << i)) mp[i] = idx++;
        Digraph H = D.induced(hmask); H.add_arc(mp[p], mp[w]);
        if (H.is_sf() && can_reduce_spprop(H, depth + 1)) { if (reason) *reason = "SubPath-3"; return true; }
    }

    // 2. SubPath-2-SPProp
    for (int u1 = 0; u1 < n; ++u1) {
        if (__builtin_popcount(D.in[u1]) != 1 || __builtin_popcount(D.out[u1]) != 1) continue;
        int p = __builtin_ctz(D.in[u1]), u2 = __builtin_ctz(D.out[u1]);
        if (u2 == p || __builtin_popcount(D.in[u2]) != 1 || __builtin_popcount(D.out[u2]) != 1) continue;
        int w = __builtin_ctz(D.out[u2]);
        if (w == p || w == u1) continue;
        uint32_t hmask = full ^ (1u << u1) ^ (1u << u2);
        vector<int> mp(n, -1); int idx = 0;
        for (int i = 0; i < n; ++i) if (hmask & (1u << i)) mp[i] = idx++;
        Digraph H = D.induced(hmask); H.add_arc(mp[p], mp[w]);
        if (!H.is_sf()) continue;
        int pp = mp[p], pw = mp[w];
        // Bad state: p not in Q1 U Q2, w in Q1, Q2 cap N^-_H(p) = empty
        if (!sp_prop_feasible(H, 1u << pw, 1u << pp, 0, (1u << pp) | H.in[pp])) {
            if (can_reduce_spprop(H, depth + 1)) { if (reason) *reason = "SubPath-2-SPProp"; return true; }
        }
    }

    // 3. Sink-C2/C3
    vector<uint32_t> reach(n, 0);
    for (int i = 0; i < n; ++i) {
        uint32_t vis = (1u << i), q = (1u << i);
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = D.out[u] & ~vis; vis |= nxt; q |= nxt; }
        reach[i] = vis;
    }
    uint32_t seen_scc = 0;
    for (int i = 0; i < n; ++i) {
        if (seen_scc & (1u << i)) continue;
        uint32_t scc = 0;
        for (int j = 0; j < n; ++j) if ((reach[i] & (1u << j)) && (reach[j] & (1u << i))) scc |= (1u << j);
        seen_scc |= scc;
        if (scc == full) continue;
        bool is_sink = true;
        uint32_t m = scc;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; if (D.out[u] & ~scc) { is_sink = false; break; } }
        if (is_sink && (__builtin_popcount(scc) == 2 || __builtin_popcount(scc) == 3)) {
            Digraph H = D.induced(full ^ scc);
            if (H.n > 0 && H.is_sf() && can_reduce_spprop(H, depth + 1)) { if (reason) *reason = "Sink-C2/C3"; return true; }
        }
    }

    // 4. Adj-ID & NID-SP
    for (int v = 0; v < n; ++v) {
        uint32_t hmask = full ^ (1u << v);
        Digraph H = D.induced(hmask);
        if (!H.is_sf()) continue;
        for (int u = 0; u < n; ++u) {
            if (u == v) continue;
            if ((((D.in[u] & hmask) | (1u << u)) & ~D.in[v]) == 0 && can_reduce_spprop(H, depth + 1)) {
                if (reason) *reason = "Adj-ID"; return true;
            }
            if (!((D.out[u] | D.in[u]) & (1u << v)))
                if (((D.in[u] & hmask) & ~D.in[v]) == 0 && (D.out[v] & ~(D.out[u] & hmask)) == 0 && can_reduce_spprop(H, depth + 1)) {
                    if (reason) *reason = "NID-SP"; return true;
                }
        }
    }

    // 5. SVD-SPProp (subsumes SVD_HB+, SVD_CovA, SVD_QKProp+DisjHB-A!)
    for (int k = 0; k < n; ++k) {
        uint32_t hmask = full ^ (1u << k);
        Digraph H = D.induced(hmask);
        if (!H.is_sf()) continue;
        vector<int> mp(n, -1); int idx = 0;
        for (int i = 0; i < n; ++i) if (hmask & (1u << i)) mp[i] = idx++;
        auto map_mask = [&](uint32_t orig) {
            uint32_t res = 0;
            for (int i = 0; i < n; ++i) if ((orig & (1u << i)) && mp[i] != -1) res |= (1u << mp[i]);
            return res;
        };
        uint32_t Ak = map_mask(D.in[k]), Bk = map_mask(D.out[k]);
        uint32_t nmAk = Ak, m = Ak; while (m) { int x = __builtin_ctz(m); m &= m - 1; nmAk |= H.in[x]; }
        // Bad state 1: Q1 hits Bk \ nmAk and misses nmAk
        bool ok = true;
        uint32_t badB = Bk & ~nmAk;
        m = badB;
        while (m) {
            int b = __builtin_ctz(m); m &= m - 1;
            if (sp_prop_feasible(H, 1u << b, nmAk, 0, 0)) { ok = false; break; }
        }
        if (!ok) continue;
        // Bad state 2: neither Q1 nor Q2 hits Ak, and BOTH hit Bk \ Ak
        uint32_t bk_no_a = Bk & ~Ak;
        vector<int> bs; m = bk_no_a; while (m) { bs.push_back(__builtin_ctz(m)); m &= m - 1; }
        for (size_t i = 0; i < bs.size() && ok; ++i) {
            for (size_t j = i + 1; j < bs.size() && ok; ++j) {
                if (sp_prop_feasible(H, 1u << bs[i], Ak, 1u << bs[j], Ak)) ok = false;
            }
        }
        if (ok && can_reduce_spprop(H, depth + 1)) { if (reason) *reason = "SVD-SPProp"; return true; }
    }

    // 6. Peel-DomN+-SPProp (handles BOTH paired and unpaired d^+(u)=1!)
    for (int u = 0; u < n; ++u) {
        uint32_t Bu = D.out[u]; if (!Bu) continue;
        uint32_t rem = full ^ ((1u << u) | Bu); if (!rem) continue;
        Digraph H = D.induced(rem); if (!H.is_sf()) continue;
        vector<int> mp(n, -1); int idx = 0;
        for (int i = 0; i < n; ++i) if (rem & (1u << i)) mp[i] = idx++;
        auto map_mask = [&](uint32_t orig) {
            uint32_t res = 0;
            for (int i = 0; i < n; ++i) if ((orig & (1u << i)) && mp[i] != -1) res |= (1u << mp[i]);
            return res;
        };
        uint32_t Au = map_mask(D.in[u]);
        uint32_t nmAu = 0, m = Au; while (m) { int x = __builtin_ctz(m); m &= m - 1; nmAu |= H.in[x]; }
        uint32_t mb = Bu;
        while (mb) {
            int b1 = __builtin_ctz(mb); mb &= mb - 1;
            if ((Bu & ~(D.out[b1] | (1u << b1))) != 0) continue;
            uint32_t Ab1 = map_mask(D.in[b1]), Bb1 = map_mask(D.out[b1]), Sb1 = Ab1 | Bb1;
            uint32_t nmAb1 = Ab1; m = Ab1; while (m) { int x = __builtin_ctz(m); m &= m - 1; nmAb1 |= H.in[x]; }
            // Check Case 2 (both Q1, Q2 hit Au): need NOT (both hit Sb1 and neither hits Ab1)
            // Wait: if neither hits Ab1, both hit Bb1 \ Ab1; if one hits Ab1, b1 is already 1-covered!
            // Even simpler: if |Bu| == 1, b1 is the ONLY vertex in Bu, so hitting Ab1 already 1-covers Bu!
            // For |Bu| >= 2, we need b1 added to one of Q1, Q2 to 1-cover ALL of Bu, so we forbid BOTH hitting Sb1.
            uint32_t block_set = (__builtin_popcount(Bu) == 1) ? (Bb1 & ~Ab1) : Sb1;
            uint32_t forbid_ab = (__builtin_popcount(Bu) == 1) ? Ab1 : 0;
            bool ok = true;
            // Case 2 bad state: Q1 hits Au & block_set, Q2 hits Au & block_set (actually Q1 hits Au AND block_set!)
            vector<int> a_vs, b_vs;
            m = Au; while (m) { a_vs.push_back(__builtin_ctz(m)); m &= m - 1; }
            m = block_set; while (m) { b_vs.push_back(__builtin_ctz(m)); m &= m - 1; }
            // Wait: if Au is empty, Case 2 can't happen!
            for (int a1 : a_vs) for (int s1 : b_vs) {
                if (!ok) break;
                // quick check if {a1, s1} independent in H
                if (a1 != s1 && ((H.out[a1] | H.in[a1]) & (1u << s1))) continue;
                for (int a2 : a_vs) for (int s2 : b_vs) {
                    if (!ok) break;
                    if (a2 != s2 && ((H.out[a2] | H.in[a2]) & (1u << s2))) continue;
                    if (sp_prop_feasible(H, (1u << a1) | (1u << s1), forbid_ab, (1u << a2) | (1u << s2), forbid_ab))
                        ok = false;
                }
            }
            if (!ok) continue;
            // Case 3 bad state (neither Q1 nor Q2 hits Au):
            // First check if neither hits Au is even feasible!
            if (sp_prop_feasible(H, 0, Au, 0, Au)) {
                // Only handled if |Bu| == 1 (or b1 dominates Bu and we can add u to Q2 and b1 to Q1):
                // Actually works for ANY dominating b1 in Bu!! Because u in Q2 1-covers {u} U Bu,
                // and Q1 needs to 2-reach u (via nmAu) AND 2-reach Bu (via adding b1 to Q1, since b1 dominates Bu!)!
                //Wait: if b1 in Q1, Q1 1-reaches ALL of Bu!
                // Bad state in Case 3: neither hits Au, Q1 hits nmAu (or both do), Q1 misses nmAb1 (if |Bu|=1) and hits Sb1,
                // AND Q2 either misses nmAu OR hits Sb1!
                // Sufficient condition for Case 3: whenever neither hits Au and Q1 hits nmAu, Q1 cannot hit Sb1 (unless b1->u or |Bu|=1 & Q1 hits nmAb1)!
                bool b1_to_u = ((D.out[b1] & (1u << u)) != 0);
                if (!b1_to_u) {
                    if (Au == 0) { ok = false; }
                    else {
                        uint32_t bad_s = (__builtin_popcount(Bu) == 1) ? (Bb1 & ~nmAb1) : Sb1;
                        uint32_t out_extra = (__builtin_popcount(Bu) == 1) ? nmAb1 : 0;
                        vector<int> nm_vs, bs_vs;
                        m = nmAu; while (m) { nm_vs.push_back(__builtin_ctz(m)); m &= m - 1; }
                        m = bad_s; while (m) { bs_vs.push_back(__builtin_ctz(m)); m &= m - 1; }
                        for (int x : nm_vs) for (int y : bs_vs) {
                            if (!ok) break;
                            if (x != y && ((H.out[x] | H.in[x]) & (1u << y))) continue;
                            if (sp_prop_feasible(H, (1u << x) | (1u << y), Au | out_extra, 0, Au)) ok = false;
                        }
                    }
                }
            }
            if (ok && can_reduce_spprop(H, depth + 1)) { if (reason) *reason = "Peel-DomN+-SPProp"; return true; }
        }
    }

    // 7. ArcDel-SPProp
    if (depth < 8) {
        for (int x = 0; x < n; ++x) {
            uint32_t m = D.out[x];
            while (m) {
                int y = __builtin_ctz(m); m &= m - 1;
                if (__builtin_popcount(D.in[y]) < 2) continue;
                Digraph H = D; H.del_arc(x, y);
                if (!sp_prop_feasible(H, (1u << x) | (1u << y), 0, 0, 0)) {
                    if (can_reduce_spprop(H, depth + 1)) { if (reason) *reason = "ArcDel-SPProp"; return true; }
                }
            }
        }
    }
    return false;
}

uint64_t canon6(const Digraph& D) {
    int p[6] = {0,1,2,3,4,5};
    uint64_t best = ~0ULL;
    do {
        uint64_t code = 0;
        for (int i = 0; i < 6; ++i) {
            uint32_t row = 0, o = D.out[p[i]];
            for (int j = 0; j < 6; ++j) if (o & (1u << p[j])) row |= (1u << j);
            code = (code << 6) | row;
        }
        if (code < best) best = code;
    } while (next_permutation(p, p + 6));
    return best;
}

int main() {
    vector<Digraph> exh6; unordered_set<uint64_t> seen;
    vector<vector<uint32_t>> ch6(6);
    for (int u = 0; u < 6; ++u) {
        for (int v = 0; v < 6; ++v) if (v != u) ch6[u].push_back(1u << v);
        for (int v = 0; v < 6; ++v) if (v != u)
            for (int w = v + 1; w < 6; ++w) if (w != u) ch6[u].push_back((1u << v) | (1u << w));
    }
    Digraph cur(6);
    function<void(int)> g6 = [&](int u) {
        if (u == 6) { if (!cur.is_sc()) return; if (seen.insert(canon6(cur)).second) exh6.push_back(cur); return; }
        for (uint32_t mask : ch6[u]) {
            bool ok = true;
            for (int v = 0; v < u; ++v) if ((mask & (1u << v)) && (cur.out[v] & (1u << u))) { ok = false; break; }
            if (!ok) continue;
            cur.out[u] = mask;
            for (int v = 0; v < 6; ++v) if (mask & (1u << v)) cur.in[v] |= (1u << u);
            g6(u + 1);
            for (int v = 0; v < 6; ++v) if (mask & (1u << v)) cur.in[v] &= ~(1u << u);
        }
    };
    g6(0);

    int hit = 0;
    map<string, int> by_rule;
    vector<Digraph> esc;
    for (const auto& D : exh6) {
        string r;
        if (can_reduce_spprop(D, 0, &r)) { hit++; by_rule[r]++; }
        else esc.push_back(D);
    }
    cout << "SP-Prop Suite on n=6 OriSC Delta^+<=2: " << hit << "/638 (" << fixed << setprecision(1)
         << 100.0*hit/638 << "%), escapers=" << esc.size() << "\n";
    for (auto& [k, v] : by_rule) cout << "  " << k << ": " << v << "\n";
    cout << "Remaining escapers (" << esc.size() << "):\n";
    for (size_t i = 0; i < esc.size(); ++i) {
        const auto& D = esc[i];
        cout << "  S" << i+1 << " [";
        for (int u = 0; u < 6; ++u) cout << "(" << __builtin_popcount(D.in[u]) << "," << __builtin_popcount(D.out[u]) << ")";
        cout << "]:";
        for (int u = 0; u < 6; ++u) for (int v = 0; v < 6; ++v)
            if (D.out[u] & (1u << v)) cout << " " << u << "->" << v;
        cout << "\n";
    }

    mt19937 rng(123);
    cout << "\nRandom Delta^+<=2 OriSC n=7..12 (300 each):\n";
    for (int n = 7; n <= 12; ++n) {
        int tot = 0, h = 0;
        for (int t = 0; t < 300; ++t) {
            Digraph D(n); int tries = 0;
            while (true) {
                D = Digraph(n);
                for (int u = 0; u < n; ++u) {
                    int d = (rng() % 3 == 0) ? 1 : 2;
                    for (int k = 0; k < d; ++k) {
                        int v = rng() % n;
                        if (v == u || (D.out[v] & (1u << u))) continue;
                        D.add_arc(u, v);
                    }
                }
                if (D.is_sc()) break;
                if (++tries > 400) break;
            }
            if (!D.is_sc()) continue;
            tot++;
            if (can_reduce_spprop(D, 0)) h++;
        }
        cout << "  n=" << n << ": SP-Prop=" << h << "/" << tot << " (" << fixed << setprecision(1) << 100.0*h/tot << "%)\n";
    }
    return 0;
}
