#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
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
                if (out[idx[i]] & (1u << idx[j])) {
                    H.out[i] |= (1u << j);
                    H.in[j] |= (1u << i);
                }
        return H;
    }
};

// Check if two sets X, Y in H are disjoint and complete (X perp Y):
// no independent set of H can intersect both X and Y.
bool is_perp(const Digraph& H, uint32_t X, uint32_t Y) {
    if (X & Y) return false;
    uint32_t m = X;
    while (m) {
        int x = __builtin_ctz(m); m &= m - 1;
        uint32_t adj = H.out[x] | H.in[x];
        if ((Y & ~adj) != 0) return false;
    }
    return true;
}

// Structural pair-hit check: exists c in V(H) with N^-_H[c] <= S
bool is_pair_hit(const Digraph& H, uint32_t S) {
    for (int c = 0; c < H.n; ++c) {
        uint32_t nm = H.in[c] | (1u << c);
        if ((nm & ~S) == 0) return true;
    }
    return false;
}

// QK unit propagation from b in Q (for any QK Q of H)
struct QKPropRes {
    bool feasible;
    uint32_t forced_in;
    uint32_t forced_out;
    vector<uint32_t> cand; // C(v) = R2^-(v) \ forced_out
};

QKPropRes run_qkprop(const Digraph& H, int b) {
    int n = H.n;
    uint32_t full = (1u << n) - 1u;
    vector<uint32_t> r2in(n, 0);
    for (int v = 0; v < n; ++v) {
        uint32_t r1 = H.in[v] | (1u << v);
        uint32_t r2 = r1, m = r1;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; r2 |= H.in[u]; }
        r2in[v] = r2;
    }
    uint32_t IN = (1u << b);
    uint32_t OUT = (H.out[b] | H.in[b]);
    if (IN & OUT) return {false, 0, 0, {}};
    bool changed = true;
    while (changed) {
        changed = false;
        for (int v = 0; v < n; ++v) {
            if (r2in[v] & IN) continue; // already 2-reached by IN
            uint32_t c = r2in[v] & ~OUT;
            if (c == 0) return {false, 0, 0, {}};
            if (__builtin_popcount(c) == 1) {
                int x = __builtin_ctz(c);
                if (!(IN & (1u << x))) {
                    IN |= (1u << x);
                    OUT |= (H.out[x] | H.in[x]);
                    if (IN & OUT) return {false, 0, 0, {}};
                    changed = true;
                }
            }
        }
    }
    vector<uint32_t> cand(n);
    for (int v = 0; v < n; ++v) cand[v] = r2in[v] & ~OUT;
    return {true, IN, OUT, cand};
}

// Structural HB check in H: at most 1 QK-feasible vertex, OR any pair {x, y} in S has x in Q1 => y in Q1
bool is_struct_hb(const Digraph& H, uint32_t S) {
    // Filter out QK-infeasible vertices of S
    uint32_t feas = 0, m = S;
    vector<QKPropRes> props(H.n);
    while (m) {
        int x = __builtin_ctz(m); m &= m - 1;
        props[x] = run_qkprop(H, x);
        if (props[x].feasible) feas |= (1u << x);
    }
    if (__builtin_popcount(feas) <= 1) return true;
    // If for every distinct x, y in feas, x in Q => y in Q (forced_in), then Q1, Q2 cannot both hit S!
    // Actually even weaker: x in Q => y in Q OR y in Q => x in Q for every pair {x,y} in feas
    vector<int> vs;
    m = feas; while (m) { vs.push_back(__builtin_ctz(m)); m &= m - 1; }
    for (size_t i = 0; i < vs.size(); ++i) {
        for (size_t j = i + 1; j < vs.size(); ++j) {
            int x = vs[i], y = vs[j];
            if (!(props[x].forced_in & (1u << y)) && !(props[y].forced_in & (1u << x)))
                return false;
        }
    }
    return true;
}

// Recursive deterministic Strong-P reducer (Lane 226 suite)
bool can_reduce_l226(const Digraph& D, string* reason = nullptr) {
    int n = D.n;
    if (n <= 4) { if (reason) *reason = "Base"; return true; }
    uint32_t full = (1u << n) - 1u;

    // 1. Sink-C2 / Sink-C3
    // Compute reachability to find sink SCCs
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
        // Check if sink SCC (no outgoing arcs)
        bool is_sink = true;
        uint32_t m = scc;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; if (D.out[u] & ~scc) { is_sink = false; break; } }
        if (is_sink && (__builtin_popcount(scc) == 2 || __builtin_popcount(scc) == 3)) {
            // Check if scc is a C2 or C3 (for |scc|=2 it's always C2; for |scc|=3, check if it's directed C3 or has digon)
            Digraph H = D.induced(full ^ scc);
            if (H.n > 0 && H.is_sf() && can_reduce_l226(H)) {
                if (reason) *reason = "Sink-C2/C3";
                return true;
            }
        }
    }

    // 2. Adj-ID & NID-SP (single vertex deletion)
    for (int v = 0; v < n; ++v) {
        uint32_t hmask = full ^ (1u << v);
        Digraph H = D.induced(hmask);
        if (!H.is_sf()) continue;
        // Map original vertices != v
        for (int u = 0; u < n; ++u) {
            if (u == v) continue;
            // Adj-ID: N^-_H[u] <= N^-_D(v)
            uint32_t nm_u_H = (D.in[u] & hmask) | (1u << u);
            if ((nm_u_H & ~D.in[v]) == 0) {
                if (can_reduce_l226(H)) { if (reason) *reason = "Adj-ID"; return true; }
            }
            // NID-SP: u not adj v, N^-_H(u) <= N^-_D(v), N^+_D(v) <= N^+_H(u)
            if (!((D.out[u] | D.in[u]) & (1u << v))) {
                if (((D.in[u] & hmask) & ~D.in[v]) == 0 && (D.out[v] & ~(D.out[u] & hmask)) == 0) {
                    if (can_reduce_l226(H)) { if (reason) *reason = "NID-SP"; return true; }
                }
            }
        }
    }

    // 3. DigonDel (repaired)
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            if (!((D.out[u] & (1u << v)) && (D.out[v] & (1u << u)))) continue;
            uint32_t hmask = full ^ (1u << u) ^ (1u << v);
            if (!hmask) continue;
            Digraph H = D.induced(hmask);
            if (!H.is_sf()) continue;
            // Map masks to H
            vector<int> mp(n, -1); int idx = 0;
            for (int i = 0; i < n; ++i) if (hmask & (1u << i)) mp[i] = idx++;
            auto map_mask = [&](uint32_t orig) {
                uint32_t res = 0;
                for (int i = 0; i < n; ++i) if ((orig & (1u << i)) && mp[i] != -1) res |= (1u << mp[i]);
                return res;
            };
            uint32_t A0 = map_mask(D.in[u]), A1 = map_mask(D.in[v]);
            uint32_t B0 = map_mask(D.out[u]), B1 = map_mask(D.out[v]);
            uint32_t S0 = A0 | B0, S1 = A1 | B1;
            if (!is_struct_hb(H, S0) || !is_struct_hb(H, S1)) continue;
            uint32_t nmA0 = A0, m = A0; while (m) { int x = __builtin_ctz(m); m &= m - 1; nmA0 |= H.in[x]; }
            uint32_t nmA1 = A1; m = A1; while (m) { int x = __builtin_ctz(m); m &= m - 1; nmA1 |= H.in[x]; }
            bool cond1 = is_perp(H, B0 & ~(A0 | A1), B1 & ~(A0 | A1));
            bool cond2 = ((B0 & ~(A1 | nmA0)) == 0) && ((B1 & ~(A0 | nmA1)) == 0);
            if ((cond1 || cond2) && can_reduce_l226(H)) {
                if (reason) *reason = "DigonDel";
                return true;
            }
        }
    }

    // 4. SVD_CovA & SVD_QKProp + SVD_DisjHB-A (includes SVD_HB+)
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
        uint32_t Ak = map_mask(D.in[k]);
        uint32_t Bk = map_mask(D.out[k]);
        uint32_t nmAk = Ak, m = Ak;
        while (m) { int x = __builtin_ctz(m); m &= m - 1; nmAk |= H.in[x]; }

        // Filter Bk via SVD_QKProp: discard QK-infeasible and Ak-forcing vertices
        uint32_t Bk_eff = 0;
        bool all_2reach = true;
        m = Bk;
        while (m) {
            int b = __builtin_ctz(m); m &= m - 1;
            if (Ak & (1u << b)) continue; // digon: already hits Ak
            QKPropRes pr = run_qkprop(H, b);
            if (!pr.feasible) continue; // QK-infeasible
            if (pr.forced_in & Ak) continue; // Ak-forcing
            Bk_eff |= (1u << b);
            // Check if b forces 2-reachability of k (hits nmAk)
            bool r2 = ((pr.forced_in & nmAk) != 0);
            if (!r2) {
                for (int v = 0; v < H.n; ++v) {
                    if ((pr.cand[v] & ~nmAk) == 0) { r2 = true; break; }
                }
            }
            if (!r2) { all_2reach = false; break; }
        }
        if (all_2reach) {
            // SVD_CovA (pair-hit Ak) OR SVD_DisjHB-A (Bk_eff HB)
            if (is_pair_hit(H, Ak)) {
                if (can_reduce_l226(H)) { if (reason) *reason = "SVD_CovA+QKProp"; return true; }
            }
            if (is_struct_hb(H, Bk_eff)) {
                if (can_reduce_l226(H)) { if (reason) *reason = "SVD_QKProp+DisjHB-A"; return true; }
            }
        }
    }

    // 5. Peel-DomN+ (repaired b') & Unpaired Peel-1
    for (int u = 0; u < n; ++u) {
        uint32_t Bu = D.out[u];
        if (!Bu) continue;
        uint32_t rem = full ^ ((1u << u) | Bu);
        if (!rem) continue;
        Digraph H = D.induced(rem);
        if (!H.is_sf()) continue;
        vector<int> mp(n, -1); int idx = 0;
        for (int i = 0; i < n; ++i) if (rem & (1u << i)) mp[i] = idx++;
        auto map_mask = [&](uint32_t orig) {
            uint32_t res = 0;
            for (int i = 0; i < n; ++i) if ((orig & (1u << i)) && mp[i] != -1) res |= (1u << mp[i]);
            return res;
        };
        uint32_t Au = map_mask(D.in[u]);
        // Find dominating b1 in Bu
        uint32_t mb = Bu;
        while (mb) {
            int b1 = __builtin_ctz(mb); mb &= mb - 1;
            if ((Bu & ~(D.out[b1] | (1u << b1))) != 0) continue; // b1 must dominate Bu
            uint32_t Ab1 = map_mask(D.in[b1]);
            uint32_t Bb1 = map_mask(D.out[b1]);
            uint32_t Sb1 = Ab1 | Bb1;
            uint32_t Sb1_eff = Sb1 & ~Ab1; // Note: if Q hits Ab1, Q already 1-covers b1!
            // Actually in Peel-DomN+, check (a) Sb1 HB or (b') Au cap Sb1 HB & every a in Au\Sb1 complete to Sb1
            bool cond_a = is_struct_hb(H, Sb1);
            bool cond_bp = is_struct_hb(H, Au & Sb1);
            if (cond_bp) {
                uint32_t diff = Au & ~Sb1;
                if (!is_perp(H, diff, Sb1)) cond_bp = false;
            }
            if (is_pair_hit(H, Au) && (cond_a || cond_bp)) {
                if (can_reduce_l226(H)) { if (reason) *reason = "Peel-DomN+"; return true; }
            }
            // Unpaired Peel-1: d^+(u) = 1 (Bu = {b1}) without Au pair-hit
            if (__builtin_popcount(Bu) == 1 && (cond_a || cond_bp)) {
                // Need Case 3 (neither hits Au): either b1->u (digon), OR Au != empty and N^-_H(Au) perp (Bb1 \ N^-_H[Ab1])
                bool case3_ok = ((D.out[b1] & (1u << u)) != 0);
                if (!case3_ok && Au != 0) {
                    uint32_t nmAu = 0, m = Au;
                    while (m) { int x = __builtin_ctz(m); m &= m - 1; nmAu |= H.in[x]; }
                    uint32_t nmAb1 = Ab1; m = Ab1;
                    while (m) { int x = __builtin_ctz(m); m &= m - 1; nmAb1 |= H.in[x]; }
                    if (is_perp(H, nmAu, Bb1 & ~nmAb1)) case3_ok = true;
                }
                if (case3_ok && can_reduce_l226(H)) {
                    if (reason) *reason = "Unpaired-Peel-1";
                    return true;
                }
            }
        }
    }

    // 6. Bridge-2-Perp: p -> u1 -> u2 with N^-_D(u1) = {p} in H, N^+_D(u1) cap H = empty, N^-_H(p) perp (B2 \ A2)
    for (int u1 = 0; u1 < n; ++u1) {
        if (__builtin_popcount(D.in[u1]) != 1) continue;
        int p = __builtin_ctz(D.in[u1]);
        for (int u2 = 0; u2 < n; ++u2) {
            if (u2 == u1 || u2 == p) continue;
            if (!(D.out[u1] & (1u << u2))) continue;
            // u1 has no out-neighbors in H = D - {u1, u2}
            uint32_t hmask = full ^ (1u << u1) ^ (1u << u2);
            if (D.out[u1] & hmask) continue;
            Digraph H = D.induced(hmask);
            if (!H.is_sf()) continue;
            vector<int> mp(n, -1); int idx = 0;
            for (int i = 0; i < n; ++i) if (hmask & (1u << i)) mp[i] = idx++;
            auto map_mask = [&](uint32_t orig) {
                uint32_t res = 0;
                for (int i = 0; i < n; ++i) if ((orig & (1u << i)) && mp[i] != -1) res |= (1u << mp[i]);
                return res;
            };
            uint32_t nmp = H.in[mp[p]];
            uint32_t A2 = map_mask(D.in[u2]);
            uint32_t B2 = map_mask(D.out[u2]);
            if (is_perp(H, nmp, B2 & ~A2)) {
                if (can_reduce_l226(H)) { if (reason) *reason = "Bridge-2-Perp"; return true; }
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
    vector<Digraph> exh6;
    unordered_set<uint64_t> seen;
    vector<vector<uint32_t>> choices6(6);
    for (int u = 0; u < 6; ++u) {
        for (int v = 0; v < 6; ++v) if (v != u) choices6[u].push_back(1u << v);
        for (int v = 0; v < 6; ++v) if (v != u)
            for (int w = v + 1; w < 6; ++w) if (w != u)
                choices6[u].push_back((1u << v) | (1u << w));
    }
    Digraph cur(6);
    function<void(int)> gen6 = [&](int u) {
        if (u == 6) {
            if (!cur.is_sc()) return;
            if (seen.insert(canon6(cur)).second) exh6.push_back(cur);
            return;
        }
        for (uint32_t mask : choices6[u]) {
            bool ok = true;
            for (int v = 0; v < u; ++v) if ((mask & (1u << v)) && (cur.out[v] & (1u << u))) { ok = false; break; }
            if (!ok) continue;
            cur.out[u] = mask;
            for (int v = 0; v < 6; ++v) if (mask & (1u << v)) cur.in[v] |= (1u << u);
            gen6(u + 1);
            for (int v = 0; v < 6; ++v) if (mask & (1u << v)) cur.in[v] &= ~(1u << u);
        }
    };
    gen6(0);

    int hit = 0;
    map<string, int> by_rule;
    vector<Digraph> escapers;
    for (const auto& D : exh6) {
        string r;
        if (can_reduce_l226(D, &r)) { hit++; by_rule[r]++; }
        else escapers.push_back(D);
    }
    cout << "L226 Det Strong-P Suite on n=6 OriSC Delta^+<=2: " << hit << "/" << exh6.size()
         << " (" << fixed << setprecision(1) << (100.0 * hit / exh6.size()) << "%), escapers=" << escapers.size() << "\n";
    for (auto& [k, v] : by_rule) cout << "  " << k << ": " << v << "\n";

    // Analyze escapers!
    int has_d11 = 0, has_din1_sf = 0, has_dout1_sf = 0, is_2outreg = 0, is_2reg = 0, has_c3 = 0, girth4 = 0;
    for (const auto& D : escapers) {
        bool d11 = false, din1 = false, dout1 = false, r2out = true, r2 = true, c3 = false;
        for (int u = 0; u < 6; ++u) {
            int di = __builtin_popcount(D.in[u]), do_ = __builtin_popcount(D.out[u]);
            if (di == 1 && do_ == 1) d11 = true;
            if (do_ != 2) r2out = false;
            if (di != 2 || do_ != 2) r2 = false;
            Digraph H = D.induced(63 ^ (1u << u));
            if (di == 1 && H.is_sf()) din1 = true;
            if (do_ == 1 && H.is_sf()) dout1 = true;
            for (int v = 0; v < 6; ++v) if (D.out[u] & (1u << v))
                for (int w = 0; w < 6; ++w) if ((D.out[v] & (1u << w)) && (D.out[w] & (1u << u))) c3 = true;
        }
        if (d11) has_d11++;
        if (din1) has_din1_sf++;
        if (dout1) has_dout1_sf++;
        if (r2out) is_2outreg++;
        if (r2) is_2reg++;
        if (c3) has_c3++; else girth4++;
    }
    cout << "\nEscaper profile (" << escapers.size() << "):\n";
    cout << "  has (d-=1,d+=1): " << has_d11 << "\n";
    cout << "  has d-=1 with D-v SF: " << has_din1_sf << "\n";
    cout << "  has d+=1 with D-v SF: " << has_dout1_sf << "\n";
    cout << "  2-out-reg: " << is_2outreg << " (2-reg: " << is_2reg << ")\n";
    cout << "  has C3: " << has_c3 << ", girth>=4: " << girth4 << "\n";
    cout << "\nFirst 15 escapers:\n";
    for (int i = 0; i < min(15, (int)escapers.size()); ++i) {
        const auto& D = escapers[i];
        cout << "  E" << i+1 << " [";
        for (int u = 0; u < 6; ++u) cout << "(" << __builtin_popcount(D.in[u]) << "," << __builtin_popcount(D.out[u]) << ")";
        cout << "]:";
        for (int u = 0; u < 6; ++u) for (int v = 0; v < 6; ++v)
            if (D.out[u] & (1u << v)) cout << " " << u << "->" << v;
        cout << "\n";
    }
    return 0;
}
