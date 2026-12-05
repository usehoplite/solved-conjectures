#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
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

bool is_perp(const Digraph& H, uint32_t X, uint32_t Y) {
    if (X & Y) return false;
    uint32_t m = X;
    while (m) {
        int x = __builtin_ctz(m); m &= m - 1;
        if ((Y & ~(H.out[x] | H.in[x])) != 0) return false;
    }
    return true;
}

bool is_pair_hit(const Digraph& H, uint32_t S) {
    for (int c = 0; c < H.n; ++c) if (((H.in[c] | (1u << c)) & ~S) == 0) return true;
    return false;
}

struct QKPropRes {
    bool feasible;
    uint32_t forced_in, forced_out;
    vector<uint32_t> cand;
};

QKPropRes run_qkprop(const Digraph& H, int b) {
    int n = H.n;
    vector<uint32_t> r2in(n, 0);
    for (int v = 0; v < n; ++v) {
        uint32_t r1 = H.in[v] | (1u << v), r2 = r1, m = r1;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; r2 |= H.in[u]; }
        r2in[v] = r2;
    }
    uint32_t IN = (1u << b), OUT = (H.out[b] | H.in[b]);
    if (IN & OUT) return {false, 0, 0, {}};
    bool changed = true;
    while (changed) {
        changed = false;
        for (int v = 0; v < n; ++v) {
            if (r2in[v] & IN) continue;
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

bool is_struct_hb(const Digraph& H, uint32_t S) {
    uint32_t feas = 0, m = S;
    vector<QKPropRes> props(H.n);
    while (m) {
        int x = __builtin_ctz(m); m &= m - 1;
        props[x] = run_qkprop(H, x);
        if (props[x].feasible) feas |= (1u << x);
    }
    if (__builtin_popcount(feas) <= 1) return true;
    vector<int> vs;
    m = feas; while (m) { vs.push_back(__builtin_ctz(m)); m &= m - 1; }
    for (size_t i = 0; i < vs.size(); ++i)
        for (size_t j = i + 1; j < vs.size(); ++j)
            if (!(props[vs[i]].forced_in & (1u << vs[j])) && !(props[vs[j]].forced_in & (1u << vs[i])))
                return false;
    return true;
}

bool can_reduce(const Digraph& D, bool use_new, string* reason = nullptr) {
    int n = D.n;
    if (n <= 4) { if (reason) *reason = "Base"; return true; }
    uint32_t full = (1u << n) - 1u;

    // 0. NEW: SubPath-3 (unconditional: p -> u1 -> u2 -> u3 -> w, p != w, d^-(ui)=d^+(ui)=1)
    if (use_new) {
        for (int u1 = 0; u1 < n; ++u1) {
            if (__builtin_popcount(D.in[u1]) != 1 || __builtin_popcount(D.out[u1]) != 1) continue;
            int p = __builtin_ctz(D.in[u1]);
            int u2 = __builtin_ctz(D.out[u1]);
            if (u2 == p || __builtin_popcount(D.in[u2]) != 1 || __builtin_popcount(D.out[u2]) != 1) continue;
            int u3 = __builtin_ctz(D.out[u2]);
            if (u3 == p || u3 == u1 || __builtin_popcount(D.in[u3]) != 1 || __builtin_popcount(D.out[u3]) != 1) continue;
            int w = __builtin_ctz(D.out[u3]);
            if (w == p || w == u1 || w == u2) continue;
            uint32_t hmask = full ^ (1u << u1) ^ (1u << u2) ^ (1u << u3);
            vector<int> mp(n, -1); int idx = 0;
            for (int i = 0; i < n; ++i) if (hmask & (1u << i)) mp[i] = idx++;
            Digraph H = D.induced(hmask);
            H.add_arc(mp[p], mp[w]);
            if (H.is_sf() && can_reduce(H, use_new)) {
                if (reason) *reason = "NEW:SubPath-3";
                return true;
            }
        }
        // NEW: SubPath-2-QKProp (p -> u1 -> u2 -> w, p != w, d^-(ui)=d^+(ui)=1,
        // in H = (D-{u1,u2})+(p->w), w in Q => Q cap N^-_H(p) = empty)
        for (int u1 = 0; u1 < n; ++u1) {
            if (__builtin_popcount(D.in[u1]) != 1 || __builtin_popcount(D.out[u1]) != 1) continue;
            int p = __builtin_ctz(D.in[u1]);
            int u2 = __builtin_ctz(D.out[u1]);
            if (u2 == p || __builtin_popcount(D.in[u2]) != 1 || __builtin_popcount(D.out[u2]) != 1) continue;
            int w = __builtin_ctz(D.out[u2]);
            if (w == p || w == u1) continue;
            uint32_t hmask = full ^ (1u << u1) ^ (1u << u2);
            vector<int> mp(n, -1); int idx = 0;
            for (int i = 0; i < n; ++i) if (hmask & (1u << i)) mp[i] = idx++;
            Digraph H = D.induced(hmask);
            H.add_arc(mp[p], mp[w]);
            if (!H.is_sf()) continue;
            int pw = mp[w], pp = mp[p];
            QKPropRes pr = run_qkprop(H, pw);
            bool ok = (!pr.feasible) || (((H.in[pp] & ~(pr.forced_out)) == 0));
            if (ok && can_reduce(H, use_new)) {
                if (reason) *reason = "NEW:SubPath-2-QKProp";
                return true;
            }
        }
    }

    // 1. Sink-C2 / Sink-C3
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
            if (H.n > 0 && H.is_sf() && can_reduce(H, use_new)) { if (reason) *reason = "Sink-C2/C3"; return true; }
        }
    }

    // 2. Adj-ID & NID-SP
    for (int v = 0; v < n; ++v) {
        uint32_t hmask = full ^ (1u << v);
        Digraph H = D.induced(hmask);
        if (!H.is_sf()) continue;
        for (int u = 0; u < n; ++u) {
            if (u == v) continue;
            uint32_t nm_u_H = (D.in[u] & hmask) | (1u << u);
            if ((nm_u_H & ~D.in[v]) == 0) {
                if (can_reduce(H, use_new)) { if (reason) *reason = "Adj-ID"; return true; }
            }
            if (!((D.out[u] | D.in[u]) & (1u << v))) {
                if (((D.in[u] & hmask) & ~D.in[v]) == 0 && (D.out[v] & ~(D.out[u] & hmask)) == 0) {
                    if (can_reduce(H, use_new)) { if (reason) *reason = "NID-SP"; return true; }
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
            vector<int> mp(n, -1); int idx = 0;
            for (int i = 0; i < n; ++i) if (hmask & (1u << i)) mp[i] = idx++;
            auto map_mask = [&](uint32_t orig) {
                uint32_t res = 0;
                for (int i = 0; i < n; ++i) if ((orig & (1u << i)) && mp[i] != -1) res |= (1u << mp[i]);
                return res;
            };
            uint32_t A0 = map_mask(D.in[u]), A1 = map_mask(D.in[v]);
            uint32_t B0 = map_mask(D.out[u]), B1 = map_mask(D.out[v]);
            if (!is_struct_hb(H, A0 | B0) || !is_struct_hb(H, A1 | B1)) continue;
            uint32_t nmA0 = A0, m = A0; while (m) { int x = __builtin_ctz(m); m &= m - 1; nmA0 |= H.in[x]; }
            uint32_t nmA1 = A1; m = A1; while (m) { int x = __builtin_ctz(m); m &= m - 1; nmA1 |= H.in[x]; }
            bool cond1 = is_perp(H, B0 & ~(A0 | A1), B1 & ~(A0 | A1));
            bool cond2 = ((B0 & ~(A1 | nmA0)) == 0) && ((B1 & ~(A0 | nmA1)) == 0);
            if ((cond1 || cond2) && can_reduce(H, use_new)) { if (reason) *reason = "DigonDel"; return true; }
        }
    }

    // 4. SVD_CovA & SVD_QKProp + SVD_DisjHB-A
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
        uint32_t nmAk = Ak, m = Ak;
        while (m) { int x = __builtin_ctz(m); m &= m - 1; nmAk |= H.in[x]; }
        uint32_t Bk_eff = 0;
        bool all_2reach = true;
        m = Bk;
        while (m) {
            int b = __builtin_ctz(m); m &= m - 1;
            if (Ak & (1u << b)) continue;
            QKPropRes pr = run_qkprop(H, b);
            if (!pr.feasible || (pr.forced_in & Ak)) continue;
            Bk_eff |= (1u << b);
            bool r2 = ((pr.forced_in & nmAk) != 0);
            if (!r2) for (int v = 0; v < H.n; ++v) if ((pr.cand[v] & ~nmAk) == 0) { r2 = true; break; }
            if (!r2) { all_2reach = false; break; }
        }
        if (all_2reach) {
            if (is_pair_hit(H, Ak) && can_reduce(H, use_new)) { if (reason) *reason = "SVD_CovA+QKProp"; return true; }
            if (is_struct_hb(H, Bk_eff) && can_reduce(H, use_new)) { if (reason) *reason = "SVD_QKProp+DisjHB-A"; return true; }
        }
    }

    // 5. Peel-DomN+ & Unpaired Peel-1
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
        uint32_t mb = Bu;
        while (mb) {
            int b1 = __builtin_ctz(mb); mb &= mb - 1;
            if ((Bu & ~(D.out[b1] | (1u << b1))) != 0) continue;
            uint32_t Ab1 = map_mask(D.in[b1]), Bb1 = map_mask(D.out[b1]), Sb1 = Ab1 | Bb1;
            bool cond_a = is_struct_hb(H, Sb1);
            bool cond_bp = is_struct_hb(H, Au & Sb1) && is_perp(H, Au & ~Sb1, Sb1);
            if (is_pair_hit(H, Au) && (cond_a || cond_bp) && can_reduce(H, use_new)) {
                if (reason) *reason = "Peel-DomN+"; return true;
            }
            if (__builtin_popcount(Bu) == 1 && (cond_a || cond_bp)) {
                bool case3_ok = ((D.out[b1] & (1u << u)) != 0);
                if (!case3_ok && Au != 0) {
                    uint32_t nmAu = 0, m = Au; while (m) { int x = __builtin_ctz(m); m &= m - 1; nmAu |= H.in[x]; }
                    uint32_t nmAb1 = Ab1; m = Ab1; while (m) { int x = __builtin_ctz(m); m &= m - 1; nmAb1 |= H.in[x]; }
                    if (is_perp(H, nmAu, Bb1 & ~nmAb1)) case3_ok = true;
                }
                if (case3_ok && can_reduce(H, use_new)) { if (reason) *reason = "Unpaired-Peel-1"; return true; }
            }
        }
    }

    // 6. Bridge-2-Perp
    for (int u1 = 0; u1 < n; ++u1) {
        if (__builtin_popcount(D.in[u1]) != 1) continue;
        int p = __builtin_ctz(D.in[u1]);
        for (int u2 = 0; u2 < n; ++u2) {
            if (u2 == u1 || u2 == p || !(D.out[u1] & (1u << u2))) continue;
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
            if (is_perp(H, H.in[mp[p]], map_mask(D.out[u2]) & ~map_mask(D.in[u2])) && can_reduce(H, use_new)) {
                if (reason) *reason = "Bridge-2-Perp"; return true;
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
        if (u == 6) { if (!cur.is_sc()) return; if (seen.insert(canon6(cur)).second) exh6.push_back(cur); return; }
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

    int hit_old = 0, hit_new = 0;
    vector<Digraph> esc_new;
    for (const auto& D : exh6) {
        if (can_reduce(D, false)) hit_old++;
        if (can_reduce(D, true)) hit_new++;
        else esc_new.push_back(D);
    }
    cout << "n=6 OriSC Delta^+<=2: L226=" << hit_old << "/638 (" << fixed << setprecision(1) << 100.0*hit_old/638
         << "%) -> +SubPath-3/2=" << hit_new << "/638 (" << 100.0*hit_new/638 << "%), escapers=" << esc_new.size() << "\n";
    cout << "Remaining escapers (" << esc_new.size() << "):\n";
    for (size_t i = 0; i < esc_new.size(); ++i) {
        const auto& D = esc_new[i];
        cout << "  R" << i+1 << " [";
        for (int u = 0; u < 6; ++u) cout << "(" << __builtin_popcount(D.in[u]) << "," << __builtin_popcount(D.out[u]) << ")";
        cout << "]:";
        for (int u = 0; u < 6; ++u) for (int v = 0; v < 6; ++v)
            if (D.out[u] & (1u << v)) cout << " " << u << "->" << v;
        cout << "\n";
    }

    // Benchmark on random Delta^+<=2 OriSC n=7..12 (300 each)
    mt19937 rng(123);
    cout << "\nRandom Delta^+<=2 OriSC n=7..12 (300 each):\n";
    for (int n = 7; n <= 12; ++n) {
        int tot = 0, o = 0, nw = 0;
        for (int t = 0; t < 300; ++t) {
            Digraph D(n);
            int tries = 0;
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
            if (can_reduce(D, false)) o++;
            if (can_reduce(D, true)) nw++;
        }
        cout << "  n=" << n << ": L226=" << o << "/" << tot << " (" << fixed << setprecision(1) << 100.0*o/tot
             << "%) -> +SubPath-3/2=" << nw << "/" << tot << " (" << 100.0*nw/tot << "%)\n";
    }
    return 0;
}
