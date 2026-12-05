#include <bits/stdc++.h>
using namespace std;

// Quick check: how many n=5 SF Delta^+<=2 digraphs escape our L226+SubPath reducer?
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
    while (m) { int x = __builtin_ctz(m); m &= m - 1; if ((Y & ~(H.out[x] | H.in[x])) != 0) return false; }
    return true;
}
bool is_pair_hit(const Digraph& H, uint32_t S) {
    for (int c = 0; c < H.n; ++c) if (((H.in[c] | (1u << c)) & ~S) == 0) return true;
    return false;
}
struct QKPropRes { bool feasible; uint32_t forced_in, forced_out; vector<uint32_t> cand; };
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
                    IN |= (1u << x); OUT |= (H.out[x] | H.in[x]);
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
    while (m) { int x = __builtin_ctz(m); m &= m - 1; props[x] = run_qkprop(H, x); if (props[x].feasible) feas |= (1u << x); }
    if (__builtin_popcount(feas) <= 1) return true;
    vector<int> vs; m = feas; while (m) { vs.push_back(__builtin_ctz(m)); m &= m - 1; }
    for (size_t i = 0; i < vs.size(); ++i)
        for (size_t j = i + 1; j < vs.size(); ++j)
            if (!(props[vs[i]].forced_in & (1u << vs[j])) && !(props[vs[j]].forced_in & (1u << vs[i]))) return false;
    return true;
}

// Check if D reduces in ONE step (base = n<=4 vs base = n<=5)
bool can_reduce(const Digraph& D, int base_n) {
    int n = D.n;
    if (n <= base_n) return true;
    uint32_t full = (1u << n) - 1u;
    // SubPath-3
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
        if (H.is_sf() && can_reduce(H, base_n)) return true;
    }
    // SubPath-2-QKProp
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
        QKPropRes pr = run_qkprop(H, mp[w]);
        if ((!pr.feasible || (H.in[mp[p]] & ~pr.forced_out) == 0) && can_reduce(H, base_n)) return true;
    }
    // Adj-ID & NID-SP
    for (int v = 0; v < n; ++v) {
        uint32_t hmask = full ^ (1u << v);
        Digraph H = D.induced(hmask);
        if (!H.is_sf()) continue;
        for (int u = 0; u < n; ++u) {
            if (u == v) continue;
            if ((((D.in[u] & hmask) | (1u << u)) & ~D.in[v]) == 0 && can_reduce(H, base_n)) return true;
            if (!((D.out[u] | D.in[u]) & (1u << v)))
                if (((D.in[u] & hmask) & ~D.in[v]) == 0 && (D.out[v] & ~(D.out[u] & hmask)) == 0 && can_reduce(H, base_n)) return true;
        }
    }
    // SVD_CovA & SVD_QKProp + DisjHB-A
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
        uint32_t Bk_eff = 0; bool all_2reach = true; m = Bk;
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
            if (is_pair_hit(H, Ak) && can_reduce(H, base_n)) return true;
            if (is_struct_hb(H, Bk_eff) && can_reduce(H, base_n)) return true;
        }
    }
    // Peel-DomN+ & Unpaired Peel-1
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
        uint32_t Au = map_mask(D.in[u]), mb = Bu;
        while (mb) {
            int b1 = __builtin_ctz(mb); mb &= mb - 1;
            if ((Bu & ~(D.out[b1] | (1u << b1))) != 0) continue;
            uint32_t Ab1 = map_mask(D.in[b1]), Bb1 = map_mask(D.out[b1]), Sb1 = Ab1 | Bb1;
            bool cond_a = is_struct_hb(H, Sb1);
            bool cond_bp = is_struct_hb(H, Au & Sb1) && is_perp(H, Au & ~Sb1, Sb1);
            if (is_pair_hit(H, Au) && (cond_a || cond_bp) && can_reduce(H, base_n)) return true;
            if (__builtin_popcount(Bu) == 1 && (cond_a || cond_bp)) {
                bool c3 = ((D.out[b1] & (1u << u)) != 0);
                if (!c3 && Au != 0) {
                    uint32_t nmAu = 0, m = Au; while (m) { int x = __builtin_ctz(m); m &= m - 1; nmAu |= H.in[x]; }
                    uint32_t nmAb1 = Ab1; m = Ab1; while (m) { int x = __builtin_ctz(m); m &= m - 1; nmAb1 |= H.in[x]; }
                    if (is_perp(H, nmAu, Bb1 & ~nmAb1)) c3 = true;
                }
                if (c3 && can_reduce(H, base_n)) return true;
            }
        }
    }
    // Bridge-2-Perp
    for (int u1 = 0; u1 < n; ++u1) {
        if (__builtin_popcount(D.in[u1]) != 1) continue;
        int p = __builtin_ctz(D.in[u1]);
        for (int u2 = 0; u2 < n; ++u2) {
            if (u2 == u1 || u2 == p || !(D.out[u1] & (1u << u2))) continue;
            uint32_t hmask = full ^ (1u << u1) ^ (1u << u2);
            if (D.out[u1] & hmask) continue;
            Digraph H = D.induced(hmask); if (!H.is_sf()) continue;
            vector<int> mp(n, -1); int idx = 0;
            for (int i = 0; i < n; ++i) if (hmask & (1u << i)) mp[i] = idx++;
            auto map_mask = [&](uint32_t orig) {
                uint32_t res = 0;
                for (int i = 0; i < n; ++i) if ((orig & (1u << i)) && mp[i] != -1) res |= (1u << mp[i]);
                return res;
            };
            if (is_perp(H, H.in[mp[p]], map_mask(D.out[u2]) & ~map_mask(D.in[u2])) && can_reduce(H, base_n)) return true;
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
uint64_t canon5(const Digraph& D) {
    int p[5] = {0,1,2,3,4};
    uint64_t best = ~0ULL;
    do {
        uint64_t code = 0;
        for (int i = 0; i < 5; ++i) {
            uint32_t row = 0, o = D.out[p[i]];
            for (int j = 0; j < 5; ++j) if (o & (1u << p[j])) row |= (1u << j);
            code = (code << 5) | row;
        }
        if (code < best) best = code;
    } while (next_permutation(p, p + 5));
    return best;
}

int main() {
    // 1. Check n=5 OriSC Delta^+<=2 escapers!
    vector<Digraph> exh5; unordered_set<uint64_t> seen5;
    vector<vector<uint32_t>> ch5(5);
    for (int u = 0; u < 5; ++u) {
        for (int v = 0; v < 5; ++v) if (v != u) ch5[u].push_back(1u << v);
        for (int v = 0; v < 5; ++v) if (v != u)
            for (int w = v + 1; w < 5; ++w) if (w != u) ch5[u].push_back((1u << v) | (1u << w));
    }
    Digraph c5(5);
    function<void(int)> g5 = [&](int u) {
        if (u == 5) { if (!c5.is_sc()) return; if (seen5.insert(canon5(c5)).second) exh5.push_back(c5); return; }
        for (uint32_t mask : ch5[u]) {
            bool ok = true;
            for (int v = 0; v < u; ++v) if ((mask & (1u << v)) && (c5.out[v] & (1u << u))) { ok = false; break; }
            if (!ok) continue;
            c5.out[u] = mask;
            for (int v = 0; v < 5; ++v) if (mask & (1u << v)) c5.in[v] |= (1u << u);
            g5(u + 1);
            for (int v = 0; v < 5; ++v) if (mask & (1u << v)) c5.in[v] &= ~(1u << u);
        }
    };
    g5(0);
    cout << "n=5 OriSC Delta^+<=2 total=" << exh5.size() << ", escapers to base n<=4:\n";
    int esc5 = 0;
    for (const auto& D : exh5) {
        if (!can_reduce(D, 4)) {
            esc5++;
            cout << "  E5_" << esc5 << ":";
            for (int u = 0; u < 5; ++u) for (int v = 0; v < 5; ++v) if (D.out[u] & (1u << v)) cout << " " << u << "->" << v;
            cout << "\n";
        }
    }

    // 2. Check n=6 OriSC Delta^+<=2 with base_n = 5 vs base_n = 4!
    vector<Digraph> exh6; unordered_set<uint64_t> seen6;
    vector<vector<uint32_t>> ch6(6);
    for (int u = 0; u < 6; ++u) {
        for (int v = 0; v < 6; ++v) if (v != u) ch6[u].push_back(1u << v);
        for (int v = 0; v < 6; ++v) if (v != u)
            for (int w = v + 1; w < 6; ++w) if (w != u) ch6[u].push_back((1u << v) | (1u << w));
    }
    Digraph c6(6);
    function<void(int)> g6 = [&](int u) {
        if (u == 6) { if (!c6.is_sc()) return; if (seen6.insert(canon6(c6)).second) exh6.push_back(c6); return; }
        for (uint32_t mask : ch6[u]) {
            bool ok = true;
            for (int v = 0; v < u; ++v) if ((mask & (1u << v)) && (c6.out[v] & (1u << u))) { ok = false; break; }
            if (!ok) continue;
            c6.out[u] = mask;
            for (int v = 0; v < 6; ++v) if (mask & (1u << v)) c6.in[v] |= (1u << u);
            g6(u + 1);
            for (int v = 0; v < 6; ++v) if (mask & (1u << v)) c6.in[v] &= ~(1u << u);
        }
    };
    g6(0);
    int h4 = 0, h5 = 0;
    for (const auto& D : exh6) { if (can_reduce(D, 4)) h4++; if (can_reduce(D, 5)) h5++; }
    cout << "n=6 OriSC Delta^+<=2: to base n<=4: " << h4 << "/638 (" << fixed << setprecision(1) << 100.0*h4/638
         << "%), 1-step (to base n<=5): " << h5 << "/638 (" << 100.0*h5/638 << "%)\n";
    return 0;
}
