#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_sf() const { for (int i = 0; i < n; i++) if (in[i] == 0) return false; return true; }
    bool is_sc() const {
        if (n <= 1) return true;
        uint32_t vis = 1u, q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = out[u] & ~vis; vis |= nxt; q |= nxt; }
        if (vis != ((1u << n) - 1u)) return false;
        vis = 1u; q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = in[u] & ~vis; vis |= nxt; q |= nxt; }
        return vis == ((1u << n) - 1u);
    }
};

Digraph induced_sub(const Digraph& D, uint32_t keep_mask) {
    vector<int> idx;
    for (int i = 0; i < D.n; i++) if ((keep_mask >> i) & 1u) idx.push_back(i);
    Digraph H(idx.size());
    for (size_t i = 0; i < idx.size(); i++)
        for (size_t j = 0; j < idx.size(); j++)
            if (D.has_arc(idx[i], idx[j])) H.add_arc(i, j);
    return H;
}

bool is_acyclic(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask;
    while (rem) {
        uint32_t s = 0;
        for (uint32_t m = rem; m; m &= m - 1) { int v = __builtin_ctz(m); if ((D.in[v] & rem) == 0) s |= (1u << v); }
        if (!s) return false;
        rem &= ~s;
    }
    return true;
}
uint32_t dag_kernel(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask, K = 0;
    while (rem) {
        uint32_t s = 0;
        for (uint32_t m = rem; m; m &= m - 1) { int v = __builtin_ctz(m); if ((D.in[v] & rem) == 0) s |= (1u << v); }
        K |= s;
        uint32_t cov = s;
        for (uint32_t m = s; m; m &= m - 1) cov |= (D.out[__builtin_ctz(m)] & rem);
        rem &= ~cov;
    }
    return K;
}
uint32_t n_plus_closed(const Digraph& D, uint32_t S) {
    uint32_t r = S; for (uint32_t m = S; m; m &= m - 1) r |= D.out[__builtin_ctz(m)]; return r;
}
uint32_t n_minus_open(const Digraph& D, uint32_t S) {
    uint32_t r = 0; for (uint32_t m = S; m; m &= m - 1) r |= D.in[__builtin_ctz(m)]; return r;
}
uint32_t n_plus2_closed(const Digraph& D, uint32_t S) { return n_plus_closed(D, n_plus_closed(D, S)); }
bool is_indep(const Digraph& D, uint32_t S) {
    for (uint32_t m = S; m; m &= m - 1) if (D.out[__builtin_ctz(m)] & S) return false; return true;
}
bool is_strong_p(const Digraph& D, uint32_t Q1, uint32_t Q2) {
    uint32_t all = (1u << D.n) - 1u;
    if ((Q1 & Q2) || !is_indep(D, Q1) || !is_indep(D, Q2)) return false;
    if ((n_plus_closed(D, Q1) | n_plus_closed(D, Q2)) != all) return false;
    return n_plus2_closed(D, Q1) == all && n_plus2_closed(D, Q2) == all;
}
bool v1_in_covered_by_v2(const Digraph& D, uint32_t V1) {
    uint32_t V2 = ((1u << D.n) - 1u) ^ V1;
    for (uint32_t m = V1; m; m &= m - 1) if ((D.in[__builtin_ctz(m)] & V2) == 0) return false;
    return true;
}
bool test_thm33_gen(const Digraph& D, uint32_t V1, uint32_t& K1star, uint32_t& K2, uint32_t& U) {
    uint32_t all = (1u << D.n) - 1u;
    uint32_t V2 = all ^ V1;
    uint32_t K1 = dag_kernel(D, V1);
    K2 = dag_kernel(D, V2);
    uint32_t W = V2 & ~(K2 | n_plus_closed(D, K1) | n_minus_open(D, K1));
    K1star = K1 | dag_kernel(D, W);
    U = all & ~n_plus2_closed(D, K1star);
    return is_strong_p(D, K1star, K2);
}

bool run_repair_grow_11(const Digraph& D, uint32_t V1_init, uint32_t& outQ1, uint32_t& outQ2) {
    uint32_t all = (1u << D.n) - 1u;
    uint32_t V1 = V1_init;
    unordered_set<uint32_t> vis;
    for (int step = 0; step <= 2 * D.n; step++) {
        if (!vis.insert(V1).second) break;
        uint32_t K1s, K2, U;
        if (v1_in_covered_by_v2(D, V1) && test_thm33_gen(D, V1, K1s, K2, U)) {
            outQ1 = K1s; outQ2 = K2; return true;
        }
        uint32_t V2 = all ^ V1;
        uint32_t cands[3] = { U & V2, n_minus_open(D, U) & V2, V2 };
        bool moved = false;
        for (int p = 0; p < 3 && !moved; p++) {
            for (uint32_t m = cands[p]; m; m &= m - 1) {
                int x = __builtin_ctz(m);
                uint32_t nV1 = V1 | (1u << x);
                if (!vis.count(nV1) && is_acyclic(D, nV1) && v1_in_covered_by_v2(D, nV1)) {
                    V1 = nV1; moved = true; break;
                }
            }
        }
        if (moved) continue;
        uint32_t xc = (U | n_minus_open(D, U)) & V2;
        for (uint32_t mx = xc; mx && !moved; mx &= mx - 1) {
            int x = __builtin_ctz(mx);
            for (uint32_t my = V1; my && !moved; my &= my - 1) {
                int y = __builtin_ctz(my);
                uint32_t nV1 = (V1 & ~(1u << y)) | (1u << x);
                uint32_t nV2 = all ^ nV1;
                if (!vis.count(nV1) && is_acyclic(D, nV1) && is_acyclic(D, nV2) && v1_in_covered_by_v2(D, nV1)) {
                    V1 = nV1; moved = true; break;
                }
            }
        }
        if (!moved) break;
    }
    return false;
}

// Zero-induction deterministic 2-dicoloring solver: greedy maximal acyclic V2 in order 0..n-1
bool try_zero_ind_2dicol(const Digraph& D, uint32_t& outQ1, uint32_t& outQ2) {
    uint32_t all = (1u << D.n) - 1u;
    // Try deterministic orderings: 0..n-1 and sorted by d^+, d^- (3 deterministic orderings)
    vector<vector<int>> ords(3, vector<int>(D.n));
    iota(ords[0].begin(), ords[0].end(), 0);
    ords[1] = ords[0];
    sort(ords[1].begin(), ords[1].end(), [&](int a, int b) {
        int da = __builtin_popcount(D.out[a]), db = __builtin_popcount(D.out[b]);
        return da != db ? da < db : a < b;
    });
    ords[2] = ords[0];
    sort(ords[2].begin(), ords[2].end(), [&](int a, int b) {
        int da = __builtin_popcount(D.in[a]), db = __builtin_popcount(D.in[b]);
        return da != db ? da < db : a < b;
    });
    for (const auto& ord : ords) {
        uint32_t V2 = 0;
        for (int v : ord) if (is_acyclic(D, V2 | (1u << v))) V2 |= (1u << v);
        uint32_t V1 = all ^ V2;
        if (!is_acyclic(D, V1)) continue;
        if (run_repair_grow_11(D, V1, outQ1, outQ2)) return true;
        // Swap side
        uint32_t nV1 = V2, nV2 = V1;
        for (int v : ord) if (((nV1 >> v) & 1u) && is_acyclic(D, nV2 | (1u << v))) { nV1 &= ~(1u << v); nV2 |= (1u << v); }
        if (run_repair_grow_11(D, nV1, outQ1, outQ2)) return true;
    }
    return false;
}

// SP-MaxProp (Rules 1-5)
bool sp_maxprop(const Digraph& D, vector<int>& S) {
    int n = D.n;
    vector<uint32_t> n1in(n, 0), n2in(n, 0), undir(n, 0);
    for (int v = 0; v < n; v++) { n1in[v] = D.in[v] | (1u << v); undir[v] = D.in[v] | D.out[v]; }
    for (int v = 0; v < n; v++) {
        uint32_t r = n1in[v];
        for (uint32_t m = D.in[v]; m; m &= m - 1) r |= n1in[__builtin_ctz(m)];
        n2in[v] = r;
    }
    bool changed = true;
    while (changed) {
        changed = false;
        for (int v = 0; v < n; v++) if (S[v] == 0) return false;
        for (int v = 0; v < n; v++) {
            if (S[v] == 2 || S[v] == 4) {
                int qb = S[v];
                for (uint32_t m = undir[v]; m; m &= m - 1) {
                    int u = __builtin_ctz(m);
                    if (S[u] & qb) { S[u] &= ~qb; changed = true; if (!S[u]) return false; }
                }
            }
        }
        for (int v = 0; v < n; v++) {
            int cnt = 0, last = -1;
            for (uint32_t m = n1in[v]; m; m &= m - 1) { int u = __builtin_ctz(m); if (S[u] & 6) { cnt++; last = u; } }
            if (cnt == 0) return false;
            if (cnt == 1 && (S[last] & 1)) { S[last] &= ~1; changed = true; if (!S[last]) return false; }
        }
        for (int qb : {2, 4}) {
            for (int v = 0; v < n; v++) {
                int cnt = 0, last = -1;
                for (uint32_t m = n2in[v]; m; m &= m - 1) { int u = __builtin_ctz(m); if (S[u] & qb) { cnt++; last = u; } }
                if (cnt == 0) return false;
                if (cnt == 1 && S[last] != qb) { S[last] = qb; changed = true; }
            }
        }
        for (int v = 0; v < n; v++) {
            for (int qb : {2, 4}) {
                int cnt = 0, last = -1;
                for (uint32_t m = undir[v]; m; m &= m - 1) { int u = __builtin_ctz(m); if (S[u] & qb) { cnt++; last = u; } }
                if (cnt == 0 && (S[v] & 1)) { S[v] &= ~1; changed = true; if (!S[v]) return false; }
                else if (S[v] == 1 && cnt == 1 && S[last] != qb) { S[last] = qb; changed = true; }
            }
        }
    }
    return true;
}

bool sp_maxprop2(const Digraph& D, vector<int>& S) {
    if (!sp_maxprop(D, S)) return false;
    int n = D.n;
    bool changed = true;
    while (changed) {
        changed = false;
        for (int v = 0; v < n; v++) {
            if (__builtin_popcount(S[v]) <= 1) continue;
            vector<int> inter(n, 0);
            int vb = 0;
            for (int b : {1, 2, 4}) {
                if (!(S[v] & b)) continue;
                vector<int> T = S; T[v] = b;
                if (sp_maxprop(D, T)) { vb++; for (int i = 0; i < n; i++) inter[i] |= T[i]; }
            }
            if (vb == 0) return false;
            for (int i = 0; i < n; i++) if (S[i] != inter[i]) { S[i] = inter[i]; changed = true; }
            if (changed && !sp_maxprop(D, S)) return false;
        }
    }
    return true;
}

// Reduction: NID-SP (non-adjacent u, v with N^-(u) <= N^-(v) and N^+(v) <= N^+(u) -> delete v if H SF)
// Wait: exact NID-SP: u, v non-adjacent, N^-(u) <= N^-(v) and N^+(u) <= N^+(v) => delete u?
// Let's use exact Twin / NID-SP: u, v non-adjacent, N^-(v) == N^-(u) (in-twins with N^+(v) <= N^+(u)):
// if H = D - v is SF, lift (Q1, Q2) of H by giving v the SAME membership as u!
bool try_in_twin(const Digraph& D, Digraph& nextD) {
    int n = D.n;
    uint32_t all = (1u << n) - 1u;
    for (int v = 0; v < n; v++) {
        for (int u = 0; u < n; u++) {
            if (u == v || D.has_arc(u, v) || D.has_arc(v, u)) continue;
            // If N^-(u) <= N^-(v) and N^+(v) <= N^+(u) (Wait: if u in Q1, we put v in Q1 -> independent since N(v) <= N(u)!)
            if ((D.in[u] & ~D.in[v]) == 0 && (D.out[v] & ~D.out[u]) == 0 && (D.in[v] & ~D.in[u]) == 0) {
                Digraph H = induced_sub(D, all ^ (1u << v));
                if (H.is_sf()) { nextD = H; return true; }
            }
        }
    }
    return false;
}

// SubPath-3: p -> u1 -> u2 -> u3 -> w (u1,u2,u3 all d-=d+=1, distinct, p != w) -> contract u1,u2,u3 to p->w!
bool try_subpath3(const Digraph& D, Digraph& nextD) {
    int n = D.n;
    for (int u1 = 0; u1 < n; u1++) {
        if (__builtin_popcount(D.in[u1]) != 1 || __builtin_popcount(D.out[u1]) != 1) continue;
        int p = __builtin_ctz(D.in[u1]);
        int u2 = __builtin_ctz(D.out[u1]);
        if (u2 == p || __builtin_popcount(D.in[u2]) != 1 || __builtin_popcount(D.out[u2]) != 1) continue;
        int u3 = __builtin_ctz(D.out[u2]);
        if (u3 == p || u3 == u1 || __builtin_popcount(D.in[u3]) != 1 || __builtin_popcount(D.out[u3]) != 1) continue;
        int w = __builtin_ctz(D.out[u3]);
        if (w == p || w == u1 || w == u2) continue;
        uint32_t keep = ((1u << n) - 1u) & ~((1u << u1) | (1u << u2) | (1u << u3));
        vector<int> idx;
        vector<int> toH(n, -1);
        for (int i = 0; i < n; i++) if ((keep >> i) & 1u) { toH[i] = idx.size(); idx.push_back(i); }
        Digraph H = induced_sub(D, keep);
        H.add_arc(toH[p], toH[w]);
        if (H.is_sf()) { nextD = H; return true; }
    }
    return false;
}

// SVD-SPMaxProp
bool try_svd(const Digraph& D, Digraph& nextD) {
    int n = D.n;
    uint32_t all = (1u << n) - 1u;
    for (int x = 0; x < n; x++) {
        Digraph H = induced_sub(D, all ^ (1u << x));
        if (!H.is_sf()) continue;
        vector<int> toH(n, -1); int idx = 0;
        for (int i = 0; i < n; i++) if (i != x) toH[i] = idx++;
        uint32_t in1H = 0, in2H = 0;
        for (uint32_t m = D.in[x]; m; m &= m - 1) {
            int u = __builtin_ctz(m);
            in1H |= (1u << toH[u]); in2H |= (1u << toH[u]);
            for (uint32_t m2 = D.in[u]; m2; m2 &= m2 - 1) { int w = __builtin_ctz(m2); if (w != x) in2H |= (1u << toH[w]); }
        }
        vector<int> S1(H.n, 7);
        for (int u = 0; u < H.n; u++) if ((in1H >> u) & 1u) S1[u] = 1;
        if (sp_maxprop2(H, S1)) continue;
        vector<int> S2(H.n, 7);
        for (int u = 0; u < H.n; u++) if ((in2H >> u) & 1u) S2[u] &= ~2;
        if (sp_maxprop2(H, S2)) continue;
        nextD = H; return true;
    }
    return false;
}

// ArcDel-Repair-SPMaxProp
bool try_arcdel_repair(const Digraph& D, Digraph& nextD) {
    int n = D.n;
    for (int a = 0; a < n; a++) {
        for (int b = 0; b < n; b++) {
            if (!D.has_arc(a, b) || __builtin_popcount(D.in[b]) < 2) continue;
            Digraph H = D; H.out[a] &= ~(1u << b); H.in[b] &= ~(1u << a);
            vector<int> S(n, 7); S[a] = 2; S[b] = 2;
            if (!sp_maxprop2(H, S)) { nextD = H; return true; }
            uint32_t n2a = (1u << a) | D.out[a];
            for (uint32_t m = D.out[a]; m; m &= m - 1) n2a |= D.out[__builtin_ctz(m)];
            uint32_t n2b_only = 0;
            for (uint32_t m = D.out[b]; m; m &= m - 1) n2b_only |= D.out[__builtin_ctz(m)];
            n2b_only &= ~n2a;
            bool q1ok = true;
            for (uint32_t m = n2b_only; m; m &= m - 1) {
                int z = __builtin_ctz(m);
                uint32_t in2z = (1u << z) | D.in[z];
                for (uint32_t m2 = D.in[z]; m2; m2 &= m2 - 1) in2z |= D.in[__builtin_ctz(m2)];
                in2z &= ~(1u << b);
                vector<int> T = S;
                for (int u = 0; u < n; u++) if ((in2z >> u) & 1u) T[u] &= ~2;
                if (sp_maxprop2(H, T)) { q1ok = false; break; }
            }
            if (!q1ok) continue;
            bool drop_ok = true;
            for (uint32_t m = D.out[b]; m; m &= m - 1) {
                int w = __builtin_ctz(m);
                uint32_t in1w = ((1u << w) | D.in[w]) & ~(1u << b);
                vector<int> T = S;
                for (int u = 0; u < n; u++) if ((in1w >> u) & 1u) T[u] &= ~6;
                if (sp_maxprop2(H, T)) { drop_ok = false; break; }
            }
            if (drop_ok) { nextD = H; return true; }
            bool move_ok = true;
            uint32_t nb = (D.out[b] | D.in[b]) & ~(1u << a);
            for (uint32_t m = nb; m; m &= m - 1) if (S[__builtin_ctz(m)] & 4) { move_ok = false; break; }
            if (move_ok) { nextD = H; return true; }
        }
    }
    return false;
}

bool is_reducible_combined(Digraph D, bool use_zero_ind) {
    int steps = 0;
    while (D.n > 4 && steps < 100) {
        steps++;
        if (use_zero_ind) {
            uint32_t Q1, Q2;
            if (try_zero_ind_2dicol(D, Q1, Q2)) return true;
        }
        Digraph nextD;
        if (try_in_twin(D, nextD)) { D = nextD; continue; }
        if (try_subpath3(D, nextD)) { D = nextD; continue; }
        if (try_svd(D, nextD)) { D = nextD; continue; }
        if (try_arcdel_repair(D, nextD)) { D = nextD; continue; }
        return false;
    }
    return D.n <= 4;
}

uint64_t canon6(const Digraph& D) {
    int p[6] = {0,1,2,3,4,5}; uint64_t best = UINT64_MAX;
    do {
        uint64_t code = 0;
        for (int i = 0; i < 6; i++) { uint32_t o = D.out[p[i]]; for (int j = 0; j < 6; j++) if ((o >> p[j]) & 1u) code |= (1ULL << (i*6 + j)); }
        if (code < best) best = code;
    } while (next_permutation(p, p+6));
    return best;
}

int main() {
    // 1. Exhaustive n=6 OriSC Delta^+<=2 (638 classes)
    vector<pair<int,int>> pairs6;
    for (int i = 0; i < 6; i++) for (int j = i+1; j < 6; j++) pairs6.push_back({i, j});
    unordered_set<uint64_t> seen;
    vector<Digraph> graphs6;
    int out_deg[6] = {0};
    Digraph cur(6);
    function<void(int)> dfs6 = [&](int idx) {
        if (idx == 15) {
            if (!cur.is_sf() || !cur.is_sc()) return;
            if (seen.insert(canon6(cur)).second) graphs6.push_back(cur);
            return;
        }
        int u = pairs6[idx].first, v = pairs6[idx].second;
        dfs6(idx + 1);
        if (out_deg[u] < 2) { out_deg[u]++; cur.out[u] |= (1u << v); cur.in[v] |= (1u << u); dfs6(idx + 1); cur.out[u] &= ~(1u << v); cur.in[v] &= ~(1u << u); out_deg[u]--; }
        if (out_deg[v] < 2) { out_deg[v]++; cur.out[v] |= (1u << u); cur.in[u] |= (1u << v); dfs6(idx + 1); cur.out[v] &= ~(1u << u); cur.in[u] &= ~(1u << v); out_deg[v]--; }
    };
    dfs6(0);

    int zero_only = 0, comb = 0, all_2dc_g11 = 0;
    for (const auto& D : graphs6) {
        uint32_t Q1, Q2;
        if (try_zero_ind_2dicol(D, Q1, Q2)) zero_only++;
        if (is_reducible_combined(D, true)) comb++;
        bool aok = true;
        for (uint32_t A = 1; A < 63; A++) {
            if (is_acyclic(D, A) && is_acyclic(D, 63u ^ A)) {
                uint32_t V1 = A, V2 = 63u ^ A;
                for (int v = 0; v < 6; v++) if (((V1 >> v) & 1u) && is_acyclic(D, V2 | (1u << v))) { V1 &= ~(1u << v); V2 |= (1u << v); }
                bool ok = run_repair_grow_11(D, V1, Q1, Q2);
                if (!ok) {
                    V1 = 63u ^ A; V2 = A;
                    for (int v = 0; v < 6; v++) if (((V1 >> v) & 1u) && is_acyclic(D, V2 | (1u << v))) { V1 &= ~(1u << v); V2 |= (1u << v); }
                    ok = run_repair_grow_11(D, V1, Q1, Q2);
                }
                if (!ok) { aok = false; break; }
            }
        }
        if (aok) all_2dc_g11++;
    }
    cout << "[n=6 OriSC Delta^+<=2 (638)] ZeroInd-2Dicol=" << zero_only << "/638, Combined=" << comb << "/638, ALL-2dicol Grow11+Swap=" << all_2dc_g11 << "/638\n";

    // 2. Random benchmarks n=7..12: OriSC Delta^+<=2, OriSC Delta^-<=2, GenSC Delta^-<=2 (N=500 each)
    mt19937 rng(314159);
    auto bench = [&](const string& name, int mode) {
        cout << "--- " << name << " ---\n";
        for (int n : {7, 8, 9, 10, 12}) {
            int N = 500, got = 0, z_ok = 0, c_ok = 0;
            while (got < N) {
                Digraph D(n);
                if (mode == 0) { // OriSC Delta^+<=2
                    for (int u = 0; u < n; u++) {
                        int d = (rng() % 2) + 1;
                        vector<int> c; for (int v = 0; v < n; v++) if (v != u && !D.has_arc(v, u)) c.push_back(v);
                        shuffle(c.begin(), c.end(), rng);
                        for (int i = 0; i < min(d, (int)c.size()); i++) D.add_arc(u, c[i]);
                    }
                } else if (mode == 1) { // OriSC Delta^-<=2
                    for (int v = 0; v < n; v++) {
                        int d = (rng() % 2) + 1;
                        vector<int> c; for (int u = 0; u < n; u++) if (u != v && !D.has_arc(v, u)) c.push_back(u);
                        shuffle(c.begin(), c.end(), rng);
                        for (int i = 0; i < min(d, (int)c.size()); i++) D.add_arc(c[i], v);
                    }
                } else { // GenSC Delta^-<=2
                    for (int v = 0; v < n; v++) {
                        int d = (rng() % 2) + 1;
                        vector<int> c; for (int u = 0; u < n; u++) if (u != v) c.push_back(u);
                        shuffle(c.begin(), c.end(), rng);
                        for (int i = 0; i < min(d, (int)c.size()); i++) D.add_arc(c[i], v);
                    }
                }
                if (!D.is_sf() || !D.is_sc()) continue;
                got++;
                uint32_t Q1, Q2;
                if (try_zero_ind_2dicol(D, Q1, Q2)) { z_ok++; c_ok++; }
                else if (is_reducible_combined(D, true)) c_ok++;
            }
            cout << "  n=" << n << ": ZeroInd-2Dicol=" << z_ok << "/" << N
                 << " (" << fixed << setprecision(1) << (100.0 * z_ok / N) << "%)"
                 << ", Combined=" << c_ok << "/" << N
                 << " (" << fixed << setprecision(1) << (100.0 * c_ok / N) << "%)\n";
        }
    };
    bench("OriSC Delta^+<=2", 0);
    bench("OriSC Delta^-<=2", 1);
    bench("GenSC Delta^-<=2", 2);
    return 0;
}
