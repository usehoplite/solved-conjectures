#include <bits/stdc++.h>
using namespace std;
using u32 = uint32_t;
using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u32> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_sf() const { for (int i = 0; i < n; ++i) if (!in[i]) return false; return true; }
    bool is_sc() const {
        if (n <= 1) return true;
        auto reach = [&](const vector<u32>& adj) {
            u32 vis = 1u, q = 1u;
            while (q) { int u = __builtin_ctz(q); q &= q - 1; u32 nxt = adj[u] & ~vis; vis |= nxt; q |= nxt; }
            return vis == ((1u << n) - 1u);
        };
        return reach(out) && reach(in);
    }
    u32 Nminus_closed(u32 mask) const {
        u32 res = mask, m = mask;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; res |= in[u]; }
        return res;
    }
    Digraph induced(u32 mask) const {
        vector<int> vs;
        for (int i = 0; i < n; ++i) if ((mask >> i) & 1u) vs.push_back(i);
        Digraph H(vs.size());
        for (size_t i = 0; i < vs.size(); ++i)
            for (size_t j = 0; j < vs.size(); ++j)
                if (has_arc(vs[i], vs[j])) H.add_arc(i, j);
        return H;
    }
};

u64 canon6(const Digraph& D) {
    int p[6] = {0,1,2,3,4,5}; u64 best = ~0ULL;
    do {
        u64 code = 0; int bit = 0;
        for (int i = 0; i < 6; ++i) for (int j = 0; j < 6; ++j) if (i != j) {
            if (D.has_arc(p[i], p[j])) code |= (1ULL << bit); bit++;
        }
        if (code < best) best = code;
    } while (next_permutation(p, p + 6));
    return best;
}

vector<Digraph> gen_all_n6_orisc_dplus2() {
    unordered_set<u64> seen; vector<Digraph> res;
    vector<u32> out_cands[6];
    for (int u = 0; u < 6; ++u) {
        for (int v = 0; v < 6; ++v) if (v != u) out_cands[u].push_back(1u << v);
        for (int v = 0; v < 6; ++v) if (v != u)
            for (int w = v + 1; w < 6; ++w) if (w != u) out_cands[u].push_back((1u << v) | (1u << w));
    }
    vector<u32> out0 = { (1u << 1), (1u << 1) | (1u << 2) };
    Digraph D(6);
    function<void(int)> dfs = [&](int u) {
        if (u == 6) {
            if (!D.is_sf() || !D.is_sc()) return;
            if (seen.insert(canon6(D)).second) res.push_back(D);
            return;
        }
        for (u32 m : (u == 0 ? out0 : out_cands[u])) {
            bool ok = true; u32 tmp = m;
            while (tmp) { int v = __builtin_ctz(tmp); tmp &= tmp - 1; if (v < u && D.has_arc(v, u)) { ok = false; break; } }
            if (!ok) continue;
            D.out[u] = m; tmp = m;
            while (tmp) { int v = __builtin_ctz(tmp); tmp &= tmp - 1; D.in[v] |= (1u << u); }
            dfs(u + 1);
            tmp = m;
            while (tmp) { int v = __builtin_ctz(tmp); tmp &= tmp - 1; D.in[v] &= ~(1u << u); }
            D.out[u] = 0;
        }
    };
    dfs(0);
    return res;
}

// Polynomial-time iterated QK unit propagation starting from b in Q:
// Returns {feasible, forced_in, allowed}
struct QKProp {
    bool feasible;
    u32 forced_in;
    u32 allowed;
    vector<u32> r2in;
};

QKProp propagate_qk(const Digraph& H, int b) {
    u32 full = (1u << H.n) - 1u;
    QKProp res;
    res.feasible = true;
    res.forced_in = (1u << b);
    res.allowed = (full & ~(H.out[b] | H.in[b])) | (1u << b);
    res.r2in.resize(H.n);
    for (int z = 0; z < H.n; ++z) {
        u32 r1 = H.in[z] | (1u << z);
        res.r2in[z] = H.Nminus_closed(r1);
    }
    while (true) {
        bool changed = false;
        for (int z = 0; z < H.n; ++z) {
            u32 inter = res.allowed & res.r2in[z];
            if (inter == 0) { res.feasible = false; return res; }
            if ((inter & (inter - 1)) == 0) {
                int y = __builtin_ctz(inter);
                if (!((res.forced_in >> y) & 1u)) {
                    res.forced_in |= (1u << y);
                    u32 forb = H.out[y] | H.in[y];
                    if (forb & res.forced_in) { res.feasible = false; return res; }
                    res.allowed &= ~forb;
                    changed = true;
                }
            }
        }
        if (!changed) break;
    }
    return res;
}

bool qk_prop_forces_hit(const Digraph& H, int b, u32 target) {
    QKProp p = propagate_qk(H, b);
    if (!p.feasible) return true; // vacuously true: no QK contains b!
    if (p.forced_in & target) return true;
    for (int z = 0; z < H.n; ++z) {
        u32 inter = p.allowed & p.r2in[z];
        if ((inter & target) == inter) return true;
    }
    return false;
}

bool is_struct_hb(const Digraph& H, u32 S) {
    if (__builtin_popcount(S) <= 1) return true;
    for (int c = 0; c < H.n; ++c) {
        u32 ncin = H.in[c] | (1u << c);
        if (ncin & S) continue;
        bool comp = true; u32 tmp = ncin;
        while (tmp) { int x = __builtin_ctz(tmp); tmp &= tmp - 1; if (((H.out[x]|H.in[x]) & S) != S) { comp = false; break; } }
        if (comp) return true;
    }
    // Also: if S has a vertex b that is infeasible in any QK, remove it!
    u32 S_feas = 0;
    u32 tmp = S;
    while (tmp) {
        int b = __builtin_ctz(tmp); tmp &= tmp - 1;
        if (propagate_qk(H, b).feasible) S_feas |= (1u << b);
    }
    if (S_feas != S) return is_struct_hb(H, S_feas);
    return false;
}

bool is_pair_hit(const Digraph& H, u32 A) {
    for (int c = 0; c < H.n; ++c) { u32 ncin = H.in[c] | (1u << c); if ((ncin & A) == ncin) return true; }
    return false;
}

bool det_sp_v3(const Digraph& D) {
    if (D.n <= 4) return true;
    u32 full = (1u << D.n) - 1u;
    for (int v = 0; v < D.n; ++v) if (!D.out[v]) { Digraph H = D.induced(full & ~(1u<<v)); if (H.is_sf() && det_sp_v3(H)) return true; }
    {
        u32 vis = 1u, q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; u32 nxt = (D.out[u]|D.in[u]) & ~vis; vis |= nxt; q |= nxt; }
        if (vis != full) return det_sp_v3(D.induced(vis)) && det_sp_v3(D.induced(full & ~vis));
    }
    for (int v = 0; v < D.n; ++v) {
        Digraph H = D.induced(full & ~(1u<<v)); if (!H.is_sf()) continue;
        for (int u = 0; u < D.n; ++u) if (u != v) {
            u32 nu_in_H = (D.in[u]|(1u<<u)) & ~(1u<<v);
            if ((nu_in_H & D.in[v]) == nu_in_H && det_sp_v3(H)) return true;
            if (!D.has_arc(u,v) && !D.has_arc(v,u)) {
                u32 ni = D.in[u] & ~(1u<<v), no = D.out[u] & ~(1u<<v);
                if ((ni & D.in[v]) == ni && (D.out[v] & no) == D.out[v] && det_sp_v3(H)) return true;
            }
        }
        vector<int> idx(D.n,-1); int pos=0; for (int i=0;i<D.n;++i) if (i!=v) idx[i]=pos++;
        u32 Ak=0, Bk=0;
        for (int i=0;i<D.n;++i) if (i!=v) { if (D.has_arc(i,v)) Ak|=(1u<<idx[i]); else if (D.has_arc(v,i)) Bk|=(1u<<idx[i]); }
        u32 target2r = H.Nminus_closed(Ak);
        bool ok2r = true;
        u32 F_A = 0;
        {
            u32 tmp = Bk;
            while (tmp) {
                int b = __builtin_ctz(tmp); tmp &= tmp - 1;
                if (!qk_prop_forces_hit(H, b, target2r)) { ok2r = false; break; }
                if (qk_prop_forces_hit(H, b, Ak)) F_A |= (1u << b);
            }
        }
        if (ok2r && (is_struct_hb(H, Bk & ~F_A) || is_pair_hit(H, Ak)) && det_sp_v3(H)) return true;
    }
    // Peel-DomN+ + Unpaired Peel-1
    for (int u = 0; u < D.n; ++u) {
        u32 peel = D.out[u] | (1u<<u), hmask = full & ~peel; if (!hmask) continue;
        Digraph H = D.induced(hmask); if (!H.is_sf()) continue;
        vector<int> idx(D.n,-1); int pos=0; for (int i=0;i<D.n;++i) if ((hmask>>i)&1u) idx[i]=pos++;
        u32 Au=0; for (int i=0;i<D.n;++i) if (((hmask>>i)&1u) && D.has_arc(i,u)) Au|=(1u<<idx[i]);
        if (!Au) continue;
        bool ph = is_pair_hit(H, Au);
        u32 Bu = D.out[u], tmp = Bu; bool ok=false;
        while (tmp) {
            int b1 = __builtin_ctz(tmp); tmp &= tmp - 1;
            if (((D.out[b1]|(1u<<b1)) & Bu) == Bu) {
                u32 Sb1=0, Ab1=0, Bb1=0;
                for (int i=0;i<D.n;++i) if (((hmask>>i)&1u)) {
                    if (D.has_arc(i,b1)) { Ab1|=(1u<<idx[i]); Sb1|=(1u<<idx[i]); }
                    else if (D.has_arc(b1,i)) { Bb1|=(1u<<idx[i]); Sb1|=(1u<<idx[i]); }
                }
                bool case2_ok = is_struct_hb(H, Sb1);
                if (!case2_ok) {
                    u32 Au_in = Au & Sb1, Au_out = Au & ~Sb1;
                    if (Au_out && is_struct_hb(H, Au_in)) {
                        bool ac=true; u32 t2=Au_out; while(t2){ int a=__builtin_ctz(t2); t2&=t2-1; if(((H.out[a]|H.in[a])&Sb1)!=Sb1){ac=false;break;} }
                        if (ac) case2_ok = true;
                    }
                }
                if (!case2_ok) continue;
                if (ph) { ok = true; break; }
                if (__builtin_popcount(Bu) == 1) {
                    u32 t2r = H.Nminus_closed(Ab1);
                    bool b1_ok = true;
                    u32 t = Bb1;
                    while (t) { int b = __builtin_ctz(t); t &= t - 1; if (!qk_prop_forces_hit(H, b, t2r)) { b1_ok = false; break; } }
                    if (b1_ok) { ok = true; break; }
                }
            }
        }
        if (ok && det_sp_v3(H)) return true;
    }
    // Bridge-2-Perp
    for (int u1 = 0; u1 < D.n; ++u1) {
        if (__builtin_popcount(D.in[u1]) != 1 || __builtin_popcount(D.out[u1]) != 1) continue;
        int p = __builtin_ctz(D.in[u1]), u2 = __builtin_ctz(D.out[u1]);
        if (p == u2 || __builtin_popcount(D.in[u2]) != 1) continue;
        u32 hmask = full & ~((1u<<u1)|(1u<<u2));
        Digraph H = D.induced(hmask);
        if (!H.is_sf()) continue;
        vector<int> idx(D.n,-1); int pos=0; for (int i=0;i<D.n;++i) if ((hmask>>i)&1u) idx[i]=pos++;
        int hp = idx[p];
        u32 Nmp = H.in[hp], B2 = 0;
        for (int i = 0; i < D.n; ++i) if (((hmask>>i)&1u) && D.has_arc(u2, i)) B2 |= (1u << idx[i]);
        bool perp = ((Nmp & B2) == 0);
        if (perp) { u32 t = Nmp; while (t) { int x = __builtin_ctz(t); t &= t - 1; if (((H.out[x]|H.in[x]) & B2) != B2) { perp = false; break; } } }
        if (perp && det_sp_v3(H)) return true;
    }
    // 3-vertex subdivision path contraction
    for (int u1 = 0; u1 < D.n; ++u1) {
        if (__builtin_popcount(D.in[u1]) == 1 && __builtin_popcount(D.out[u1]) == 1) {
            int p = __builtin_ctz(D.in[u1]), u2 = __builtin_ctz(D.out[u1]);
            if (u2 != p && __builtin_popcount(D.in[u2]) == 1 && __builtin_popcount(D.out[u2]) == 1) {
                int u3 = __builtin_ctz(D.out[u2]);
                if (u3 != p && u3 != u1 && __builtin_popcount(D.in[u3]) == 1 && __builtin_popcount(D.out[u3]) == 1) {
                    int w = __builtin_ctz(D.out[u3]);
                    if (w != u1 && w != u2) {
                        u32 hmask = full & ~((1u<<u1)|(1u<<u2)|(1u<<u3));
                        Digraph H = D.induced(hmask);
                        vector<int> idx(D.n,-1); int pos=0; for (int i=0;i<D.n;++i) if ((hmask>>i)&1u) idx[i]=pos++;
                        if (p != w) H.add_arc(idx[p], idx[w]);
                        if (H.is_sf() && det_sp_v3(H)) return true;
                    }
                }
            }
        }
    }
    return false;
}

int main() {
    auto n6 = gen_all_n6_orisc_dplus2();
    int hit = 0;
    vector<int> rem;
    for (size_t i = 0; i < n6.size(); ++i) {
        if (det_sp_v3(n6[i])) hit++;
        else rem.push_back(i);
    }
    cout << "SVD_QKProp + SVD_DisjHB-A + Unpaired-Peel-1 + Bridge-2-Perp:\n";
    cout << "  Exhaustive n=6 OriSC Delta^+<=2: " << hit << "/638 (" << fixed << setprecision(1) << 100.0*hit/638 << "%) [remaining: " << rem.size() << "]\n";
    return 0;
}
