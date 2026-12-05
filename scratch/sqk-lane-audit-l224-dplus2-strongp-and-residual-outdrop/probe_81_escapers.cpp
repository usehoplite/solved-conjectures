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
    u32 Nplus_closed(u32 mask) const {
        u32 res = mask, m = mask;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; res |= out[u]; }
        return res;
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
    vector<pair<u32, u32>> all_sp_pairs() const {
        u32 full = (1u << n) - 1u;
        vector<u32> qks, cov;
        function<void(int, u32, u32)> dfs = [&](int idx, u32 ch, u32 fb) {
            if (idx == n) {
                u32 r1 = Nplus_closed(ch);
                if (Nplus_closed(r1) == full) { qks.push_back(ch); cov.push_back(r1); }
                return;
            }
            dfs(idx + 1, ch, fb);
            if (!((fb >> idx) & 1u)) dfs(idx + 1, ch | (1u<<idx), fb | out[idx] | in[idx] | (1u<<idx));
        };
        dfs(0, 0, 0);
        vector<pair<u32, u32>> res;
        for (size_t i = 0; i < qks.size(); ++i)
            for (size_t j = i + 1; j < qks.size(); ++j)
                if ((qks[i] & qks[j]) == 0 && (cov[i] | cov[j]) == full)
                    res.push_back({qks[i], qks[j]});
        return res;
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

bool is_struct_hb(const Digraph& H, u32 S) {
    if (__builtin_popcount(S) <= 1) return true;
    for (int c = 0; c < H.n; ++c) {
        u32 ncin = H.in[c] | (1u << c);
        if (ncin & S) continue;
        bool comp = true; u32 tmp = ncin;
        while (tmp) { int x = __builtin_ctz(tmp); tmp &= tmp - 1; if (((H.out[x]|H.in[x]) & S) != S) { comp = false; break; } }
        if (comp) return true;
    }
    return false;
}
bool is_pair_hit(const Digraph& H, u32 A) {
    for (int c = 0; c < H.n; ++c) { u32 ncin = H.in[c] | (1u << c); if ((ncin & A) == ncin) return true; }
    return false;
}
bool qk_forced_hit(const Digraph& H, int b, u32 target_mask) {
    if ((target_mask >> b) & 1u) return true;
    u32 full = (1u << H.n) - 1u;
    u32 allowed = (full & ~(H.out[b] | H.in[b])) | (1u << b);
    for (int z = 0; z < H.n; ++z) {
        u32 r1 = H.in[z] | (1u << z);
        u32 r2 = H.Nminus_closed(r1);
        u32 inter = allowed & r2;
        if ((inter & target_mask) == inter) return true;
    }
    return false;
}
bool set_qk_forced_2reach(const Digraph& H, u32 Bk, u32 Ak) {
    u32 target = H.Nminus_closed(Ak);
    u32 tmp = Bk;
    while (tmp) { int b = __builtin_ctz(tmp); tmp &= tmp - 1; if (!qk_forced_hit(H, b, target)) return false; }
    return true;
}

bool det_sp_v2(const Digraph& D, bool use_bridge2) {
    if (D.n <= 4) return true;
    u32 full = (1u << D.n) - 1u;
    for (int v = 0; v < D.n; ++v) if (!D.out[v]) { Digraph H = D.induced(full & ~(1u<<v)); if (H.is_sf() && det_sp_v2(H, use_bridge2)) return true; }
    {
        u32 vis = 1u, q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; u32 nxt = (D.out[u]|D.in[u]) & ~vis; vis |= nxt; q |= nxt; }
        if (vis != full) return det_sp_v2(D.induced(vis), use_bridge2) && det_sp_v2(D.induced(full & ~vis), use_bridge2);
    }
    for (int v = 0; v < D.n; ++v) {
        Digraph H = D.induced(full & ~(1u<<v)); if (!H.is_sf()) continue;
        for (int u = 0; u < D.n; ++u) if (u != v) {
            u32 nu_in_H = (D.in[u]|(1u<<u)) & ~(1u<<v);
            if ((nu_in_H & D.in[v]) == nu_in_H && det_sp_v2(H, use_bridge2)) return true;
            if (!D.has_arc(u,v) && !D.has_arc(v,u)) {
                u32 ni = D.in[u] & ~(1u<<v), no = D.out[u] & ~(1u<<v);
                if ((ni & D.in[v]) == ni && (D.out[v] & no) == D.out[v] && det_sp_v2(H, use_bridge2)) return true;
            }
        }
        vector<int> idx(D.n,-1); int pos=0; for (int i=0;i<D.n;++i) if (i!=v) idx[i]=pos++;
        u32 Ak=0, Bk=0;
        for (int i=0;i<D.n;++i) if (i!=v) { if (D.has_arc(i,v)) Ak|=(1u<<idx[i]); else if (D.has_arc(v,i)) Bk|=(1u<<idx[i]); }
        if (set_qk_forced_2reach(H, Bk, Ak) && (is_struct_hb(H, Bk) || is_pair_hit(H, Ak)) && det_sp_v2(H, use_bridge2)) return true;
    }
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
                if (ph || (__builtin_popcount(Bu) == 1 && set_qk_forced_2reach(H, Bb1, Ab1))) { ok = true; break; }
            }
        }
        if (ok && det_sp_v2(H, use_bridge2)) return true;
    }
    if (use_bridge2) {
        // Bridge-2-Perp: p -> u1 -> u2, d^-(u1)=1, d^+(u1)=1, d^-(u2)=1, H = D-{u1,u2} SF, N^-_H(p) perp B2
        for (int u1 = 0; u1 < D.n; ++u1) {
            if (__builtin_popcount(D.in[u1]) != 1 || __builtin_popcount(D.out[u1]) != 1) continue;
            int p = __builtin_ctz(D.in[u1]), u2 = __builtin_ctz(D.out[u1]);
            if (p == u2 || __builtin_popcount(D.in[u2]) != 1) continue;
            u32 hmask = full & ~((1u<<u1)|(1u<<u2));
            Digraph H = D.induced(hmask);
            if (!H.is_sf()) continue;
            vector<int> idx(D.n,-1); int pos=0; for (int i=0;i<D.n;++i) if ((hmask>>i)&1u) idx[i]=pos++;
            int hp = idx[p];
            u32 Nmp = H.in[hp];
            u32 B2 = 0;
            for (int i = 0; i < D.n; ++i) if (((hmask>>i)&1u) && D.has_arc(u2, i)) B2 |= (1u << idx[i]);
            bool perp = ((Nmp & B2) == 0);
            if (perp) {
                u32 t = Nmp;
                while (t) { int x = __builtin_ctz(t); t &= t - 1; if (((H.out[x]|H.in[x]) & B2) != B2) { perp = false; break; } }
            }
            if (perp && det_sp_v2(H, use_bridge2)) return true;
        }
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
                        if (H.is_sf() && det_sp_v2(H, use_bridge2)) return true;
                    }
                }
            }
        }
    }
    return false;
}

int main() {
    auto n6 = gen_all_n6_orisc_dplus2();
    int cnt_no_b2 = 0, cnt_b2 = 0;
    vector<int> rem;
    for (size_t i = 0; i < n6.size(); ++i) {
        if (det_sp_v2(n6[i], false)) cnt_no_b2++;
        if (det_sp_v2(n6[i], true)) cnt_b2++;
        else rem.push_back(i);
    }
    cout << "Without Bridge-2-Perp: " << cnt_no_b2 << "/638\n";
    cout << "With Bridge-2-Perp:    " << cnt_b2 << "/638 (" << fixed << setprecision(1) << 100.0*cnt_b2/638 << "%) [remaining: " << rem.size() << "]\n";

    // Check on the remaining escapers: how many have a SINGLE vertex k such that EVERY SP pair of H=D-k lifts to D?
    int has_exact_svd = 0, has_exact_2vd = 0;
    for (int id : rem) {
        const auto& D = n6[id];
        u32 full = (1u << 6) - 1u;
        bool ok1 = false;
        for (int k = 0; k < 6 && !ok1; ++k) {
            Digraph H = D.induced(full & ~(1u<<k));
            if (!H.is_sf()) continue;
            auto sps = H.all_sp_pairs();
            if (sps.empty()) continue;
            vector<int> orig; for (int i=0;i<6;++i) if (i!=k) orig.push_back(i);
            bool all_lift = true;
            for (auto [q1h, q2h] : sps) {
                u32 q1 = 0, q2 = 0;
                for (int i=0;i<5;++i) { if ((q1h>>i)&1u) q1|=(1u<<orig[i]); if ((q2h>>i)&1u) q2|=(1u<<orig[i]); }
                bool lifted = false;
                u32 cands[3][2] = {{q1, q2}, {q1|(1u<<k), q2}, {q1, q2|(1u<<k)}};
                for (auto& c : cands) {
                    u32 a = c[0], b = c[1];
                    if (a & b) continue;
                    // check indep
                    bool ind = true;
                    for (int u=0;u<6;++u) if (((a>>u)&1u) && (D.out[u]&a)) ind=false;
                    for (int u=0;u<6;++u) if (((b>>u)&1u) && (D.out[u]&b)) ind=false;
                    if (!ind) continue;
                    u32 r1a = D.Nplus_closed(a), r1b = D.Nplus_closed(b);
                    if ((r1a | r1b) == full && D.Nplus_closed(r1a) == full && D.Nplus_closed(r1b) == full) {
                        lifted = true; break;
                    }
                }
                if (!lifted) { all_lift = false; break; }
            }
            if (all_lift) ok1 = true;
        }
        if (ok1) has_exact_svd++;
    }
    cout << "Among " << rem.size() << " remaining escapers, those with an exact-liftable SVD vertex k: " << has_exact_svd << "/" << rem.size() << "\n";
    return 0;
}
