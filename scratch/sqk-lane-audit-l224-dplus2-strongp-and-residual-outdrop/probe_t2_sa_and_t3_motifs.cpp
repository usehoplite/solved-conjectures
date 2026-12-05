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
    Digraph induced(u32 mask) const {
        vector<int> vs;
        for (int i = 0; i < n; ++i) if ((mask >> i) & 1u) vs.push_back(i);
        Digraph H(vs.size());
        for (size_t i = 0; i < vs.size(); ++i)
            for (size_t j = 0; j < vs.size(); ++j)
                if (has_arc(vs[i], vs[j])) H.add_arc(i, j);
        return H;
    }
    bool has_outward_kernel_on(u32 submask) const {
        if (submask == 0) return true;
        function<bool(u32, u32, u32)> dfs = [&](u32 chosen, u32 covered, u32 forbidden) -> bool {
            while (true) {
                u32 uncov = submask & ~covered;
                if (!uncov) return true;
                bool changed = false;
                u32 tmp = uncov;
                while (tmp) {
                    int v = __builtin_ctz(tmp); tmp &= tmp - 1;
                    u32 cands = ((in[v] | (1u << v)) & submask) & ~forbidden;
                    if (!cands) return false;
                    if ((cands & (cands - 1)) == 0) {
                        int u = __builtin_ctz(cands);
                        chosen |= (1u << u);
                        covered |= ((out[u] | (1u << u)) & submask);
                        forbidden |= ((out[u] | in[u] | (1u << u)) & submask);
                        changed = true; break;
                    }
                }
                if (!changed) break;
            }
            u32 uncov = submask & ~covered;
            if (!uncov) return true;
            int bv = -1, bc = 100;
            u32 tmp = uncov;
            while (tmp) {
                int v = __builtin_ctz(tmp); tmp &= tmp - 1;
                int c = __builtin_popcount(((in[v] | (1u << v)) & submask) & ~forbidden);
                if (c < bc) { bc = c; bv = v; }
            }
            u32 cands = ((in[bv] | (1u << bv)) & submask) & ~forbidden;
            while (cands) {
                int u = __builtin_ctz(cands); cands &= cands - 1;
                if (dfs(chosen | (1u << u),
                        covered | ((out[u] | (1u << u)) & submask),
                        forbidden | ((out[u] | in[u] | (1u << u)) & submask))) return true;
            }
            return false;
        };
        return dfs(0, 0, 0);
    }
    int count_qk_comp_kern() const {
        u32 full = (1u << n) - 1u;
        int cnt = 0;
        function<void(int, u32, u32)> dfs = [&](int idx, u32 chosen, u32 forb) {
            if (idx == n) {
                u32 r1 = Nplus_closed(chosen);
                if (Nplus_closed(r1) == full) {
                    if (has_outward_kernel_on(full & ~chosen)) cnt++;
                }
                return;
            }
            dfs(idx + 1, chosen, forb);
            if (!((forb >> idx) & 1u))
                dfs(idx + 1, chosen | (1u << idx), forb | out[idx] | in[idx] | (1u << idx));
        };
        dfs(0, 0, 0);
        return cnt;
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

bool det_sp_l224(const Digraph& D) {
    if (D.n <= 4) return true;
    u32 full = (1u << D.n) - 1u;
    for (int v = 0; v < D.n; ++v) if (!D.out[v]) { Digraph H = D.induced(full & ~(1u<<v)); if (H.is_sf() && det_sp_l224(H)) return true; }
    {
        u32 vis = 1u, q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; u32 nxt = (D.out[u]|D.in[u]) & ~vis; vis |= nxt; q |= nxt; }
        if (vis != full) return det_sp_l224(D.induced(vis)) && det_sp_l224(D.induced(full & ~vis));
    }
    for (int v = 0; v < D.n; ++v) {
        Digraph H = D.induced(full & ~(1u<<v)); if (!H.is_sf()) continue;
        for (int u = 0; u < D.n; ++u) if (u != v) {
            u32 nu_in_H = (D.in[u]|(1u<<u)) & ~(1u<<v);
            if ((nu_in_H & D.in[v]) == nu_in_H && det_sp_l224(H)) return true;
            if (!D.has_arc(u,v) && !D.has_arc(v,u)) {
                u32 ni = D.in[u] & ~(1u<<v), no = D.out[u] & ~(1u<<v);
                if ((ni & D.in[v]) == ni && (D.out[v] & no) == D.out[v] && det_sp_l224(H)) return true;
            }
        }
        vector<int> idx(D.n,-1); int pos=0; for (int i=0;i<D.n;++i) if (i!=v) idx[i]=pos++;
        u32 Ak=0, Bk=0;
        for (int i=0;i<D.n;++i) if (i!=v) { if (D.has_arc(i,v)) Ak|=(1u<<idx[i]); else if (D.has_arc(v,i)) Bk|=(1u<<idx[i]); }
        u32 nmin_Ak=0; { u32 t=Ak; while(t){ int a=__builtin_ctz(t); t&=t-1; nmin_Ak|=H.in[a]; } }
        if ((Bk & nmin_Ak) == Bk && (is_struct_hb(H, Bk) || is_pair_hit(H, Ak)) && det_sp_l224(H)) return true;
    }
    for (int u = 0; u < D.n; ++u) {
        u32 peel = D.out[u] | (1u<<u), hmask = full & ~peel; if (!hmask) continue;
        Digraph H = D.induced(hmask); if (!H.is_sf()) continue;
        vector<int> idx(D.n,-1); int pos=0; for (int i=0;i<D.n;++i) if ((hmask>>i)&1u) idx[i]=pos++;
        u32 Au=0; for (int i=0;i<D.n;++i) if (((hmask>>i)&1u) && D.has_arc(i,u)) Au|=(1u<<idx[i]);
        if (!is_pair_hit(H, Au)) continue;
        u32 Bu = D.out[u], tmp = Bu; bool ok=false;
        while (tmp) {
            int b1 = __builtin_ctz(tmp); tmp &= tmp - 1;
            if (((D.out[b1]|(1u<<b1)) & Bu) == Bu) {
                u32 Sb1=0; for (int i=0;i<D.n;++i) if (((hmask>>i)&1u) && (D.has_arc(b1,i)||D.has_arc(i,b1))) Sb1|=(1u<<idx[i]);
                if (is_struct_hb(H, Sb1)) { ok=true; break; }
                u32 Au_in = Au & Sb1, Au_out = Au & ~Sb1;
                if (Au_out && is_struct_hb(H, Au_in)) {
                    bool ac=true; u32 t2=Au_out; while(t2){ int a=__builtin_ctz(t2); t2&=t2-1; if(((H.out[a]|H.in[a])&Sb1)!=Sb1){ac=false;break;} }
                    if (ac) { ok=true; break; }
                }
            }
        }
        if (ok && det_sp_l224(H)) return true;
    }
    return false;
}

int main() {
    mt19937 rng(1234567);
    cout << "=== SA Search for Q2A Counterexample (Delta^+<=2 SF, n=7..11) ===\n";
    for (int n = 7; n <= 11; ++n) {
        int min_cnt = 1e9;
        Digraph best_D(n);
        for (int restart = 0; restart < 25; ++restart) {
            Digraph D(n);
            for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
            for (int i = 0; i < n; ++i) {
                int t = (i + 2 + (rng() % (n - 2))) % n;
                if (t != i && !D.has_arc(i, t) && !D.has_arc(t, i)) D.add_arc(i, t);
            }
            int cur = D.count_qk_comp_kern();
            if (cur < min_cnt) { min_cnt = cur; best_D = D; }
            for (int step = 0; step < 80; ++step) {
                Digraph D2 = D;
                int u = rng() % n;
                vector<int> outs;
                for (int v = 0; v < n; ++v) if (D2.has_arc(u, v)) outs.push_back(v);
                if (outs.empty()) continue;
                int old_v = outs[rng() % outs.size()];
                int new_v = rng() % n;
                if (new_v == u || D2.has_arc(u, new_v)) continue;
                D2.out[u] &= ~(1u << old_v); D2.in[old_v] &= ~(1u << u);
                D2.add_arc(u, new_v);
                if (!D2.is_sf()) continue;
                int c2 = D2.count_qk_comp_kern();
                if (c2 <= cur || (rng() % 100 < 10)) {
                    D = D2; cur = c2;
                    if (cur < min_cnt) { min_cnt = cur; best_D = D; }
                    if (min_cnt == 0) break;
                }
            }
            if (min_cnt == 0) break;
        }
        cout << "  n=" << n << ": min #QK_with_comp_kernel = " << min_cnt << "\n";
        if (min_cnt == 0) {
            cout << "  FOUND Q2A CE at n=" << n << ": ";
            for (int u = 0; u < n; ++u) for (int v = 0; v < n; ++v) if (best_D.has_arc(u,v)) cout << u << "->" << v << " ";
            cout << "\n";
        }
    }

    auto n6_all = gen_all_n6_orisc_dplus2();
    vector<Digraph> esc;
    for (const auto& D : n6_all) if (!det_sp_l224(D)) esc.push_back(D);
    cout << "\n=== Motif Analysis of " << esc.size() << " n=6 Escapers ===\n";
    int m_dminus1_dplus1 = 0, m_dminus1_sf = 0, m_dplus1_sf = 0, m_peel2_sf = 0;
    int m_chain2 = 0, m_c3_in_D = 0;
    for (const auto& D : esc) {
        u32 full = (1u << 6) - 1u;
        bool h1=false, h2=false, h3=false, h4=false, h5=false, h6=false;
        for (int u = 0; u < 6; ++u) {
            int di = __builtin_popcount(D.in[u]), do_ = __builtin_popcount(D.out[u]);
            if (di == 1 && do_ == 1) h1 = true;
            if (di == 1 && D.induced(full & ~(1u<<u)).is_sf()) h2 = true;
            if (do_ == 1 && D.induced(full & ~(1u<<u)).is_sf()) h3 = true;
            if (do_ == 1) {
                int b = __builtin_ctz(D.out[u]);
                if (D.induced(full & ~((1u<<u)|(1u<<b))).is_sf()) h4 = true;
                if (di == 1 && __builtin_popcount(D.in[b]) == 1 && __builtin_popcount(D.out[b]) == 1) h5 = true;
            }
            for (int v = 0; v < 6; ++v) if (D.has_arc(u,v))
                for (int w = 0; w < 6; ++w) if (D.has_arc(v,w) && D.has_arc(w,u)) h6 = true;
        }
        if (h1) m_dminus1_dplus1++;
        if (h2) m_dminus1_sf++;
        if (h3) m_dplus1_sf++;
        if (h4) m_peel2_sf++;
        if (h5) m_chain2++;
        if (h6) m_c3_in_D++;
    }
    cout << "  has vertex with d^-=1 & d^+=1:         " << m_dminus1_dplus1 << "/" << esc.size() << "\n";
    cout << "  has vertex with d^-=1 & D-v SF:        " << m_dminus1_sf << "/" << esc.size() << "\n";
    cout << "  has vertex with d^+=1 & D-u SF:        " << m_dplus1_sf << "/" << esc.size() << "\n";
    cout << "  has d^+(u)=1 & D-{u,b} SF:             " << m_peel2_sf << "/" << esc.size() << "\n";
    cout << "  has 2-vertex subdiv chain (d^-=d^+=1): " << m_chain2 << "/" << esc.size() << "\n";
    cout << "  has directed 3-cycle:                  " << m_c3_in_D << "/" << esc.size() << "\n";
    return 0;
}
