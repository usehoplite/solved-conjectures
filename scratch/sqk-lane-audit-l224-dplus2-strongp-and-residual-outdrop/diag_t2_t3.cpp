#include <bits/stdc++.h>
using namespace std;

using u32 = uint32_t;
using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u32> out;
    vector<u32> in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_sf() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    bool is_sc() const {
        if (n <= 1) return true;
        auto reach = [&](const vector<u32>& adj) {
            u32 vis = 1u, q = 1u;
            while (q) {
                int u = __builtin_ctz(q);
                q &= q - 1;
                u32 nxt = adj[u] & ~vis;
                vis |= nxt;
                q |= nxt;
            }
            return vis == ((1u << n) - 1u);
        };
        return reach(out) && reach(in);
    }
    u32 Nplus_closed(u32 mask) const {
        u32 res = mask;
        u32 m = mask;
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            res |= out[u];
        }
        return res;
    }
    u32 Nminus_closed(u32 mask) const {
        u32 res = mask;
        u32 m = mask;
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            res |= in[u];
        }
        return res;
    }
    bool is_indep(u32 mask) const {
        u32 m = mask;
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            if (out[u] & mask) return false;
        }
        return true;
    }
    bool is_max_is(u32 mask) const {
        if (!is_indep(mask)) return false;
        u32 full = (1u << n) - 1u;
        u32 rem = full & ~mask;
        while (rem) {
            int v = __builtin_ctz(rem);
            rem &= rem - 1;
            if (((out[v] | in[v]) & mask) == 0) return false;
        }
        return true;
    }
    Digraph induced(u32 mask) const {
        vector<int> verts;
        for (int i = 0; i < n; ++i) if ((mask >> i) & 1u) verts.push_back(i);
        int k = verts.size();
        Digraph H(k);
        for (int i = 0; i < k; ++i)
            for (int j = 0; j < k; ++j)
                if (has_arc(verts[i], verts[j])) H.add_arc(i, j);
        return H;
    }
    bool has_outward_kernel_on(u32 submask, u32* out_k = nullptr) const {
        if (submask == 0) { if (out_k) *out_k = 0; return true; }
        function<bool(u32, u32, u32)> dfs = [&](u32 chosen, u32 covered, u32 forbidden) -> bool {
            while (true) {
                u32 uncov = submask & ~covered;
                if (uncov == 0) {
                    if (out_k) *out_k = chosen;
                    return true;
                }
                bool changed = false;
                u32 tmp = uncov;
                while (tmp) {
                    int v = __builtin_ctz(tmp);
                    tmp &= tmp - 1;
                    u32 cands = ((in[v] | (1u << v)) & submask) & ~forbidden;
                    if (cands == 0) return false;
                    if ((cands & (cands - 1)) == 0) {
                        int u = __builtin_ctz(cands);
                        chosen |= (1u << u);
                        covered |= ((out[u] | (1u << u)) & submask);
                        forbidden |= ((out[u] | in[u] | (1u << u)) & submask);
                        changed = true;
                        break;
                    }
                }
                if (!changed) break;
            }
            u32 uncov = submask & ~covered;
            if (uncov == 0) {
                if (out_k) *out_k = chosen;
                return true;
            }
            int best_v = -1, best_cnt = 100;
            u32 tmp = uncov;
            while (tmp) {
                int v = __builtin_ctz(tmp);
                tmp &= tmp - 1;
                u32 cands = ((in[v] | (1u << v)) & submask) & ~forbidden;
                int cnt = __builtin_popcount(cands);
                if (cnt < best_cnt) { best_cnt = cnt; best_v = v; }
            }
            u32 cands = ((in[best_v] | (1u << best_v)) & submask) & ~forbidden;
            while (cands) {
                int u = __builtin_ctz(cands);
                cands &= cands - 1;
                if (dfs(chosen | (1u << u),
                        covered | ((out[u] | (1u << u)) & submask),
                        forbidden | ((out[u] | in[u] | (1u << u)) & submask))) {
                    return true;
                }
            }
            return false;
        };
        return dfs(0, 0, 0);
    }
    void list_qks(vector<u32>& qks) const {
        qks.clear();
        u32 full = (1u << n) - 1u;
        function<void(int, u32, u32)> dfs = [&](int idx, u32 chosen, u32 forb) {
            if (idx == n) {
                u32 r1 = Nplus_closed(chosen);
                u32 r2 = Nplus_closed(r1);
                if (r2 == full) qks.push_back(chosen);
                return;
            }
            dfs(idx + 1, chosen, forb);
            if (!((forb >> idx) & 1u)) {
                dfs(idx + 1, chosen | (1u << idx), forb | out[idx] | in[idx] | (1u << idx));
            }
        };
        dfs(0, 0, 0);
    }
};

u64 canon6(const Digraph& D) {
    int p[6] = {0,1,2,3,4,5};
    u64 best = ~0ULL;
    do {
        u64 code = 0;
        int bit = 0;
        for (int i = 0; i < 6; ++i)
            for (int j = 0; j < 6; ++j)
                if (i != j) {
                    if (D.has_arc(p[i], p[j])) code |= (1ULL << bit);
                    bit++;
                }
        if (code < best) best = code;
    } while (next_permutation(p, p + 6));
    return best;
}

vector<Digraph> gen_all_n6_orisc_dplus2() {
    unordered_set<u64> seen;
    vector<Digraph> res;
    vector<u32> out_cands[6];
    for (int u = 0; u < 6; ++u) {
        for (int v = 0; v < 6; ++v) if (v != u) out_cands[u].push_back(1u << v);
        for (int v = 0; v < 6; ++v) if (v != u)
            for (int w = v + 1; w < 6; ++w) if (w != u)
                out_cands[u].push_back((1u << v) | (1u << w));
    }
    vector<u32> out0 = { (1u << 1), (1u << 1) | (1u << 2) };
    Digraph D(6);
    function<void(int)> dfs = [&](int u) {
        if (u == 6) {
            if (!D.is_sf() || !D.is_sc()) return;
            u64 c = canon6(D);
            if (seen.insert(c).second) res.push_back(D);
            return;
        }
        const auto& cands = (u == 0 ? out0 : out_cands[u]);
        for (u32 m : cands) {
            bool ok = true;
            u32 tmp = m;
            while (tmp) {
                int v = __builtin_ctz(tmp);
                tmp &= tmp - 1;
                if (v < u && D.has_arc(v, u)) { ok = false; break; }
            }
            if (!ok) continue;
            D.out[u] = m;
            tmp = m;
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

Digraph gen_rand_dplus2(int n, bool allow_digons, bool require_sc, mt19937& rng) {
    for (int attempt = 0; attempt < 2000; ++attempt) {
        Digraph D(n);
        if (require_sc || (rng() % 2 == 0)) {
            vector<int> perm(n);
            iota(perm.begin(), perm.end(), 0);
            shuffle(perm.begin(), perm.end(), rng);
            for (int i = 0; i < n; ++i) D.add_arc(perm[i], perm[(i + 1) % n]);
        } else {
            vector<int> perm(n);
            iota(perm.begin(), perm.end(), 0);
            shuffle(perm.begin(), perm.end(), rng);
            for (int i = 0; i < n; ++i) {
                int t = perm[i];
                if (t == i) t = (i + 1) % n;
                D.add_arc(i, t);
            }
        }
        int p_pct = 60 + (rng() % 41);
        for (int u = 0; u < n; ++u) {
            if ((int)(rng() % 100) < p_pct && __builtin_popcount(D.out[u]) < 2) {
                vector<int> cands;
                for (int v = 0; v < n; ++v) {
                    if (v == u || D.has_arc(u, v)) continue;
                    if (!allow_digons && D.has_arc(v, u)) continue;
                    cands.push_back(v);
                }
                if (!cands.empty()) {
                    int v = cands[rng() % cands.size()];
                    D.add_arc(u, v);
                }
            }
        }
        if (!D.is_sf()) continue;
        if (require_sc && !D.is_sc()) continue;
        return D;
    }
    Digraph D(n);
    for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
    return D;
}

struct T2Stats {
    int total = 0;
    int has_sp = 0;
    int has_qk_comp_kern = 0;
    int has_maxis_comp_kern = 0;
    int has_minqk_sp_mate = 0;
    int has_maxis_sp_mate = 0;
    int has_maxis_R0_kern = 0;
    int all_maxis_R0_kern = 0;
    int has_maxis_R0_kern_ext_sp = 0;
    int has_maxis_R0_kern_ext_ck = 0;
    Digraph ce_comp_kern;
    bool found_ce_comp_kern = false;
    Digraph ce_maxis_comp_kern;
    bool found_ce_maxis_comp_kern = false;
    Digraph ce_maxis_R0_kern;
    bool found_ce_maxis_R0_kern = false;
};

void analyze_t2(const Digraph& D, T2Stats& st) {
    st.total++;
    u32 full = (1u << D.n) - 1u;
    vector<u32> qks;
    D.list_qks(qks);
    int min_sz = 100;
    vector<u32> cov1(qks.size());
    vector<bool> is_mis(qks.size());
    for (size_t i = 0; i < qks.size(); ++i) {
        int sz = __builtin_popcount(qks[i]);
        if (sz < min_sz) min_sz = sz;
        cov1[i] = D.Nplus_closed(qks[i]);
        is_mis[i] = D.is_max_is(qks[i]);
    }
    bool sp = false, min_sp = false, mis_sp = false;
    for (size_t i = 0; i < qks.size(); ++i) {
        for (size_t j = i + 1; j < qks.size(); ++j) {
            if ((qks[i] & qks[j]) == 0 && ((cov1[i] | cov1[j]) == full)) {
                sp = true;
                if (__builtin_popcount(qks[i]) == min_sz || __builtin_popcount(qks[j]) == min_sz) min_sp = true;
                if (is_mis[i] || is_mis[j]) mis_sp = true;
            }
        }
    }
    if (sp) st.has_sp++;
    if (min_sp) st.has_minqk_sp_mate++;
    if (mis_sp) st.has_maxis_sp_mate++;

    bool qk_ck = false, mis_ck = false, mis_r0k = false, all_mis_r0k = true;
    bool mis_r0k_sp = false, mis_r0k_ck = false;
    for (size_t i = 0; i < qks.size(); ++i) {
        u32 Q0 = qks[i];
        u32 comp = full & ~Q0;
        bool ck = D.has_outward_kernel_on(comp);
        if (ck) {
            qk_ck = true;
            if (is_mis[i]) mis_ck = true;
        }
        if (is_mis[i]) {
            u32 R0 = full & ~cov1[i];
            u32 K1 = 0;
            bool r0k = D.has_outward_kernel_on(R0, &K1);
            if (r0k) {
                mis_r0k = true;
                if (!mis_r0k_sp || !mis_r0k_ck) {
                    for (size_t j = 0; j < qks.size(); ++j) {
                        if ((qks[j] & Q0) == 0 && (qks[j] & R0) == K1 && ((cov1[i] | cov1[j]) == full)) {
                            mis_r0k_sp = true;
                            if ((cov1[j] & comp) == comp) mis_r0k_ck = true;
                        }
                    }
                }
            } else {
                all_mis_r0k = false;
            }
        }
    }
    if (qk_ck) st.has_qk_comp_kern++;
    else if (!st.found_ce_comp_kern || D.n < st.ce_comp_kern.n) {
        st.found_ce_comp_kern = true; st.ce_comp_kern = D;
    }
    if (mis_ck) st.has_maxis_comp_kern++;
    else if (!st.found_ce_maxis_comp_kern || D.n < st.ce_maxis_comp_kern.n) {
        st.found_ce_maxis_comp_kern = true; st.ce_maxis_comp_kern = D;
    }
    if (mis_r0k) st.has_maxis_R0_kern++;
    else if (!st.found_ce_maxis_R0_kern || D.n < st.ce_maxis_R0_kern.n) {
        st.found_ce_maxis_R0_kern = true; st.ce_maxis_R0_kern = D;
    }
    if (all_mis_r0k) st.all_maxis_R0_kern++;
    if (mis_r0k_sp) st.has_maxis_R0_kern_ext_sp++;
    if (mis_r0k_ck) st.has_maxis_R0_kern_ext_ck++;
}

bool is_struct_hb(const Digraph& H, u32 S) {
    if (__builtin_popcount(S) <= 1) return true;
    for (int c = 0; c < H.n; ++c) {
        u32 ncin = H.in[c] | (1u << c);
        if (ncin & S) continue;
        bool comp = true;
        u32 tmp = ncin;
        while (tmp) {
            int x = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            u32 adjx = H.out[x] | H.in[x];
            if ((adjx & S) != S) { comp = false; break; }
        }
        if (comp) return true;
    }
    return false;
}

bool is_pair_hit(const Digraph& H, u32 A) {
    for (int c = 0; c < H.n; ++c) {
        u32 ncin = H.in[c] | (1u << c);
        if ((ncin & A) == ncin) return true;
    }
    return false;
}

bool det_sp_reducible_l224(const Digraph& D) {
    if (D.n <= 4) return true;
    u32 full = (1u << D.n) - 1u;

    for (int v = 0; v < D.n; ++v) {
        if (D.out[v] == 0) {
            Digraph H = D.induced(full & ~(1u << v));
            if (H.is_sf() && det_sp_reducible_l224(H)) return true;
        }
    }
    {
        u32 vis = 1u, q = 1u;
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            u32 nxt = (D.out[u] | D.in[u]) & ~vis;
            vis |= nxt; q |= nxt;
        }
        if (vis != full) {
            return det_sp_reducible_l224(D.induced(vis)) && det_sp_reducible_l224(D.induced(full & ~vis));
        }
    }

    // Adj-ID
    for (int v = 0; v < D.n; ++v) {
        Digraph H = D.induced(full & ~(1u << v));
        if (!H.is_sf()) continue;
        for (int u = 0; u < D.n; ++u) {
            if (u == v) continue;
            u32 nu_in_H = (D.in[u] | (1u << u)) & ~(1u << v);
            if ((nu_in_H & D.in[v]) == nu_in_H) {
                if (det_sp_reducible_l224(H)) return true;
            }
        }
    }

    // NID-SP
    for (int v = 0; v < D.n; ++v) {
        Digraph H = D.induced(full & ~(1u << v));
        if (!H.is_sf()) continue;
        for (int u = 0; u < D.n; ++u) {
            if (u == v || D.has_arc(u, v) || D.has_arc(v, u)) continue;
            u32 nu_in_H = D.in[u] & ~(1u << v);
            u32 nu_out_H = D.out[u] & ~(1u << v);
            if (((nu_in_H & D.in[v]) == nu_in_H) && ((D.out[v] & nu_out_H) == D.out[v])) {
                if (det_sp_reducible_l224(H)) return true;
            }
        }
    }

    // SVD_HB+ and SVD_CovA
    for (int k = 0; k < D.n; ++k) {
        u32 hmask = full & ~(1u << k);
        Digraph H = D.induced(hmask);
        if (!H.is_sf()) continue;
        vector<int> idx(D.n, -1);
        int pos = 0;
        for (int i = 0; i < D.n; ++i) if (i != k) idx[i] = pos++;
        u32 Ak = 0, Bk = 0;
        for (int i = 0; i < D.n; ++i) if (i != k) {
            if (D.has_arc(i, k)) Ak |= (1u << idx[i]);
            else if (D.has_arc(k, i)) Bk |= (1u << idx[i]);
        }
        u32 nmin_Ak = 0;
        { u32 tmp = Ak; while (tmp) { int a = __builtin_ctz(tmp); tmp &= tmp - 1; nmin_Ak |= H.in[a]; } }
        if ((Bk & nmin_Ak) == Bk) {
            if (is_struct_hb(H, Bk) || is_pair_hit(H, Ak)) {
                if (det_sp_reducible_l224(H)) return true;
            }
        }
    }

    // Peel-DomN+ (repaired)
    for (int u = 0; u < D.n; ++u) {
        u32 peel = D.out[u] | (1u << u);
        u32 hmask = full & ~peel;
        if (hmask == 0) continue;
        Digraph H = D.induced(hmask);
        if (!H.is_sf()) continue;
        vector<int> idx(D.n, -1);
        int pos = 0;
        for (int i = 0; i < D.n; ++i) if ((hmask >> i) & 1u) idx[i] = pos++;
        u32 Au = 0;
        for (int i = 0; i < D.n; ++i) if (((hmask >> i) & 1u) && D.has_arc(i, u)) Au |= (1u << idx[i]);
        if (!is_pair_hit(H, Au)) continue;
        u32 Bu = D.out[u];
        u32 tmp = Bu;
        bool ok_peel = false;
        while (tmp) {
            int b1 = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            if (((D.out[b1] | (1u << b1)) & Bu) == Bu) {
                u32 Sb1 = 0;
                for (int i = 0; i < D.n; ++i)
                    if (((hmask >> i) & 1u) && (D.has_arc(b1, i) || D.has_arc(i, b1)))
                        Sb1 |= (1u << idx[i]);
                if (is_struct_hb(H, Sb1)) { ok_peel = true; break; }
                u32 Au_in = Au & Sb1;
                u32 Au_out = Au & ~Sb1;
                if (Au_out != 0 && is_struct_hb(H, Au_in)) {
                    bool all_comp = true;
                    u32 t2 = Au_out;
                    while (t2) {
                        int a = __builtin_ctz(t2); t2 &= t2 - 1;
                        if (((H.out[a] | H.in[a]) & Sb1) != Sb1) { all_comp = false; break; }
                    }
                    if (all_comp) { ok_peel = true; break; }
                }
            }
        }
        if (ok_peel && det_sp_reducible_l224(H)) return true;
    }

    // 3-vertex subdivision path contraction
    for (int u1 = 0; u1 < D.n; ++u1) {
        if (__builtin_popcount(D.in[u1]) == 1 && __builtin_popcount(D.out[u1]) == 1) {
            int p = __builtin_ctz(D.in[u1]);
            int u2 = __builtin_ctz(D.out[u1]);
            if (u2 != p && __builtin_popcount(D.in[u2]) == 1 && __builtin_popcount(D.out[u2]) == 1) {
                int u3 = __builtin_ctz(D.out[u2]);
                if (u3 != p && u3 != u1 && __builtin_popcount(D.in[u3]) == 1 && __builtin_popcount(D.out[u3]) == 1) {
                    int w = __builtin_ctz(D.out[u3]);
                    if (w != u1 && w != u2) {
                        u32 hmask = full & ~((1u<<u1)|(1u<<u2)|(1u<<u3));
                        Digraph H = D.induced(hmask);
                        vector<int> idx(D.n, -1); int pos = 0;
                        for (int i = 0; i < D.n; ++i) if ((hmask>>i)&1u) idx[i] = pos++;
                        if (p != w) H.add_arc(idx[p], idx[w]);
                        if (H.is_sf() && det_sp_reducible_l224(H)) return true;
                    }
                }
            }
        }
    }

    // Repaired DigonDel
    for (int u0 = 0; u0 < D.n; ++u0) {
        for (int u1 = u0 + 1; u1 < D.n; ++u1) {
            if (!D.has_arc(u0, u1) || !D.has_arc(u1, u0)) continue;
            u32 hmask = full & ~((1u << u0) | (1u << u1));
            if (hmask == 0) continue;
            Digraph H = D.induced(hmask);
            if (!H.is_sf()) continue;
            vector<int> idx(D.n, -1); int pos = 0;
            for (int i = 0; i < D.n; ++i) if ((hmask>>i)&1u) idx[i] = pos++;
            u32 A0 = 0, B0 = 0, A1 = 0, B1 = 0;
            for (int i = 0; i < D.n; ++i) if ((hmask>>i)&1u) {
                if (D.has_arc(i, u0)) A0 |= (1u << idx[i]);
                else if (D.has_arc(u0, i)) B0 |= (1u << idx[i]);
                if (D.has_arc(i, u1)) A1 |= (1u << idx[i]);
                else if (D.has_arc(u1, i)) B1 |= (1u << idx[i]);
            }
            u32 S0 = A0 | B0, S1 = A1 | B1;
            if (!is_struct_hb(H, S0) || !is_struct_hb(H, S1)) continue;
            u32 B0p = B0 & ~(A0 | A1), B1p = B1 & ~(A0 | A1);
            bool cond1 = ((B0p & B1p) == 0);
            if (cond1) {
                u32 t = B0p;
                while (t) {
                    int x = __builtin_ctz(t); t &= t - 1;
                    if (((H.out[x] | H.in[x]) & B1p) != B1p) { cond1 = false; break; }
                }
            }
            u32 r0 = A1 | H.Nminus_closed(A0);
            u32 r1 = A0 | H.Nminus_closed(A1);
            bool cond2 = ((B0 & r0) == B0) && ((B1 & r1) == B1);
            if ((cond1 || cond2) && det_sp_reducible_l224(H)) return true;
        }
    }

    return false;
}

void print_digraph(const Digraph& D) {
    cout << "n=" << D.n << " arcs: ";
    for (int u = 0; u < D.n; ++u)
        for (int v = 0; v < D.n; ++v)
            if (D.has_arc(u, v)) cout << u << "->" << v << " ";
    cout << "\n";
}

int main() {
    auto n6_all = gen_all_n6_orisc_dplus2();
    cout << "Exhaustive n=6 OriSC Delta^+<=2 classes: " << n6_all.size() << "\n";

    T2Stats st6;
    for (const auto& D : n6_all) analyze_t2(D, st6);
    cout << "\n=== TARGET 2: Exhaustive n=6 OriSC Delta^+<=2 (" << st6.total << " classes) ===\n";
    cout << "  has_SP:                   " << st6.has_sp << "/" << st6.total << "\n";
    cout << "  Q2A has_QK_comp_kern:     " << st6.has_qk_comp_kern << "/" << st6.total << "\n";
    cout << "  Q2A has_maxIS_comp_kern:  " << st6.has_maxis_comp_kern << "/" << st6.total << "\n";
    cout << "  Q2B has_minQK_SP_mate:    " << st6.has_minqk_sp_mate << "/" << st6.total << "\n";
    cout << "  Q2B has_maxIS_SP_mate:    " << st6.has_maxis_sp_mate << "/" << st6.total << "\n";
    cout << "  has_maxIS_R0_kern:        " << st6.has_maxis_R0_kern << "/" << st6.total << "\n";
    cout << "  all_maxIS_R0_kern:        " << st6.all_maxis_R0_kern << "/" << st6.total << "\n";
    cout << "  maxIS_R0_kern_ext_SP:     " << st6.has_maxis_R0_kern_ext_sp << "/" << st6.total << "\n";
    cout << "  maxIS_R0_kern_ext_CK:     " << st6.has_maxis_R0_kern_ext_ck << "/" << st6.total << "\n";
    if (st6.found_ce_comp_kern) { cout << "  CE Q2A (n=6): "; print_digraph(st6.ce_comp_kern); }
    if (st6.found_ce_maxis_comp_kern) { cout << "  CE maxIS comp_kern (n=6): "; print_digraph(st6.ce_maxis_comp_kern); }
    if (st6.found_ce_maxis_R0_kern) { cout << "  CE maxIS R0_kern (n=6): "; print_digraph(st6.ce_maxis_R0_kern); }

    mt19937 rng(20261205);
    T2Stats st_rand;
    for (int n = 7; n <= 14; ++n) {
        int cnt = (n <= 11 ? 600 : 400);
        for (int i = 0; i < cnt; ++i) {
            bool allow_dig = (i % 3 == 0);
            bool req_sc = (i % 4 != 0);
            Digraph D = gen_rand_dplus2(n, allow_dig, req_sc, rng);
            analyze_t2(D, st_rand);
        }
    }
    cout << "\n=== TARGET 2: Random Delta^+<=2 SF (n=7..14, " << st_rand.total << " graphs) ===\n";
    cout << "  has_SP:                   " << st_rand.has_sp << "/" << st_rand.total << "\n";
    cout << "  Q2A has_QK_comp_kern:     " << st_rand.has_qk_comp_kern << "/" << st_rand.total << "\n";
    cout << "  Q2A has_maxIS_comp_kern:  " << st_rand.has_maxis_comp_kern << "/" << st_rand.total << "\n";
    cout << "  Q2B has_minQK_SP_mate:    " << st_rand.has_minqk_sp_mate << "/" << st_rand.total << "\n";
    cout << "  Q2B has_maxIS_SP_mate:    " << st_rand.has_maxis_sp_mate << "/" << st_rand.total << "\n";
    cout << "  has_maxIS_R0_kern:        " << st_rand.has_maxis_R0_kern << "/" << st_rand.total << "\n";
    cout << "  all_maxIS_R0_kern:        " << st_rand.all_maxis_R0_kern << "/" << st_rand.total << "\n";
    cout << "  maxIS_R0_kern_ext_SP:     " << st_rand.has_maxis_R0_kern_ext_sp << "/" << st_rand.total << "\n";
    cout << "  maxIS_R0_kern_ext_CK:     " << st_rand.has_maxis_R0_kern_ext_ck << "/" << st_rand.total << "\n";
    if (st_rand.found_ce_comp_kern) { cout << "  CE Q2A (rand): "; print_digraph(st_rand.ce_comp_kern); }
    if (st_rand.found_ce_maxis_comp_kern) { cout << "  CE maxIS comp_kern (rand): "; print_digraph(st_rand.ce_maxis_comp_kern); }
    if (st_rand.found_ce_maxis_R0_kern) { cout << "  CE maxIS R0_kern (rand): "; print_digraph(st_rand.ce_maxis_R0_kern); }

    vector<int> escapers;
    for (size_t i = 0; i < n6_all.size(); ++i) {
        if (!det_sp_reducible_l224(n6_all[i])) escapers.push_back(i);
    }
    cout << "\n=== TARGET 3: Exhaustive n=6 OriSC Delta^+<=2 Det Strong-P ===\n";
    cout << "  Reduced: " << (n6_all.size() - escapers.size()) << "/" << n6_all.size()
         << " (" << fixed << setprecision(1) << 100.0 * (n6_all.size() - escapers.size()) / n6_all.size() << "%)\n";
    cout << "  Escapers: " << escapers.size() << "\n";

    map<vector<int>, int> outdeg_hist, indeg_hist;
    map<int, int> girth_hist;
    int has_dplus1 = 0, has_dminus1 = 0, is_2reg = 0, is_2outreg = 0;
    for (int idx : escapers) {
        const auto& D = n6_all[idx];
        vector<int> od(6), id(6);
        for (int u = 0; u < 6; ++u) {
            od[u] = __builtin_popcount(D.out[u]);
            id[u] = __builtin_popcount(D.in[u]);
        }
        sort(od.begin(), od.end());
        sort(id.begin(), id.end());
        outdeg_hist[od]++;
        indeg_hist[id]++;
        if (od[0] == 1) has_dplus1++;
        if (id[0] == 1) has_dminus1++;
        if (od[0] == 2) is_2outreg++;
        if (od[0] == 2 && id[0] == 2) is_2reg++;
        int g = 10;
        for (int s = 0; s < 6; ++s) {
            vector<int> dist(6, -1);
            queue<int> q;
            for (int v = 0; v < 6; ++v) if (D.has_arc(s, v)) { dist[v] = 1; q.push(v); }
            while (!q.empty()) {
                int u = q.front(); q.pop();
                if (u == s) { g = min(g, dist[u]); break; }
                for (int v = 0; v < 6; ++v) if (D.has_arc(u, v) && dist[v] == -1) {
                    dist[v] = dist[u] + 1; q.push(v);
                }
            }
        }
        girth_hist[g]++;
    }
    cout << "  has d^+=1: " << has_dplus1 << ", has d^-=1: " << has_dminus1
         << ", 2-out-reg: " << is_2outreg << ", 2-reg: " << is_2reg << "\n";
    cout << "  Out-degree profiles:\n";
    for (auto& [k, v] : outdeg_hist) {
        cout << "    ["; for (int i=0;i<6;++i) cout << k[i] << (i<5?",":""); cout << "]: " << v << "\n";
    }
    cout << "  In-degree profiles:\n";
    for (auto& [k, v] : indeg_hist) {
        cout << "    ["; for (int i=0;i<6;++i) cout << k[i] << (i<5?",":""); cout << "]: " << v << "\n";
    }
    cout << "  Girth histogram:\n";
    for (auto& [k, v] : girth_hist) cout << "    g=" << k << ": " << v << "\n";
    cout << "  Sample 10 escapers (first 5 with d^+=1, first 5 2-out-reg):\n";
    int c1 = 0, c2 = 0;
    for (int idx : escapers) {
        const auto& D = n6_all[idx];
        int min_od = 6;
        for (int u = 0; u < 6; ++u) min_od = min(min_od, __builtin_popcount(D.out[u]));
        if (min_od == 1 && c1 < 5) { cout << "    [d+=1 #" << idx << "] "; print_digraph(D); c1++; }
        if (min_od == 2 && c2 < 5) { cout << "    [2-out #" << idx << "] "; print_digraph(D); c2++; }
    }
    return 0;
}
