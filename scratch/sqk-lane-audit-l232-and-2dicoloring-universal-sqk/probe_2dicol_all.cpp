#include <bits/stdc++.h>
using namespace std;

using u32 = uint32_t;
using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u32> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool is_sf() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    bool is_acyclic(u32 mask) const {
        u32 rem = mask;
        while (rem) {
            u32 srcs = 0;
            u32 m = rem;
            while (m) {
                int v = __builtin_ctz(m);
                m &= m - 1;
                if ((in[v] & rem) == 0) srcs |= (1u << v);
            }
            if (!srcs) return false;
            rem &= ~srcs;
        }
        return true;
    }
    vector<int> topo_order(u32 mask) const {
        vector<int> ord;
        u32 rem = mask;
        while (rem) {
            u32 srcs = 0;
            u32 m = rem;
            while (m) {
                int v = __builtin_ctz(m);
                m &= m - 1;
                if ((in[v] & rem) == 0) srcs |= (1u << v);
            }
            if (!srcs) return {};
            u32 s = srcs;
            while (s) {
                int v = __builtin_ctz(s);
                s &= s - 1;
                ord.push_back(v);
            }
            rem &= ~srcs;
        }
        return ord;
    }
    u32 dag_kernel(u32 mask) const {
        u32 rem = mask, K = 0;
        while (rem) {
            u32 srcs = 0;
            u32 m = rem;
            while (m) {
                int v = __builtin_ctz(m);
                m &= m - 1;
                if ((in[v] & rem) == 0) srcs |= (1u << v);
            }
            K |= srcs;
            u32 covered = srcs;
            u32 s = srcs;
            while (s) {
                int v = __builtin_ctz(s);
                s &= s - 1;
                covered |= (out[v] & rem);
            }
            rem &= ~covered;
        }
        return K;
    }
    u32 Nplus_closed(u32 S) const {
        u32 res = S;
        u32 m = S;
        while (m) {
            int v = __builtin_ctz(m);
            m &= m - 1;
            res |= out[v];
        }
        return res;
    }
    u32 Nplus_le2(u32 S) const {
        u32 n1 = Nplus_closed(S);
        return Nplus_closed(n1);
    }
    bool is_indep(u32 S) const {
        u32 m = S;
        while (m) {
            int v = __builtin_ctz(m);
            m &= m - 1;
            if (out[v] & S) return false;
        }
        return true;
    }
    bool is_qk(u32 S) const {
        u32 all = (1u << n) - 1;
        return is_indep(S) && Nplus_le2(S) == all;
    }
    bool is_strong_p(u32 Q1, u32 Q2) const {
        u32 all = (1u << n) - 1;
        return (Q1 & Q2) == 0 && is_qk(Q1) && is_qk(Q2) &&
               ((Nplus_closed(Q1) | Nplus_closed(Q2)) == all);
    }
    bool is_cross_in_covered(u32 V1, u32 V2) const {
        u32 m = V1;
        while (m) {
            int v = __builtin_ctz(m);
            m &= m - 1;
            if ((in[v] & V2) == 0) return false;
        }
        return true;
    }
    pair<u32, u32> project(u32 V1, u32 V2, int mode = 0) const {
        if (mode == 0) {
            bool changed = true;
            while (changed) {
                changed = false;
                u32 m = V1;
                while (m) {
                    int v = __builtin_ctz(m);
                    m &= m - 1;
                    if ((in[v] & V2) == 0) {
                        V1 &= ~(1u << v);
                        V2 |= (1u << v);
                        changed = true;
                    }
                }
            }
            return {V1, V2};
        }
        auto ord = topo_order(V1);
        if (mode == 2) reverse(ord.begin(), ord.end());
        if (mode == 1 || mode == 2) {
            bool changed = true;
            while (changed) {
                changed = false;
                for (int v : ord) {
                    if ((V1 & (1u << v)) && (in[v] & V2) == 0) {
                        V1 &= ~(1u << v);
                        V2 |= (1u << v);
                        changed = true;
                    }
                }
            }
            return {V1, V2};
        }
        u32 K1 = dag_kernel(V1);
        bool changed = true;
        while (changed) {
            changed = false;
            for (int pass = 0; pass < 2; pass++) {
                for (int v : ord) {
                    if (!(V1 & (1u << v))) continue;
                    bool inK = (K1 & (1u << v)) != 0;
                    if (pass == 0 && inK) continue;
                    if ((in[v] & V2) == 0) {
                        V1 &= ~(1u << v);
                        V2 |= (1u << v);
                        changed = true;
                    }
                }
                if (changed) break;
            }
        }
        return {V1, V2};
    }
    u32 compute_U(u32 V1, u32 V2) const {
        u32 K1 = dag_kernel(V1);
        u32 cov = Nplus_le2(K1);
        return V2 & ~cov;
    }
    pair<u32, u32> grow(u32 V1, u32 V2) const {
        bool changed = true;
        while (changed) {
            changed = false;
            u32 m = V2;
            while (m) {
                int v = __builtin_ctz(m);
                m &= m - 1;
                if ((in[v] & (V2 & ~(1u << v))) == 0) continue;
                u32 nV1 = V1 | (1u << v);
                u32 nV2 = V2 & ~(1u << v);
                if (is_cross_in_covered(nV1, nV2) && is_acyclic(nV1)) {
                    V1 = nV1;
                    V2 = nV2;
                    changed = true;
                    break;
                }
            }
        }
        return {V1, V2};
    }
    pair<u32, u32> block_swap(u32 V1, u32 V2, int s) const {
        u32 S = 0;
        u32 m = V1;
        while (m) {
            int v = __builtin_ctz(m);
            m &= m - 1;
            if ((in[v] & V2) == (1u << s)) S |= (1u << v);
        }
        u32 V1p = (V1 & ~S) | (1u << s);
        u32 V2p = (V2 & ~(1u << s)) | S;
        return {V1p, V2p};
    }
};

Digraph gen_random_2dicol(int n, mt19937_64& rng, double p_intra, double p_inter, bool oriented) {
    while (true) {
        Digraph D(n);
        int k = 1 + (rng() % (n - 1));
        uniform_real_distribution<double> U(0.0, 1.0);
        for (int i = 0; i < k; i++)
            for (int j = i + 1; j < k; j++)
                if (U(rng) < p_intra) D.add_arc(i, j);
        for (int i = k; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if (U(rng) < p_intra) D.add_arc(i, j);
        for (int i = 0; i < k; i++) {
            for (int j = k; j < n; j++) {
                if (oriented) {
                    double r = U(rng);
                    if (r < p_inter / 2.0) D.add_arc(i, j);
                    else if (r < p_inter) D.add_arc(j, i);
                } else {
                    if (U(rng) < p_inter) D.add_arc(i, j);
                    if (U(rng) < p_inter) D.add_arc(j, i);
                }
            }
        }
        for (int i = 0; i < k; i++) {
            if (D.in[i] == 0) {
                int j = k + (rng() % (n - k));
                if (oriented && (D.out[i] & (1u << j))) {
                    bool added = false;
                    for (int t = 0; t < n - k; t++) {
                        int jj = k + ((j - k + t) % (n - k));
                        if (!(D.out[i] & (1u << jj))) { D.add_arc(jj, i); added = true; break; }
                    }
                    if (!added) break;
                } else {
                    D.add_arc(j, i);
                }
            }
        }
        for (int j = k; j < n; j++) {
            if (D.in[j] == 0) {
                int i = rng() % k;
                if (oriented && (D.out[j] & (1u << i))) {
                    bool added = false;
                    for (int t = 0; t < k; t++) {
                        int ii = (i + t) % k;
                        if (!(D.out[j] & (1u << ii))) { D.add_arc(ii, j); added = true; break; }
                    }
                    if (!added) break;
                } else {
                    D.add_arc(i, j);
                }
            }
        }
        if (D.is_sf()) return D;
    }
}

struct BSResult {
    bool hit_U_empty = false;
    bool hit_disj_K2_dqk = false;
    bool hit_disj_K2_sp = false;
    bool hit_sideswap_U_empty = false;
    bool hit_sym_proj_dqk = false;
    int steps = 0;
};

BSResult run_bs_loop(const Digraph& D, u32 V1, u32 V2, bool do_grow) {
    BSResult res;
    auto p = D.project(V1, V2, 0);
    V1 = p.first; V2 = p.second;
    if (do_grow) { auto g = D.grow(V1, V2); V1 = g.first; V2 = g.second; }

    unordered_set<u32> seen;
    for (int step = 0; step < 200; step++) {
        res.steps = step;
        u32 U = D.compute_U(V1, V2);
        if (U == 0) { res.hit_U_empty = true; return res; }
        for (int mode : {1, 2, 3}) {
            auto sp = D.project(V2, V1, mode);
            u32 V2s = sp.first, V1s = sp.second;
            if (D.compute_U(V2s, V1s) == 0) res.hit_sideswap_U_empty = true;
            u32 K2 = D.dag_kernel(V2);
            u32 K1p = D.dag_kernel(V1s);
            if ((K2 & K1p) == 0) res.hit_sym_proj_dqk = true;
        }
        if (seen.count(V1)) return res;
        seen.insert(V1);

        u32 K2 = D.dag_kernel(V2);
        int chosen_s = __builtin_ctz(U);
        u32 m = U;
        while (m) {
            int s = __builtin_ctz(m);
            m &= m - 1;
            auto bs = D.block_swap(V1, V2, s);
            u32 K2p = D.dag_kernel(bs.second);
            if ((K2 & K2p) == 0) {
                res.hit_disj_K2_dqk = true;
                if (D.is_strong_p(K2, K2p)) res.hit_disj_K2_sp = true;
            }
        }
        auto bs = D.block_swap(V1, V2, chosen_s);
        V1 = bs.first; V2 = bs.second;
        if (do_grow) { auto g = D.grow(V1, V2); V1 = g.first; V2 = g.second; }
    }
    return res;
}

int main() {
    {
        Digraph D(6);
        D.add_arc(0, 1);
        D.add_arc(1, 2);
        D.add_arc(0, 3);
        D.add_arc(1, 3);
        D.add_arc(2, 4);
        D.add_arc(4, 0);
        D.add_arc(3, 5);
        u32 V1 = (1u << 4) | (1u << 5);
        u32 V2 = (1u << 0) | (1u << 1) | (1u << 2) | (1u << 3);
        u32 K2 = D.dag_kernel(V2);
        u32 U = D.compute_U(V1, V2);
        auto bs = D.block_swap(V1, V2, 2);
        u32 K2p = D.dag_kernel(bs.second);
        cout << "=== 6v Theorem 3.7 Audit Witness ===\n";
        cout << "SF=" << D.is_sf() << " V1_acyc=" << D.is_acyclic(V1) << " V2_acyc=" << D.is_acyclic(V2)
             << " CIC=" << D.is_cross_in_covered(V1, V2) << "\n";
        cout << "K2=" << K2 << " U=" << U << " K2'=" << K2p
             << " Disj=" << ((K2 & K2p) == 0)
             << " bothQK=" << (D.is_qk(K2) && D.is_qk(K2p))
             << " StrongP=" << D.is_strong_p(K2, K2p)
             << " missed=" << (((1u << 6) - 1) & ~(D.Nplus_closed(K2) | D.Nplus_closed(K2p))) << "\n";
    }

    mt19937_64 rng(20261205);

    cout << "\n=== Target 2A & 2C: Random 2-dicolorable SF digraphs (n=6..16) ===\n";
    int total_tested = 0;
    int bs_cycle_no_U0 = 0;
    int fail_2A_dqk = 0;
    int fail_2A_sp = 0;
    int fail_2A_with_sym = 0;
    int sym_proj_topo_fail = 0;
    int sym_proj_rev_fail = 0;
    int sym_proj_avoid_fail = 0;
    int sym_proj_all3_fail = 0;
    int thm37_triggers = 0, thm37_sp_fails = 0;

    for (int n = 6; n <= 16; n++) {
        int trials = (n <= 12) ? 1500 : 800;
        for (int t = 0; t < trials; t++) {
            double p_intra = (t % 3 == 0) ? 0.2 : ((t % 3 == 1) ? 0.4 : 0.65);
            double p_inter = (t % 4 == 0) ? 0.2 : ((t % 4 == 1) ? 0.35 : 0.55);
            bool ori = (t % 2 == 0);
            Digraph D = gen_random_2dicol(n, rng, p_intra, p_inter, ori);
            total_tested++;
            u32 V1 = 0, V2 = 0;
            u32 all = (1u << n) - 1;
            for (int k = 1; k < n; k++) {
                u32 m1 = (1u << k) - 1;
                if (D.is_acyclic(m1) && D.is_acyclic(all ^ m1)) { V1 = m1; V2 = all ^ m1; break; }
            }
            auto pr = D.project(V1, V2, 0);
            V1 = pr.first; V2 = pr.second;

            u32 K2 = D.dag_kernel(V2);
            bool ok_topo = ((K2 & D.dag_kernel(D.project(V2, V1, 1).second)) == 0);
            bool ok_rev  = ((K2 & D.dag_kernel(D.project(V2, V1, 2).second)) == 0);
            bool ok_avd  = ((K2 & D.dag_kernel(D.project(V2, V1, 3).second)) == 0);
            if (!ok_topo) sym_proj_topo_fail++;
            if (!ok_rev)  sym_proj_rev_fail++;
            if (!ok_avd)  sym_proj_avoid_fail++;
            if (!ok_topo && !ok_rev && !ok_avd) sym_proj_all3_fail++;

            u32 U = D.compute_U(V1, V2);
            if (U) {
                u32 m = U;
                while (m) {
                    int s = __builtin_ctz(m);
                    m &= m - 1;
                    u32 S = 0, m1 = V1;
                    while (m1) {
                        int v = __builtin_ctz(m1); m1 &= m1 - 1;
                        if ((D.in[v] & V2) == (1u << s)) S |= (1u << v);
                    }
                    u32 srcS = 0, ms = S;
                    while (ms) {
                        int v = __builtin_ctz(ms); ms &= ms - 1;
                        if ((D.in[v] & S) == 0) srcS |= (1u << v);
                    }
                    u32 nplus_srcS = 0, m2 = srcS;
                    while (m2) { int v = __builtin_ctz(m2); m2 &= m2 - 1; nplus_srcS |= D.out[v]; }
                    u32 K2ms = K2 & ~(1u << s);
                    if ((K2ms & ~nplus_srcS) == 0) {
                        thm37_triggers++;
                        auto bs = D.block_swap(V1, V2, s);
                        u32 K2p = D.dag_kernel(bs.second);
                        if (!D.is_strong_p(K2, K2p)) thm37_sp_fails++;
                    }
                }
            }

            auto res = run_bs_loop(D, V1, V2, true);
            if (!res.hit_U_empty) {
                bs_cycle_no_U0++;
                if (!res.hit_disj_K2_dqk && !res.hit_sideswap_U_empty) fail_2A_dqk++;
                if (!res.hit_disj_K2_sp && !res.hit_sideswap_U_empty) fail_2A_sp++;
                if (!res.hit_disj_K2_dqk && !res.hit_sideswap_U_empty && !res.hit_sym_proj_dqk) fail_2A_with_sym++;
            }
        }
    }
    cout << "total_tested=" << total_tested << "\n";
    cout << "Grow+BS cycles (no U=0): " << bs_cycle_no_U0 << "\n";
    cout << "fail_2A_dqk=" << fail_2A_dqk << " fail_2A_sp=" << fail_2A_sp
         << " fail_2A_with_sym=" << fail_2A_with_sym << "\n";
    cout << "Thm3.7 triggers=" << thm37_triggers << " Strong-P fails among triggers=" << thm37_sp_fails << "\n";
    cout << "SymProj fails (out of " << total_tested << " single random CIC 2-dicols): "
         << "topo=" << sym_proj_topo_fail
         << " rev=" << sym_proj_rev_fail
         << " avoidK2=" << sym_proj_avoid_fail
         << " all3=" << sym_proj_all3_fail << "\n";

    cout << "\n=== Target 2B: Extremal CIC 2-dicolorings (max |V1|, min |K2|, min |U|, all SymProj fail?) ===\n";
    int ext_tested = 0;
    int maxV1_has_U = 0, maxV1_all_have_U = 0;
    int minK2_has_U = 0, minK2_all_have_U = 0;
    int minU_gt0 = 0;
    int all_CIC_fail_symproj_topo = 0, all_CIC_fail_symproj_any = 0;
    int maxV1_fail_symproj_topo = 0;

    for (int n = 6; n <= 10; n++) {
        int trials = (n <= 8) ? 400 : 120;
        u32 all = (1u << n) - 1;
        for (int t = 0; t < trials; t++) {
            Digraph D = gen_random_2dicol(n, rng, 0.35, 0.35, (t % 2 == 0));
            ext_tested++;
            int best_V1 = -1, best_K2 = 1e9, best_U = 1e9;
            vector<u32> cics;
            for (u32 V1 = 0; V1 < all; V1++) {
                u32 V2 = all ^ V1;
                if (D.is_acyclic(V1) && D.is_acyclic(V2) && D.is_cross_in_covered(V1, V2)) {
                    cics.push_back(V1);
                    int sz1 = __builtin_popcount(V1);
                    int szK2 = __builtin_popcount(D.dag_kernel(V2));
                    int szU = __builtin_popcount(D.compute_U(V1, V2));
                    best_V1 = max(best_V1, sz1);
                    best_K2 = min(best_K2, szK2);
                    best_U = min(best_U, szU);
                }
            }
            if (best_U > 0) minU_gt0++;

            bool any_maxV1_U0 = false, any_maxV1_Upos = false;
            bool any_minK2_U0 = false, any_minK2_Upos = false;
            bool any_sym_topo_ok = false, any_sym_any_ok = false;
            bool any_maxV1_sym_topo_fail = false;

            for (u32 V1 : cics) {
                u32 V2 = all ^ V1;
                int sz1 = __builtin_popcount(V1);
                int szK2 = __builtin_popcount(D.dag_kernel(V2));
                u32 U = D.compute_U(V1, V2);
                u32 K2 = D.dag_kernel(V2);
                bool st = ((K2 & D.dag_kernel(D.project(V2, V1, 1).second)) == 0);
                bool sr = ((K2 & D.dag_kernel(D.project(V2, V1, 2).second)) == 0);
                bool sa = ((K2 & D.dag_kernel(D.project(V2, V1, 3).second)) == 0);
                if (st) any_sym_topo_ok = true;
                if (st || sr || sa) any_sym_any_ok = true;

                if (sz1 == best_V1) {
                    if (U == 0) any_maxV1_U0 = true;
                    else any_maxV1_Upos = true;
                    if (!st) any_maxV1_sym_topo_fail = true;
                }
                if (szK2 == best_K2) {
                    if (U == 0) any_minK2_U0 = true;
                    else any_minK2_Upos = true;
                }
            }
            if (any_maxV1_Upos) maxV1_has_U++;
            if (!any_maxV1_U0) maxV1_all_have_U++;
            if (any_minK2_Upos) minK2_has_U++;
            if (!any_minK2_U0) minK2_all_have_U++;
            if (!any_sym_topo_ok) all_CIC_fail_symproj_topo++;
            if (!any_sym_any_ok) all_CIC_fail_symproj_any++;
            if (any_maxV1_sym_topo_fail) maxV1_fail_symproj_topo++;
        }
    }
    cout << "ext_tested=" << ext_tested << "\n";
    cout << "max|V1|: some has U!=0: " << maxV1_has_U << ", ALL max|V1| have U!=0: " << maxV1_all_have_U
         << ", max|V1| fails SymProj(topo): " << maxV1_fail_symproj_topo << "\n";
    cout << "min|K2|: some has U!=0: " << minK2_has_U << ", ALL min|K2| have U!=0: " << minK2_all_have_U << "\n";
    cout << "min|U| > 0 (NO CIC has U=0): " << minU_gt0 << "\n";
    cout << "ALL CIC fail SymProj(topo): " << all_CIC_fail_symproj_topo
         << ", ALL CIC fail SymProj(any): " << all_CIC_fail_symproj_any << "\n";

    return 0;
}
