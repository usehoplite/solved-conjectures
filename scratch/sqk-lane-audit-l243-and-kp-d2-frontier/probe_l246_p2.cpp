#include <bits/stdc++.h>
using namespace std;
using u32 = uint32_t;

struct Digraph {
    int n;
    vector<u32> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool is_sf(u32 mask) const {
        for (u32 m = mask; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            if ((in[v] & mask) == 0) return false;
        }
        return true;
    }
    bool is_sf() const { return is_sf((1u << n) - 1); }
};

bool find_out_kernel(const Digraph& D, u32 mask, u32& ker) {
    function<bool(u32, u32, u32)> dfs = [&](u32 K, u32 dom, u32 avail) -> bool {
        u32 undom = mask & ~dom;
        if (undom == 0) { ker = K; return true; }
        int best_v = -1, best_cnt = 1e9;
        for (u32 m = undom; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            u32 cands = (D.in[v] & avail) | ((avail >> v & 1u) ? (1u << v) : 0u);
            if (cands == 0) return false;
            int cnt = __builtin_popcount(cands);
            if (cnt < best_cnt) { best_cnt = cnt; best_v = v; if (cnt == 1) break; }
        }
        u32 cands = (D.in[best_v] & avail) | ((avail >> best_v & 1u) ? (1u << best_v) : 0u);
        for (u32 m = cands; m; m &= m - 1) {
            int u = __builtin_ctz(m);
            if (dfs(K | (1u << u), dom | (1u << u) | (D.out[u] & mask),
                    avail & ~((1u << u) | D.out[u] | D.in[u]))) return true;
        }
        return false;
    };
    return dfs(0, 0, mask);
}

bool find_two_kp(const Digraph& D, u32& U_out, u32& T_out) {
    int n = D.n;
    u32 all = (1u << n) - 1;
    vector<uint8_t> has_ker(1u << n, 0);
    has_ker[0] = 1;
    for (u32 m = 1; m <= all; ++m) {
        u32 k = 0;
        has_ker[m] = find_out_kernel(D, m, k) ? 1 : 0;
    }
    vector<uint8_t> okp(1u << n, 1);
    for (u32 m = 1; m <= all; ++m) {
        if (!has_ker[m]) { okp[m] = 0; continue; }
        for (int i = 0; i < n; ++i)
            if (((m >> i) & 1u) && !okp[m ^ (1u << i)]) { okp[m] = 0; break; }
    }
    for (u32 u = 0; u <= all; ++u) {
        u32 t = all ^ u;
        if (u > t) continue;
        if (okp[u] && okp[t]) { U_out = u; T_out = t; return true; }
    }
    return false;
}

bool is_indep(const Digraph& D, u32 S) {
    for (u32 m = S; m; m &= m - 1) if (D.out[__builtin_ctz(m)] & S) return false;
    return true;
}
u32 closed_out(const Digraph& D, u32 S, u32 mask) {
    u32 res = S;
    for (u32 m = S; m; m &= m - 1) res |= (D.out[__builtin_ctz(m)] & mask);
    return res;
}
bool is_qk(const Digraph& D, u32 Q, u32 mask) {
    if (!is_indep(D, Q)) return false;
    return closed_out(D, closed_out(D, Q, mask), mask) == mask;
}
bool has_d2(const Digraph& D, u32& Q1_out, u32& Q2_out) {
    int n = D.n;
    u32 all = (1u << n) - 1;
    vector<u32> qks;
    function<void(int, u32)> gen = [&](int idx, u32 cur) {
        if (idx == n) { if (cur && is_qk(D, cur, all)) qks.push_back(cur); return; }
        gen(idx + 1, cur);
        if (((D.out[idx] | D.in[idx]) & cur) == 0) gen(idx + 1, cur | (1u << idx));
    };
    gen(0, 0);
    for (size_t i = 0; i < qks.size(); ++i)
        for (size_t j = i + 1; j < qks.size(); ++j)
            if ((qks[i] & qks[j]) == 0) { Q1_out = qks[i]; Q2_out = qks[j]; return true; }
    return false;
}

bool has_strong_p(const Digraph& D) {
    int n = D.n;
    u32 all = (1u << n) - 1;
    vector<u32> qks;
    function<void(int, u32)> gen = [&](int idx, u32 cur) {
        if (idx == n) { if (cur && is_qk(D, cur, all)) qks.push_back(cur); return; }
        gen(idx + 1, cur);
        if (((D.out[idx] | D.in[idx]) & cur) == 0) gen(idx + 1, cur | (1u << idx));
    };
    gen(0, 0);
    for (size_t i = 0; i < qks.size(); ++i)
        for (size_t j = i + 1; j < qks.size(); ++j)
            if ((qks[i] & qks[j]) == 0 && (closed_out(D, qks[i], all) | closed_out(D, qks[j], all)) == all)
                return true;
    return false;
}

int main() {
    mt19937 rng(987654321);

    int tested_3reg = 0, non2kp_3reg = 0, non2kp_sp_fail = 0, non2kp_d2_fail = 0;
    int non2kp_has_v_2kp = 0, non2kp_has_v_sf2kp = 0, non2kp_has_I_2kp = 0, non2kp_has_I_sf2kp = 0;
    int non2kp_oriented = 0, non2kp_with_digon = 0;
    for (int trial = 0; trial < 15000; ++trial) {
        int n = (trial < 6000) ? 7 : ((trial < 11000) ? 8 : 9);
        Digraph D(n);
        bool in_mode = (trial & 1);
        for (int i = 0; i < n; ++i) {
            vector<int> cand;
            for (int j = 0; j < n; ++j) if (j != i) cand.push_back(j);
            shuffle(cand.begin(), cand.end(), rng);
            for (int k = 0; k < 3; ++k) {
                if (!in_mode) D.add_arc(i, cand[k]);
                else D.add_arc(cand[k], i);
            }
        }
        if (!D.is_sf()) continue;
        tested_3reg++;
        u32 u, t;
        if (!find_two_kp(D, u, t)) {
            non2kp_3reg++;
            bool has_dig = false;
            for (int i = 0; i < n; ++i) if (D.out[i] & D.in[i]) has_dig = true;
            if (has_dig) non2kp_with_digon++; else non2kp_oriented++;
            if (!has_strong_p(D)) non2kp_sp_fail++;
            u32 q1, q2;
            if (!has_d2(D, q1, q2)) non2kp_d2_fail++;
            bool fv_2kp = false, fv_sf2kp = false;
            for (int v = 0; v < n; ++v) {
                Digraph DH(n - 1);
                vector<int> idx(n, -1); int c = 0;
                for (int i = 0; i < n; ++i) if (i != v) idx[i] = c++;
                for (int i = 0; i < n; ++i) if (i != v)
                    for (int j = 0; j < n; ++j) if (j != v && ((D.out[i] >> j) & 1))
                        DH.add_arc(idx[i], idx[j]);
                u32 hu, ht;
                if (find_two_kp(DH, hu, ht)) {
                    fv_2kp = true;
                    if (DH.is_sf()) fv_sf2kp = true;
                }
            }
            if (fv_2kp) non2kp_has_v_2kp++;
            if (fv_sf2kp) non2kp_has_v_sf2kp++;
            bool fI_2kp = fv_2kp, fI_sf2kp = fv_sf2kp;
            if (!fI_sf2kp) {
                u32 all = (1u << n) - 1;
                for (u32 I = 1; I < all && !fI_sf2kp; ++I) {
                    if (!is_indep(D, I)) continue;
                    u32 H = all ^ I;
                    int m = __builtin_popcount(H);
                    if (m == 0) continue;
                    Digraph DH(m);
                    vector<int> idx(n, -1); int c = 0;
                    for (int i = 0; i < n; ++i) if ((H >> i) & 1) idx[i] = c++;
                    for (int i = 0; i < n; ++i) if ((H >> i) & 1)
                        for (int j = 0; j < n; ++j) if (((H >> j) & 1) && ((D.out[i] >> j) & 1))
                            DH.add_arc(idx[i], idx[j]);
                    u32 hu, ht;
                    if (find_two_kp(DH, hu, ht)) {
                        fI_2kp = true;
                        if (DH.is_sf()) fI_sf2kp = true;
                    }
                }
            }
            if (fI_2kp) non2kp_has_I_2kp++;
            if (fI_sf2kp) non2kp_has_I_sf2kp++;
        }
    }
    cout << "[Part A: 3-out/3-in-reg SF] tested=" << tested_3reg << " non2kp=" << non2kp_3reg
         << " (ori=" << non2kp_oriented << ", digon=" << non2kp_with_digon << ")"
         << " sp_fail=" << non2kp_sp_fail << " d2_fail=" << non2kp_d2_fail
         << " v_2kp=" << non2kp_has_v_2kp << " v_sf2kp=" << non2kp_has_v_sf2kp
         << " I_2kp=" << non2kp_has_I_2kp << " I_sf2kp=" << non2kp_has_I_sf2kp << "\n";

    int ori3_tested = 0, ori3_non2kp = 0, ori3_sp_fail = 0, ori3_d2_fail = 0, ori3_v_sf2kp = 0;
    for (int trial = 0; trial < 15000; ++trial) {
        int n = (trial < 5000) ? 7 : ((trial < 10000) ? 8 : 9);
        Digraph D(n);
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j) {
                if ((rng() % 100) < (n == 7 ? 100 : (n == 8 ? 85 : 75))) {
                    if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                }
            }
        bool ok = D.is_sf();
        for (int i = 0; i < n && ok; ++i) if (__builtin_popcount(D.out[i]) > 3) ok = false;
        if (!ok) continue;
        ori3_tested++;
        u32 u, t;
        if (!find_two_kp(D, u, t)) {
            ori3_non2kp++;
            if (!has_strong_p(D)) ori3_sp_fail++;
            u32 q1, q2;
            if (!has_d2(D, q1, q2)) ori3_d2_fail++;
            bool fv_sf2kp = false;
            for (int v = 0; v < n && !fv_sf2kp; ++v) {
                Digraph DH(n - 1);
                vector<int> idx(n, -1); int c = 0;
                for (int i = 0; i < n; ++i) if (i != v) idx[i] = c++;
                for (int i = 0; i < n; ++i) if (i != v)
                    for (int j = 0; j < n; ++j) if (j != v && ((D.out[i] >> j) & 1))
                        DH.add_arc(idx[i], idx[j]);
                u32 hu, ht;
                if (DH.is_sf() && find_two_kp(DH, hu, ht)) fv_sf2kp = true;
            }
            if (fv_sf2kp) ori3_v_sf2kp++;
        }
    }
    cout << "[Part B: Ori Delta^+<=3 SF] tested=" << ori3_tested << " non2kp=" << ori3_non2kp
         << " sp_fail=" << ori3_sp_fail << " d2_fail=" << ori3_d2_fail
         << " v_sf2kp=" << ori3_v_sf2kp << "\n";

    int pC_tested = 0, pC_already_2kp = 0, pC_has_sf_split = 0, pC_no_sf_split = 0, pC_d2_fail = 0;
    for (int trial = 0; trial < 3000; ++trial) {
        int nH = 5 + (rng() % 4);
        int nI = 1 + (rng() % 3);
        int n = nH + nI;
        Digraph D(n);
        u32 H_mask = (1u << nH) - 1;
        int num_src = 1 + (rng() % 2);
        u32 U0 = 0, T0 = 0;
        for (int i = 0; i < nH; ++i) { if (rng() & 1) U0 |= (1u << i); else T0 |= (1u << i); }
        for (int i = 0; i < nH; ++i)
            for (int j = i + 1; j < nH; ++j) {
                if (j < num_src) continue;
                if (((U0 >> i) & 1) == ((U0 >> j) & 1)) {
                    if ((rng() % 100) < 55) D.add_arc(i, j);
                } else {
                    if ((rng() % 100) < 40) D.add_arc(i, j);
                    if (i >= num_src && (rng() % 100) < 40) D.add_arc(j, i);
                }
            }
        for (int i = nH; i < n; ++i) {
            for (int j = 0; j < nH; ++j) {
                if ((rng() % 100) < 40) D.add_arc(j, i);
                if ((rng() % 100) < 40) D.add_arc(i, j);
            }
            if ((D.in[i] & H_mask) == 0) D.add_arc(rng() % nH, i);
        }
        for (int i = 0; i < nH; ++i) {
            if ((D.in[i] & H_mask) == 0 && D.in[i] == 0) {
                D.add_arc(nH + (rng() % nI), i);
            }
        }
        if (!D.is_sf() || D.is_sf(H_mask)) continue;
        pC_tested++;
        u32 u, t;
        if (find_two_kp(D, u, t)) { pC_already_2kp++; continue; }
        u32 q1, q2;
        if (!has_d2(D, q1, q2)) pC_d2_fail++;
        bool found = false;
        u32 all = (1u << n) - 1;
        for (u32 I2 = 1; I2 < all && !found; ++I2) {
            if (!is_indep(D, I2)) continue;
            u32 H2 = all ^ I2;
            if (!D.is_sf(H2)) continue;
            int m = __builtin_popcount(H2);
            Digraph DH(m);
            vector<int> idx(n, -1); int c = 0;
            for (int i = 0; i < n; ++i) if ((H2 >> i) & 1) idx[i] = c++;
            for (int i = 0; i < n; ++i) if ((H2 >> i) & 1)
                for (int j = 0; j < n; ++j) if (((H2 >> j) & 1) && ((D.out[i] >> j) & 1))
                    DH.add_arc(idx[i], idx[j]);
            u32 hu, ht;
            if (find_two_kp(DH, hu, ht)) found = true;
        }
        if (found) pC_has_sf_split++;
        else pC_no_sf_split++;
    }
    cout << "[Part C: Non-SF H in I U H] tested=" << pC_tested << " already_2kp=" << pC_already_2kp
         << " non2kp_has_alt_SF_split=" << pC_has_sf_split
         << " non2kp_no_alt_SF_split=" << pC_no_sf_split
         << " d2_fail=" << pC_d2_fail << "\n";
    return 0;
}
