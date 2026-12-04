#include <bits/stdc++.h>
using namespace std;
using Mask = uint64_t;

struct Digraph {
    int n;
    vector<Mask> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    bool source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    bool is_indep(Mask S) const {
        Mask tmp = S;
        while (tmp) {
            int u = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            if (out[u] & S) return false;
        }
        return true;
    }
    Mask out_closed(Mask S) const {
        Mask res = S, tmp = S;
        while (tmp) {
            int u = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            res |= out[u];
        }
        return res;
    }
    Mask reach2(Mask S) const {
        Mask r1 = out_closed(S);
        return out_closed(r1);
    }
    bool is_qk(Mask S) const {
        Mask all = (1ULL << n) - 1;
        return is_indep(S) && reach2(S) == all;
    }
    bool is_t01_qk(Mask S, int v) const {
        return is_qk(S) && ((out_closed(S) >> v) & 1ULL);
    }
};

bool ok_bt(const Digraph& D, Mask uncov, Mask allowed, Mask& K) {
    if (uncov == 0) return true;
    Mask tmp = uncov;
    while (tmp) {
        int u = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        Mask cov_by = (D.in[u] & allowed) | (((allowed >> u) & 1ULL) ? (1ULL << u) : 0);
        if (cov_by == 0) return false;
        if ((cov_by & (cov_by - 1)) == 0) {
            int w = __builtin_ctzll(cov_by);
            K |= (1ULL << w);
            Mask nuncov = uncov & ~((1ULL << w) | D.out[w]);
            Mask nallow = allowed & ~((1ULL << w) | D.out[w] | D.in[w]);
            if (ok_bt(D, nuncov, nallow, K)) return true;
            K &= ~(1ULL << w);
            return false;
        }
    }
    int best_u = -1, best_c = 100;
    tmp = uncov;
    while (tmp) {
        int u = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        Mask cov_by = (D.in[u] & allowed) | (((allowed >> u) & 1ULL) ? (1ULL << u) : 0);
        int c = __builtin_popcountll(cov_by);
        if (c < best_c) { best_c = c; best_u = u; }
    }
    Mask cov_by = (D.in[best_u] & allowed) | (((allowed >> best_u) & 1ULL) ? (1ULL << best_u) : 0);
    while (cov_by) {
        int w = __builtin_ctzll(cov_by);
        cov_by &= cov_by - 1;
        K |= (1ULL << w);
        Mask nuncov = uncov & ~((1ULL << w) | D.out[w]);
        Mask nallow = allowed & ~((1ULL << w) | D.out[w] | D.in[w]);
        if (ok_bt(D, nuncov, nallow, K)) return true;
        K &= ~(1ULL << w);
    }
    return false;
}

Mask get_out_kernel(const Digraph& D, Mask sub) {
    Mask K = 0;
    bool ok = ok_bt(D, sub, sub, K);
    assert(ok);
    return K;
}

bool has_t01_sqk(const Digraph& D, int v, int limit, Mask& witness) {
    int n = D.n;
    bool found = false;
    function<void(int, Mask, int)> dfs = [&](int idx, Mask cur, int sz) {
        if (found) return;
        if (cur && D.is_t01_qk(cur, v)) { found = true; witness = cur; return; }
        if (sz == limit || idx == n) return;
        for (int i = idx; i < n && !found; ++i) {
            if ((D.out[i] & cur) == 0 && (D.in[i] & cur) == 0) {
                dfs(i + 1, cur | (1ULL << i), sz + 1);
            }
        }
    };
    dfs(0, 0, 0);
    return found;
}

void test_2kp_deep(mt19937_64& rng) {
    int total = 0, large_Q1 = 0;
    int has_in_comp = 0, has_in_comp_v = 0;
    int fail_any_t01 = 0;
    for (int n = 5; n <= 11; ++n) {
        for (int trial = 0; trial < 3000; ++trial) {
            int mode = trial % 2;
            double p = 0.15 + 0.65 * ((trial / 2) % 5) / 4.0;
            Digraph D(n);
            Mask A1 = 0, A2 = 0;
            uniform_real_distribution<double> U(0.0, 1.0);
            if (mode == 0) {
                int n1 = 1 + (rng() % (n - 1));
                for (int i = 0; i < n1; ++i) A1 |= (1ULL << i);
                for (int i = n1; i < n; ++i) A2 |= (1ULL << i);
                for (int i = 0; i < n1; ++i)
                    for (int j = i + 1; j < n1; ++j)
                        if (U(rng) < p) D.add_arc(i, j);
                for (int i = n1; i < n; ++i)
                    for (int j = i + 1; j < n; ++j)
                        if (U(rng) < p) D.add_arc(i, j);
                for (int i = 0; i < n1; ++i)
                    for (int j = n1; j < n; ++j) {
                        if (U(rng) < p) D.add_arc(i, j);
                        if (U(rng) < p) D.add_arc(j, i);
                    }
                for (int i = 0; i < n; ++i) if (D.in[i] == 0) {
                    if (i < n1) D.add_arc(n1 + rng() % (n - n1), i);
                    else D.add_arc(rng() % n1, i);
                }
            } else {
                vector<int> col(n);
                for (int i = 0; i < n; ++i) col[i] = rng() % 4;
                for (int i = 0; i < n; ++i) {
                    if (col[i] < 2) A1 |= (1ULL << i);
                    else A2 |= (1ULL << i);
                }
                if (A1 == 0 || A2 == 0) continue;
                for (int i = 0; i < n; ++i)
                    for (int j = 0; j < n; ++j)
                        if (col[i] != col[j] && U(rng) < p) D.add_arc(i, j);
                for (int i = 0; i < n; ++i) if (D.in[i] == 0) {
                    vector<int> cands;
                    for (int j = 0; j < n; ++j) if (col[j] != col[i]) cands.push_back(j);
                    D.add_arc(cands[rng() % cands.size()], i);
                }
            }
            if (!D.source_free()) continue;
            int v = rng() % n;
            if (!((A1 >> v) & 1ULL)) swap(A1, A2);
            total++;
            int half = n / 2;

            Mask wit = 0;
            if (!has_t01_sqk(D, v, half, wit)) {
                fail_any_t01++;
                continue;
            }

            Mask K1 = get_out_kernel(D, A1);
            Mask K2 = get_out_kernel(D, A2 & ~D.out_closed(K1));
            Mask Q1 = (K1 & ~D.out_closed(K2)) | K2;
            if (__builtin_popcountll(Q1) > half) {
                large_Q1++;
                Mask comp = ((1ULL << n) - 1) & ~Q1;
                Mask comp_v = comp | (1ULL << v);
                bool in_c = false, in_cv = false;
                for (Mask sub = comp; sub > 0; sub = (sub - 1) & comp) {
                    if (__builtin_popcountll(sub) <= half && D.is_t01_qk(sub, v)) { in_c = true; break; }
                }
                for (Mask sub = comp_v; sub > 0; sub = (sub - 1) & comp_v) {
                    if (__builtin_popcountll(sub) <= half && D.is_t01_qk(sub, v)) { in_cv = true; break; }
                }
                if (in_c) has_in_comp++;
                if (in_cv) has_in_comp_v++;
            }
        }
    }
    cout << "=== Deep 2-KP Probe ===\n";
    cout << "total: " << total << " | fail_any_t01: " << fail_any_t01 << "\n";
    cout << "large_Q1: " << large_Q1 << " | exact_T01_in_V\\Q1: " << has_in_comp
         << " | exact_T01_in_(V\\Q1)Uv: " << has_in_comp_v << "\n";
}

void gen_cograph_rec(Digraph& D, int l, int r, double p_digon, mt19937_64& rng) {
    int len = r - l;
    if (len <= 1) return;
    int op = rng() % 2;
    int split = l + 1 + (rng() % (len - 1));
    gen_cograph_rec(D, l, split, p_digon, rng);
    gen_cograph_rec(D, split, r, p_digon, rng);
    if (op == 1) {
        uniform_real_distribution<double> U(0.0, 1.0);
        for (int i = l; i < split; ++i) {
            for (int j = split; j < r; ++j) {
                double x = U(rng);
                if (x < p_digon) { D.add_arc(i, j); D.add_arc(j, i); }
                else if (x < p_digon + (1.0 - p_digon) * 0.5) D.add_arc(i, j);
                else D.add_arc(j, i);
            }
        }
    }
}

Mask get_t01_qk_sub(const Digraph& D, Mask sub, int v) {
    Mask nv = ((1ULL << v) | D.out[v]) & sub;
    Mask R = sub & ~nv;
    if (R == 0) return (1ULL << v);
    int r0 = __builtin_ctzll(R);
    Mask QR = get_t01_qk_sub(D, R, r0);
    if (D.in[v] & QR) return QR;
    return QR | (1ULL << v);
}

void test_cograph_src_and_R(mt19937_64& rng) {
    int cases_R = 0, S_has_t01_hitting_R = 0, S_has_t01_not_hitting_R = 0, S_no_t01 = 0;
    int cases_srcL_big = 0, srcL_big_S_has_t01 = 0;
    int cases_vS_QS_fail = 0, vS_QS_fail_L_src_big = 0;

    for (int m = 5; m <= 12; ++m) {
        int half = m / 2;
        for (int trial = 0; trial < 5000; ++trial) {
            int szL = half + 1 + (rng() % (m - half - 1));
            Digraph D(m);
            double pd = (trial % 3 == 0) ? 0.0 : 0.25;
            int splitL = 1 + (rng() % (szL - 1));
            gen_cograph_rec(D, 0, splitL, pd, rng);
            gen_cograph_rec(D, splitL, szL, pd, rng);
            gen_cograph_rec(D, szL, m, pd, rng);
            uniform_real_distribution<double> U(0.0, 1.0);
            double p_LtoS = (trial % 4 == 0) ? 0.2 : ((trial % 4 == 1) ? 0.8 : 0.5);
            for (int i = 0; i < szL; ++i) {
                for (int j = szL; j < m; ++j) {
                    double x = U(rng);
                    if (x < pd) { D.add_arc(i, j); D.add_arc(j, i); }
                    else if (x < pd + (1.0 - pd) * p_LtoS) D.add_arc(i, j);
                    else D.add_arc(j, i);
                }
            }
            if (!D.source_free()) continue;
            Mask L = (1ULL << szL) - 1;
            Mask S = ((1ULL << m) - 1) ^ L;

            Mask srcL = 0;
            for (int i = 0; i < szL; ++i) if ((D.in[i] & L) == 0) srcL |= (1ULL << i);

            int v = rng() % m;
            if (v < szL) {
                if (__builtin_popcountll(srcL) > half) {
                    cases_srcL_big++;
                    bool okS = false;
                    for (Mask sub = S; sub > 0; sub = (sub - 1) & S) {
                        if (D.is_t01_qk(sub, v)) { okS = true; break; }
                    }
                    if (okS) srcL_big_S_has_t01++;
                }
                Mask QL = get_t01_qk_sub(D, L, v);
                Mask R = S & ~D.reach2(QL);
                if (R != 0) {
                    cases_R++;
                    bool hitR = false, anyS = false;
                    for (Mask sub = S; sub > 0; sub = (sub - 1) & S) {
                        if (D.is_t01_qk(sub, v)) {
                            anyS = true;
                            if (sub & R) { hitR = true; break; }
                        }
                    }
                    if (hitR) S_has_t01_hitting_R++;
                    else if (anyS) S_has_t01_not_hitting_R++;
                    else S_no_t01++;
                }
            } else {
                Mask QS = get_t01_qk_sub(D, S, v);
                Mask W = L & ~D.reach2(QS);
                if (W != 0) {
                    cases_vS_QS_fail++;
                    if (__builtin_popcountll(srcL) > half) vS_QS_fail_L_src_big++;
                }
            }
        }
    }
    cout << "\n=== Deep Cograph Join Probe ===\n";
    cout << "cases_R (v in L, R!=0): " << cases_R
         << " | S_t01_hitR: " << S_has_t01_hitting_R
         << " | S_t01_nohitR: " << S_has_t01_not_hitting_R
         << " | S_no_t01: " << S_no_t01 << "\n";
    cout << "cases_srcL_big (v in L, |Src(L)|>half): " << cases_srcL_big
         << " | S_has_t01: " << srcL_big_S_has_t01 << "\n";
    cout << "cases_vS_QS_fail: " << cases_vS_QS_fail
         << " | of_those_|Src(L)|>half: " << vS_QS_fail_L_src_big << "\n";
}

void check_m3_t0only() {
    int sf = 0, t0only = 0;
    for (int mask = 0; mask < 64; ++mask) {
        Digraph D(3);
        int idx = 0;
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j)
                if (i != j) {
                    if ((mask >> idx) & 1) D.add_arc(i, j);
                    idx++;
                }
        if (!D.source_free()) continue;
        sf++;
        bool has_non0 = false;
        for (int u = 1; u < 3; ++u) if (D.is_qk(1ULL << u)) has_non0 = true;
        if (!has_non0) t0only++;
    }
    cout << "\n=== m=3 Exhaustive Type-0-only Check ===\n";
    cout << "m=3 source-free: " << sf << " | Type-0-only at v=0: " << t0only << "\n";
}

int main() {
    mt19937_64 rng(12345);
    test_2kp_deep(rng);
    test_cograph_src_and_R(rng);
    check_m3_t0only();
    return 0;
}
