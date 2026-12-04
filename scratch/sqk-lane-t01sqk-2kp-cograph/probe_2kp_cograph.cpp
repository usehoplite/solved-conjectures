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

Mask get_t01_qk_sub(const Digraph& D, Mask sub, int v) {
    Mask nv = ((1ULL << v) | D.out[v]) & sub;
    Mask R = sub & ~nv;
    if (R == 0) return (1ULL << v);
    int r0 = __builtin_ctzll(R);
    Mask QR = get_t01_qk_sub(D, R, r0);
    if (D.in[v] & QR) return QR;
    return QR | (1ULL << v);
}

bool has_t01_qk_in_sub(const Digraph& D, Mask sub, int v, int limit) {
    vector<int> verts;
    for (int i = 0; i < D.n; ++i) if ((sub >> i) & 1ULL) verts.push_back(i);
    int k = verts.size();
    bool found = false;
    function<void(int, Mask, int)> dfs = [&](int idx, Mask cur, int sz) {
        if (found) return;
        if (cur && D.is_t01_qk(cur, v)) { found = true; return; }
        if (sz == limit || idx == k) return;
        for (int i = idx; i < k && !found; ++i) {
            int u = verts[i];
            if ((D.out[u] & cur) == 0 && (D.in[u] & cur) == 0) {
                dfs(i + 1, cur | (1ULL << u), sz + 1);
            }
        }
    };
    dfs(0, 0, 0);
    return found;
}

void test_2kp(mt19937_64& rng) {
    int total = 0;
    int fail_C1 = 0, fail_C2 = 0, fail_C3 = 0, fail_C123 = 0;
    int total_large_Q1 = 0;
    int pass_comp_qk = 0, pass_comp_t01 = 0, pass_comp_v_t01 = 0;

    for (int n = 5; n <= 12; ++n) {
        for (int trial = 0; trial < 3000; ++trial) {
            int mode = trial % 2;
            double p = 0.20 + 0.60 * ((trial / 2) % 5) / 4.0;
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

            vector<int> vlist;
            for (int i = 0; i < n; ++i) if ((A1 >> i) & 1ULL) vlist.push_back(i);
            int v = vlist[rng() % vlist.size()];
            total++;
            int half = n / 2;

            Mask K1_p = get_out_kernel(D, A1 & ~((1ULL << v) | D.out[v]));
            Mask K1 = K1_p;
            if ((D.in[v] & K1_p) == 0) K1 |= (1ULL << v);
            Mask K2 = get_out_kernel(D, A2 & ~D.out_closed(K1));
            Mask Q1 = (K1 & ~D.out_closed(K2)) | K2;
            bool ok1 = D.is_t01_qk(Q1, v) && __builtin_popcountll(Q1) <= half;

            Mask L2 = get_out_kernel(D, A2);
            Mask L1 = get_out_kernel(D, A1 & ~D.out_closed(L2));
            Mask Q2 = (L2 & ~D.out_closed(L1)) | L1;
            bool ok2 = D.is_t01_qk(Q2, v) && __builtin_popcountll(Q2) <= half;

            Mask Q3 = get_out_kernel(D, K1 | L2);
            bool ok3 = D.is_t01_qk(Q3, v) && __builtin_popcountll(Q3) <= half;

            if (!ok1) fail_C1++;
            if (!ok2) fail_C2++;
            if (!ok3) fail_C3++;
            if (!ok1 && !ok2 && !ok3) fail_C123++;

            if (__builtin_popcountll(Q1) > half) {
                total_large_Q1++;
                Mask comp = ((1ULL << n) - 1) & ~Q1;
                Mask M1 = get_out_kernel(D, A1 & comp);
                Mask M2 = get_out_kernel(D, (A2 & comp) & ~D.out_closed(M1));
                Mask Qc = (M1 & ~D.out_closed(M2)) | M2;
                if (D.is_qk(Qc)) pass_comp_qk++;
                if (D.is_t01_qk(Qc, v) && __builtin_popcountll(Qc) <= half) pass_comp_t01++;

                Mask comp_v = comp | (1ULL << v);
                Mask M1v = get_out_kernel(D, A1 & comp_v);
                Mask M2v = get_out_kernel(D, (A2 & comp_v) & ~D.out_closed(M1v));
                Mask Qcv = (M1v & ~D.out_closed(M2v)) | M2v;
                if (D.is_t01_qk(Qcv, v) && __builtin_popcountll(Qcv) <= half) pass_comp_v_t01++;
            }
        }
    }
    cout << "=== 2-KP T01-SQK Probe ===\n";
    cout << "tested: " << total << "\n";
    cout << "fail_C1 (K1_v->K2): " << fail_C1 << "\n";
    cout << "fail_C2 (L2->L1): " << fail_C2 << "\n";
    cout << "fail_C3 (ok(K1 U L2)): " << fail_C3 << "\n";
    cout << "fail_C123: " << fail_C123 << "\n";
    cout << "total_large_Q1: " << total_large_Q1
         << " | comp_qk: " << pass_comp_qk
         << " | comp_t01: " << pass_comp_t01
         << " | comp_v_t01: " << pass_comp_v_t01 << "\n";
}

void gen_cograph_rec(Digraph& D, int l, int r, int force_op, double p_digon, mt19937_64& rng) {
    int len = r - l;
    if (len <= 1) return;
    int op = (force_op >= 0) ? force_op : (rng() % 2);
    int split = l + 1 + (rng() % (len - 1));
    gen_cograph_rec(D, l, split, -1, p_digon, rng);
    gen_cograph_rec(D, split, r, -1, p_digon, rng);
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

void test_cograph_join(mt19937_64& rng) {
    int tested = 0;
    int v_in_S = 0, v_in_S_QS_ok = 0, v_in_S_in_L_ok = 0;
    int v_in_L = 0, v_in_L_in_S_ok = 0, v_in_L_in_L_ok = 0;
    int v_in_L_both_fail = 0, v_in_S_both_fail = 0;
    int v_in_L_L_has_src = 0, v_in_L_L_sf_R_nonempty = 0, v_in_L_L_sf_R_nonempty_S_has_t01 = 0;

    for (int m = 5; m <= 12; ++m) {
        for (int trial = 0; trial < 3000; ++trial) {
            int half = m / 2;
            int szL = half + 1 + (rng() % (m - half - 1));
            Digraph D(m);
            double pd = (trial % 3 == 0) ? 0.0 : 0.2;
            gen_cograph_rec(D, 0, szL, -1, pd, rng);
            gen_cograph_rec(D, szL, m, -1, pd, rng);
            uniform_real_distribution<double> U(0.0, 1.0);
            for (int i = 0; i < szL; ++i) {
                for (int j = szL; j < m; ++j) {
                    double x = U(rng);
                    if (x < pd) { D.add_arc(i, j); D.add_arc(j, i); }
                    else if (x < pd + (1.0 - pd) * 0.5) D.add_arc(i, j);
                    else D.add_arc(j, i);
                }
            }
            if (!D.source_free()) continue;
            Mask L = (1ULL << szL) - 1;
            Mask S = ((1ULL << m) - 1) ^ L;
            int v = rng() % m;
            tested++;
            if (v >= szL) {
                v_in_S++;
                Mask QS = get_t01_qk_sub(D, S, v);
                bool okS = D.is_t01_qk(QS, v);
                if (okS) v_in_S_QS_ok++;
                else {
                    bool okL = has_t01_qk_in_sub(D, L, v, half);
                    bool okS_any = has_t01_qk_in_sub(D, S, v, half);
                    if (okL) v_in_S_in_L_ok++;
                    if (!okL && !okS_any) v_in_S_both_fail++;
                }
            } else {
                v_in_L++;
                bool okS = has_t01_qk_in_sub(D, S, v, half);
                bool okL = has_t01_qk_in_sub(D, L, v, half);
                if (okS) v_in_L_in_S_ok++;
                if (okL) v_in_L_in_L_ok++;
                if (!okS && !okL) v_in_L_both_fail++;

                bool L_sf = true;
                for (int i = 0; i < szL; ++i) if ((D.in[i] & L) == 0) L_sf = false;
                if (!L_sf) v_in_L_L_has_src++;
                else {
                    Mask QL = get_t01_qk_sub(D, L, v);
                    if (!D.is_t01_qk(QL, v)) {
                        v_in_L_L_sf_R_nonempty++;
                        if (okS) v_in_L_L_sf_R_nonempty_S_has_t01++;
                    }
                }
            }
        }
    }
    cout << "\n=== Cograph Join (|L| > floor(m/2)) Probe ===\n";
    cout << "tested: " << tested << "\n";
    cout << "v_in_S: " << v_in_S << " | QS_ok: " << v_in_S_QS_ok
         << " | else_in_L_ok: " << v_in_S_in_L_ok << " | both_fail: " << v_in_S_both_fail << "\n";
    cout << "v_in_L: " << v_in_L << " | in_S_ok: " << v_in_L_in_S_ok
         << " | in_L_ok: " << v_in_L_in_L_ok << " | both_fail: " << v_in_L_both_fail << "\n";
    cout << "  L_has_src: " << v_in_L_L_has_src
         << " | L_sf_R_nonempty: " << v_in_L_L_sf_R_nonempty
         << " | of_those_S_has_t01: " << v_in_L_L_sf_R_nonempty_S_has_t01 << "\n";
}

int main() {
    mt19937_64 rng(42);
    test_2kp(rng);
    test_cograph_join(rng);
    return 0;
}
