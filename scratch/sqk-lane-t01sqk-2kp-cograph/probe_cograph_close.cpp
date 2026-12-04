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
    Mask reach2(Mask S) const { return out_closed(out_closed(S)); }
    bool is_qk(Mask S) const { return is_indep(S) && reach2(S) == ((1ULL << n) - 1); }
    bool is_t01_qk(Mask S, int v) const { return is_qk(S) && ((out_closed(S) >> v) & 1ULL); }
    bool is_qk_sub(Mask S, Mask sub) const {
        if ((S & ~sub) != 0) return false;
        if (!is_indep(S)) return false;
        Mask r1 = S;
        Mask tmp = S;
        while (tmp) { int u = __builtin_ctzll(tmp); tmp &= tmp - 1; r1 |= (out[u] & sub); }
        Mask r2 = r1;
        tmp = r1;
        while (tmp) { int u = __builtin_ctzll(tmp); tmp &= tmp - 1; r2 |= (out[u] & sub); }
        return r2 == sub;
    }
};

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

bool sub_has_qk_leq(const Digraph& D, Mask sub, int limit) {
    vector<int> verts;
    for (int i = 0; i < D.n; ++i) if ((sub >> i) & 1ULL) verts.push_back(i);
    int k = verts.size();
    bool found = false;
    function<void(int, Mask, int)> dfs = [&](int idx, Mask cur, int sz) {
        if (found) return;
        if (cur && D.is_qk_sub(cur, sub)) { found = true; return; }
        if (sz == limit || idx == k) return;
        for (int i = idx; i < k && !found; ++i) {
            int u = verts[i];
            if ((D.out[u] & cur) == 0 && (D.in[u] & cur) == 0)
                dfs(i + 1, cur | (1ULL << u), sz + 1);
        }
    };
    dfs(0, 0, 0);
    return found;
}

int main() {
    mt19937_64 rng(314159);
    int vS_total = 0, vS_Wstar_nonempty = 0, vS_Wstar_big = 0, vS_Wstar_no_small_qk = 0;
    int vL_total = 0, vL_Sv_nonempty = 0, vL_Q1_fail = 0, vL_Q1_fail_W_has_src = 0;
    int vL_Q1_fail_W_small_qk_plus_v = 0;

    for (int m = 5; m <= 12; ++m) {
        int half = m / 2;
        for (int trial = 0; trial < 8000; ++trial) {
            int szL = half + 1 + (rng() % (m - half - 1));
            Digraph D(m);
            double pd = (trial % 3 == 0) ? 0.0 : 0.2;
            // Force L to be a disjoint union (or independent set when trial%5==0!)
            if (trial % 5 == 0) {
                // L is an independent set (ALL vertices of L are sources of H[L]!)
            } else {
                int splitL = 1 + (rng() % (szL - 1));
                gen_cograph_rec(D, 0, splitL, pd, rng);
                gen_cograph_rec(D, splitL, szL, pd, rng);
            }
            gen_cograph_rec(D, szL, m, pd, rng);
            uniform_real_distribution<double> U(0.0, 1.0);
            double p_LtoS = (trial % 4 == 0) ? 0.15 : ((trial % 4 == 1) ? 0.85 : 0.5);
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
            int v = rng() % m;
            if (v >= szL) {
                vS_total++;
                Mask QS = get_t01_qk_sub(D, S, v);
                if (!D.is_t01_qk(QS, v)) {
                    Mask NpQS = QS;
                    Mask tmp = QS;
                    while (tmp) { int u = __builtin_ctzll(tmp); tmp &= tmp - 1; NpQS |= (D.out[u] & S); }
                    Mask Wstar = L & ~D.out_closed(NpQS);
                    assert(Wstar != 0);
                    vS_Wstar_nonempty++;
                    if (__builtin_popcountll(Wstar) > half) {
                        vS_Wstar_big++;
                        if (!sub_has_qk_leq(D, Wstar, half)) {
                            vS_Wstar_no_small_qk++;
                            if (vS_Wstar_no_small_qk <= 2) {
                                cout << "[v in S: H[W*] has NO QK <= half!] m=" << m
                                     << " |L|=" << szL << " |W*|=" << __builtin_popcountll(Wstar)
                                     << " v=" << v << "\n";
                            }
                        }
                    }
                }
            } else {
                vL_total++;
                Mask Sv = D.in[v] & S;
                if (Sv != 0) {
                    vL_Sv_nonempty++;
                    int r0 = __builtin_ctzll(Sv);
                    Mask Q1 = get_t01_qk_sub(D, Sv, r0);
                    if (!D.is_t01_qk(Q1, v)) {
                        vL_Q1_fail++;
                    }
                }
            }
        }
    }
    cout << "=== Cograph Join Subcases ===\n";
    cout << "v in S: total=" << vS_total << " | W*!=0: " << vS_Wstar_nonempty
         << " | |W*|>half: " << vS_Wstar_big
         << " | H[W*] NO QK<=half: " << vS_Wstar_no_small_qk << "\n";
    cout << "v in L: total=" << vL_total << " | Sv!=0: " << vL_Sv_nonempty
         << " | Q1_of_Sv_fail: " << vL_Q1_fail << "\n";
    return 0;
}
