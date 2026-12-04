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
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    Mask Nplus(Mask S) const {
        Mask res = 0;
        Mask x = S;
        while (x) {
            int u = __builtin_ctzll(x);
            x &= x - 1;
            res |= out[u];
        }
        return res;
    }
    Mask Nplus_closed(Mask S) const { return S | Nplus(S); }
    bool is_indep(Mask S) const {
        return (Nplus(S) & S) == 0;
    }
    bool is_qk(Mask Q) const {
        if (!is_indep(Q)) return false;
        Mask r1 = Nplus_closed(Q);
        Mask r2 = Nplus_closed(r1);
        Mask all = (n == 64 ? ~0ULL : ((1ULL << n) - 1));
        return r2 == all;
    }
    bool is_acyclic(Mask S) const {
        Mask rem = S;
        while (rem) {
            Mask srcs = 0;
            Mask x = rem;
            while (x) {
                int u = __builtin_ctzll(x);
                x &= x - 1;
                if ((in[u] & rem) == 0) srcs |= (1ULL << u);
            }
            if (!srcs) return false;
            rem &= ~srcs;
        }
        return true;
    }
    Mask dag_out_kernel(Mask S) const {
        Mask K = 0;
        Mask rem = S;
        while (rem) {
            Mask srcs = 0;
            Mask x = rem;
            while (x) {
                int u = __builtin_ctzll(x);
                x &= x - 1;
                if ((in[u] & rem) == 0) srcs |= (1ULL << u);
            }
            assert(srcs != 0);
            K |= srcs;
            rem &= ~(srcs | Nplus(srcs));
        }
        return K;
    }
};

Mask stage3_qk(const Digraph& D, Mask A1, Mask A2, Mask A3) {
    Mask K1 = D.dag_out_kernel(A1);
    Mask K2 = D.dag_out_kernel(A2 & ~D.Nplus(K1));
    Mask K3 = D.dag_out_kernel(A3 & ~D.Nplus(K1 | K2));
    Mask Q3 = K3;
    Mask Q2 = K2 & ~D.Nplus(Q3);
    Mask Q1 = K1 & ~D.Nplus(Q2 | Q3);
    return Q1 | Q2 | Q3;
}

Mask stage2_qk(const Digraph& D, Mask B1, Mask B2) {
    Mask K1 = D.dag_out_kernel(B1);
    Mask K2 = D.dag_out_kernel(B2 & ~D.Nplus(K1));
    Mask Q2 = K2;
    Mask Q1 = K1 & ~D.Nplus(Q2);
    return Q1 | Q2;
}

pair<Mask, Mask> two_okp_disj_pair(const Digraph& D, Mask B1, Mask B2) {
    Mask B = B1 | B2;
    if (B == 0) return {0, 0};
    Mask tA1 = B1 | (B2 & ~D.Nplus(B1));
    Mask tA2 = B2 & D.Nplus(B1);
    Mask K2 = D.dag_out_kernel(tA2);
    Mask U = tA1 & ~D.Nplus(K2);
    Mask KU = D.dag_out_kernel(U);
    Mask K2p = K2 & ~D.Nplus(KU);
    Mask Q1 = KU | K2p;

    Mask B1p = tA1 & ~KU;
    Mask Y = tA2 & ~D.Nplus(B1p);
    Mask KY = D.dag_out_kernel(Y);
    Mask KB1p = D.dag_out_kernel(B1p & ~D.Nplus(KY));
    Mask Q2 = KB1p | KY;
    return {Q1, Q2};
}

array<Mask, 3> cascade_shift(const Digraph& D, Mask A1, Mask A2, Mask A3) {
    Mask t1 = A1 | (A2 & ~D.Nplus(A1));
    Mask t2 = A2 & D.Nplus(A1);
    Mask h1 = t1 | (A3 & ~D.Nplus(t1));
    Mask t3 = A3 & D.Nplus(t1);
    Mask h2 = t2 | (t3 & ~D.Nplus(t2));
    Mask h3 = t3 & D.Nplus(t2);
    return {h1, h2, h3};
}

struct Simplex {
    static double solve_min_max(const vector<vector<double>>& M) {
        int n = (int)M.size();
        int m = (int)M[0].size();
        for (int j = 0; j < m; ++j) {
            bool all0 = true;
            for (int i = 0; i < n; ++i) if (M[i][j] > 1e-12) { all0 = false; break; }
            if (all0) return 0.0;
        }
        int cols = m + n;
        vector<vector<double>> T(n + 1, vector<double>(cols + 1, 0.0));
        for (int i = 0; i < n; ++i) {
            for (int j = 0; j < m; ++j) T[i][j] = M[i][j];
            T[i][m + i] = 1.0;
            T[i][cols] = 1.0;
        }
        for (int j = 0; j < m; ++j) T[n][j] = -1.0;

        for (int iter = 0; iter < 5000; ++iter) {
            int piv_c = -1;
            double best = -1e-11;
            for (int j = 0; j < cols; ++j) {
                if (T[n][j] < best) { best = T[n][j]; piv_c = j; }
            }
            if (piv_c == -1) break;
            int piv_r = -1;
            double min_ratio = 1e100;
            for (int i = 0; i < n; ++i) {
                if (T[i][piv_c] > 1e-11) {
                    double ratio = T[i][cols] / T[i][piv_c];
                    if (ratio < min_ratio - 1e-12) {
                        min_ratio = ratio;
                        piv_r = i;
                    }
                }
            }
            if (piv_r == -1) return 0.0;
            double p = T[piv_r][piv_c];
            for (int j = 0; j <= cols; ++j) T[piv_r][j] /= p;
            for (int i = 0; i <= n; ++i) {
                if (i == piv_r) continue;
                double f = T[i][piv_c];
                if (fabs(f) < 1e-14) continue;
                for (int j = 0; j <= cols; ++j) T[i][j] -= f * T[piv_r][j];
            }
        }
        double opt = T[n][cols];
        return (opt > 1e-12) ? (1.0 / opt) : 1e9;
    }

    static double solve_max_min(const vector<vector<double>>& C) {
        int n = (int)C.size();
        int m = (int)C[0].size();
        vector<vector<double>> M(n, vector<double>(m));
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < m; ++j)
                M[i][j] = 1.0 - C[i][j];
        return 1.0 - solve_min_max(M);
    }
};

double eval_fsqk(int n, const vector<Mask>& F) {
    int m = (int)F.size();
    vector<vector<double>> M(n, vector<double>(m, 0.0));
    for (int j = 0; j < m; ++j)
        for (int i = 0; i < n; ++i)
            if ((F[j] >> i) & 1ULL) M[i][j] = 1.0;
    return Simplex::solve_min_max(M);
}

double eval_wlqk(const Digraph& D, const vector<Mask>& F) {
    int n = D.n, m = (int)F.size();
    vector<vector<double>> C(n, vector<double>(m, 0.0));
    for (int j = 0; j < m; ++j) {
        Mask cov = D.Nplus_closed(F[j]);
        for (int i = 0; i < n; ++i)
            if ((cov >> i) & 1ULL) C[i][j] = 1.0;
    }
    return Simplex::solve_max_min(C);
}

pair<Digraph, array<Mask, 3>> build_P7(bool plus) {
    int n = plus ? 14 : 7;
    Digraph D(n);
    for (int i = 0; i < 7; ++i) {
        for (int d : {1, 2, 4}) {
            D.add_arc(i, (i + d) % 7);
        }
    }
    if (plus) {
        for (int i = 0; i < 7; ++i) D.add_arc(i, 7 + i);
    }
    Mask A1 = (1ULL<<0)|(1ULL<<1)|(1ULL<<2);
    Mask A2 = (1ULL<<3)|(1ULL<<4)|(1ULL<<5);
    Mask A3 = (1ULL<<6);
    if (plus) {
        A1 |= (1ULL<<7)|(1ULL<<8)|(1ULL<<9);
        A2 |= (1ULL<<10)|(1ULL<<11)|(1ULL<<12);
        A3 |= (1ULL<<13);
    }
    assert(D.is_acyclic(A1) && D.is_acyclic(A2) && D.is_acyclic(A3));
    return {D, {A1, A2, A3}};
}

pair<Digraph, array<Mask, 3>> gen_random_3acyclic(int n, bool allow_digons, double p_intra, double p_inter, mt19937_64& rng) {
    uniform_real_distribution<double> U(0.0, 1.0);
    while (true) {
        Digraph D(n);
        vector<int> part(n);
        for (int i = 0; i < n; ++i) part[i] = i % 3;
        shuffle(part.begin(), part.end(), rng);
        array<Mask, 3> A = {0, 0, 0};
        for (int i = 0; i < n; ++i) A[part[i]] |= (1ULL << i);
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                if (part[i] == part[j]) {
                    if (U(rng) < p_intra) D.add_arc(i, j);
                } else {
                    if (allow_digons) {
                        if (U(rng) < p_inter) D.add_arc(i, j);
                        if (U(rng) < p_inter) D.add_arc(j, i);
                    } else {
                        double r = U(rng);
                        if (r < p_inter * 0.5) D.add_arc(i, j);
                        else if (r < p_inter) D.add_arc(j, i);
                    }
                }
            }
        }
        if (D.is_source_free()) return {D, A};
    }
}

vector<Mask> get_6perm_qks(const Digraph& D, const array<Mask, 3>& A, bool do_shift) {
    vector<Mask> F;
    int p[3] = {0, 1, 2};
    do {
        array<Mask, 3> B = {A[p[0]], A[p[1]], A[p[2]]};
        if (do_shift) B = cascade_shift(D, B[0], B[1], B[2]);
        Mask Q = stage3_qk(D, B[0], B[1], B[2]);
        assert(D.is_qk(Q));
        F.push_back(Q);
    } while (next_permutation(p, p + 3));
    sort(F.begin(), F.end());
    F.erase(unique(F.begin(), F.end()), F.end());
    return F;
}

vector<Mask> get_kernel_2okp_qks(const Digraph& D, const array<Mask, 3>& A, bool do_shift) {
    vector<Mask> F;
    int p[3] = {0, 1, 2};
    do {
        array<Mask, 3> B = {A[p[0]], A[p[1]], A[p[2]]};
        if (do_shift) B = cascade_shift(D, B[0], B[1], B[2]);
        Mask K = D.dag_out_kernel(B[0]);
        Mask R = (B[1] | B[2]) & ~D.Nplus_closed(K);
        Mask R1 = B[1] & R, R2 = B[2] & R;
        bool r_sf = true;
        Mask x = R;
        while (x) {
            int u = __builtin_ctzll(x);
            x &= x - 1;
            if ((D.in[u] & R) == 0) { r_sf = false; break; }
        }
        auto lift = [&](Mask QR) {
            Mask Q = (K & ~D.Nplus(QR)) | QR;
            if (!D.is_qk(Q)) {
                cerr << "Non-QK in lift! n=" << D.n << " K=" << K << " R=" << R << " QR=" << QR << " Q=" << Q << " r_sf=" << r_sf << "\n";
                return;
            }
            F.push_back(Q);
        };
        if (r_sf) {
            auto [Q1, Q2] = two_okp_disj_pair(D, R1, R2);
            lift(Q1);
            lift(Q2);
        } else {
            lift(stage2_qk(D, R1, R2));
            lift(stage2_qk(D, R2, R1));
            Mask t1 = R1 | (R2 & ~D.Nplus(R1));
            Mask t2 = R2 & D.Nplus(R1);
            lift(stage2_qk(D, t1, t2));
            lift(stage2_qk(D, t2, t1));
        }
    } while (next_permutation(p, p + 3));
    sort(F.begin(), F.end());
    F.erase(unique(F.begin(), F.end()), F.end());
    return F;
}

int main() {
    cout << fixed << setprecision(5);
    for (bool plus : {false, true}) {
        auto [D, A] = build_P7(plus);
        auto F_raw = get_6perm_qks(D, A, false);
        auto F_sh = get_6perm_qks(D, A, true);
        auto F_k2_raw = get_kernel_2okp_qks(D, A, false);
        auto F_k2_sh = get_kernel_2okp_qks(D, A, true);
        auto min_sz = [](const vector<Mask>& F) {
            int best = 1e9;
            for (Mask Q : F) best = min(best, __builtin_popcountll(Q));
            return best;
        };
        cout << (plus ? "P7+ (n=14)" : "P7 (n=7)") << ":\n";
        cout << "  6perm_raw: |F|=" << F_raw.size() << " min|Q|=" << min_sz(F_raw)
             << " FSQK=" << eval_fsqk(D.n, F_raw) << " WLQK=" << eval_wlqk(D, F_raw) << "\n";
        cout << "  6perm_sh : |F|=" << F_sh.size() << " min|Q|=" << min_sz(F_sh)
             << " FSQK=" << eval_fsqk(D.n, F_sh) << " WLQK=" << eval_wlqk(D, F_sh) << "\n";
        cout << "  k2okp_raw: |F|=" << F_k2_raw.size() << " min|Q|=" << min_sz(F_k2_raw)
             << " FSQK=" << eval_fsqk(D.n, F_k2_raw) << " WLQK=" << eval_wlqk(D, F_k2_raw) << "\n";
        cout << "  k2okp_sh : |F|=" << F_k2_sh.size() << " min|Q|=" << min_sz(F_k2_sh)
             << " FSQK=" << eval_fsqk(D.n, F_k2_sh) << " WLQK=" << eval_wlqk(D, F_k2_sh) << "\n";
    }

    mt19937_64 rng(20261204ULL);
    int total = 0;
    int ce_raw_sqk = 0, ce_raw_fsqk = 0, ce_raw_wlqk = 0;
    int ce_sh_sqk = 0, ce_sh_fsqk = 0, ce_sh_wlqk = 0;
    int ce_k2sh_sqk = 0, ce_k2sh_fsqk = 0, ce_k2sh_wlqk = 0;
    int comp_invalid = 0;

    double max_raw_ratio = 0, max_raw_fsqk = 0, min_raw_wlqk = 1.0;
    double max_sh_ratio = 0, max_sh_fsqk = 0, min_sh_wlqk = 1.0;
    double max_k2sh_ratio = 0, max_k2sh_fsqk = 0, min_k2sh_wlqk = 1.0;

    for (int trial = 0; trial < 4000; ++trial) {
        int n = 6 + (trial % 13);
        bool digons = (trial % 2 == 1);
        double p_intra = 0.1 + 0.7 * ((trial / 2) % 5) / 4.0;
        double p_inter = 0.15 + 0.65 * ((trial / 10) % 5) / 4.0;
        auto [D, A] = gen_random_3acyclic(n, digons, p_intra, p_inter, rng);
        total++;

        auto F_raw = get_6perm_qks(D, A, false);
        auto F_sh = get_6perm_qks(D, A, true);
        auto F_k2sh = get_kernel_2okp_qks(D, A, true);

        {
            Mask Q = F_raw[0];
            Mask Qcomp = stage3_qk(D, A[0] & ~Q, A[1] & ~Q, A[2] & ~Q);
            if (!D.is_qk(Qcomp)) comp_invalid++;
        }

        auto check_fam = [&](const vector<Mask>& F, int& c_sqk, int& c_fsqk, int& c_wlqk,
                             double& mx_r, double& mx_f, double& mn_w) {
            int best_sz = n;
            for (Mask Q : F) best_sz = min(best_sz, __builtin_popcountll(Q));
            if (best_sz > n / 2) c_sqk++;
            mx_r = max(mx_r, (double)best_sz / n);
            double f = eval_fsqk(n, F);
            double w = eval_wlqk(D, F);
            if (f > 0.5 + 1e-7) c_fsqk++;
            if (w < 0.5 - 1e-7) c_wlqk++;
            mx_f = max(mx_f, f);
            mn_w = min(mn_w, w);
        };

        check_fam(F_raw, ce_raw_sqk, ce_raw_fsqk, ce_raw_wlqk, max_raw_ratio, max_raw_fsqk, min_raw_wlqk);
        check_fam(F_sh, ce_sh_sqk, ce_sh_fsqk, ce_sh_wlqk, max_sh_ratio, max_sh_fsqk, min_sh_wlqk);
        check_fam(F_k2sh, ce_k2sh_sqk, ce_k2sh_fsqk, ce_k2sh_wlqk, max_k2sh_ratio, max_k2sh_fsqk, min_k2sh_wlqk);
    }

    cout << "\nRandom 3-acyclic sweep (" << total << " trials, n=6..18, ori+digons):\n";
    cout << "  Complement-Stage QK invalid: " << comp_invalid << " / " << total << "\n";
    cout << "  6perm_raw : SQK_CE=" << ce_raw_sqk << " (max|Q|/n=" << max_raw_ratio
         << ") FSQK_CE=" << ce_raw_fsqk << " (max=" << max_raw_fsqk
         << ") WLQK_CE=" << ce_raw_wlqk << " (min=" << min_raw_wlqk << ")\n";
    cout << "  6perm_sh  : SQK_CE=" << ce_sh_sqk << " (max|Q|/n=" << max_sh_ratio
         << ") FSQK_CE=" << ce_sh_fsqk << " (max=" << max_sh_fsqk
         << ") WLQK_CE=" << ce_sh_wlqk << " (min=" << min_sh_wlqk << ")\n";
    cout << "  k2okp_sh  : SQK_CE=" << ce_k2sh_sqk << " (max|Q|/n=" << max_k2sh_ratio
         << ") FSQK_CE=" << ce_k2sh_fsqk << " (max=" << max_k2sh_fsqk
         << ") WLQK_CE=" << ce_k2sh_wlqk << " (min=" << min_k2sh_wlqk << ")\n";
    return 0;
}
