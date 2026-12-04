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
    bool is_indep(Mask S) const { return (Nplus(S) & S) == 0; }
    bool is_qk(Mask Q) const {
        if (!is_indep(Q)) return false;
        Mask r1 = Nplus_closed(Q);
        Mask r2 = Nplus_closed(r1);
        Mask all = (n == 64 ? ~0ULL : ((1ULL << n) - 1));
        return r2 == all;
    }
    Mask dag_out_kernel(Mask S) const {
        Mask K = 0, rem = S;
        while (rem) {
            Mask srcs = 0, x = rem;
            while (x) {
                int u = __builtin_ctzll(x);
                x &= x - 1;
                if ((in[u] & rem) == 0) srcs |= (1ULL << u);
            }
            K |= srcs;
            rem &= ~(srcs | Nplus(srcs));
        }
        return K;
    }
    vector<Mask> all_qks_sub(Mask Vsub, int limit = 5000) const {
        vector<int> verts;
        for (int i = 0; i < n; ++i) if ((Vsub >> i) & 1ULL) verts.push_back(i);
        int m = (int)verts.size();
        vector<Mask> adj(m);
        for (int i = 0; i < m; ++i) adj[i] = (out[verts[i]] | in[verts[i]]) & Vsub;
        vector<Mask> res;
        function<void(int, Mask, Mask)> dfs = [&](int idx, Mask cur, Mask avail) {
            if ((int)res.size() >= limit) return;
            if (idx == m) {
                Mask r1 = (cur | (Nplus(cur) & Vsub));
                Mask r2 = (r1 | (Nplus(r1) & Vsub));
                if (r2 == Vsub) res.push_back(cur);
                return;
            }
            Mask r1 = (cur | avail | (Nplus(cur | avail) & Vsub));
            Mask r2 = (r1 | (Nplus(r1) & Vsub));
            if (r2 != Vsub) return;
            int v = verts[idx];
            if ((avail >> v) & 1ULL) {
                dfs(idx + 1, cur | (1ULL << v), avail & ~((1ULL << v) | adj[idx]));
            }
            dfs(idx + 1, cur, avail & ~(1ULL << v));
        };
        dfs(0, 0, Vsub);
        return res;
    }
};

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
        int n = (int)M.size(), m = (int)M[0].size();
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
                    if (ratio < min_ratio - 1e-12) { min_ratio = ratio; piv_r = i; }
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
        int n = (int)C.size(), m = (int)C[0].size();
        vector<vector<double>> M(n, vector<double>(m));
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < m; ++j) M[i][j] = 1.0 - C[i][j];
        return 1.0 - solve_min_max(M);
    }
};

double eval_fsqk(int n, const vector<Mask>& F) {
    if (F.empty()) return 1.0;
    int m = (int)F.size();
    vector<vector<double>> M(n, vector<double>(m, 0.0));
    for (int j = 0; j < m; ++j)
        for (int i = 0; i < n; ++i)
            if ((F[j] >> i) & 1ULL) M[i][j] = 1.0;
    return Simplex::solve_min_max(M);
}
double eval_wlqk(const Digraph& D, const vector<Mask>& F) {
    if (F.empty()) return 0.0;
    int n = D.n, m = (int)F.size();
    vector<vector<double>> C(n, vector<double>(m, 0.0));
    for (int j = 0; j < m; ++j) {
        Mask cov = D.Nplus_closed(F[j]);
        for (int i = 0; i < n; ++i)
            if ((cov >> i) & 1ULL) C[i][j] = 1.0;
    }
    return Simplex::solve_max_min(C);
}

// Best-possible full-QK lift from R_k = V \ N+[K_k]
vector<Mask> full_lift_family(const Digraph& D, const array<Mask, 3>& A, bool use_shift) {
    vector<Mask> F;
    int p[3] = {0, 1, 2};
    do {
        array<Mask, 3> B = {A[p[0]], A[p[1]], A[p[2]]};
        if (use_shift) B = cascade_shift(D, B[0], B[1], B[2]);
        Mask K = D.dag_out_kernel(B[0]);
        Mask R = ((1ULL << D.n) - 1) & ~D.Nplus_closed(K);
        auto QRs = D.all_qks_sub(R, 500);
        for (Mask qr : QRs) {
            Mask Q = (K & ~D.Nplus(qr)) | qr;
            assert(D.is_qk(Q));
            F.push_back(Q);
        }
    } while (next_permutation(p, p + 3));
    sort(F.begin(), F.end());
    F.erase(unique(F.begin(), F.end()), F.end());
    return F;
}

int main() {
    cout << fixed << setprecision(5);
    mt19937_64 rng(424242ULL);
    uniform_real_distribution<double> U(0.0, 1.0);

    // 1. Test Cascade-Shifted Out-Kernel Averaging:
    //    min_{perm in S_3} (|OK(hA1)| - |N+(OK(hA1))|) <= 0 ?
    //    And test Full-Lift Family (raw & shifted) for SQK, FSQK, WLQK!
    int total = 0;
    int avg_raw_pos = 0, avg_sh_pos = 0;
    int lift_raw_sqk_ce = 0, lift_raw_fsqk_ce = 0, lift_raw_wlqk_ce = 0;
    int lift_sh_sqk_ce = 0, lift_sh_fsqk_ce = 0, lift_sh_wlqk_ce = 0;
    double max_lift_raw_fsqk = 0, min_lift_raw_wlqk = 1;
    double max_lift_sh_fsqk = 0, min_lift_sh_wlqk = 1;
    int max_avg_sh = -100;

    for (int trial = 0; trial < 3000; ++trial) {
        int n = 6 + (trial % 8); // 6..13
        bool digons = (trial % 2 == 1);
        Digraph D(n);
        vector<int> part(n);
        for (int i = 0; i < n; ++i) part[i] = i % 3;
        array<Mask, 3> A = {0, 0, 0};
        for (int i = 0; i < n; ++i) A[part[i]] |= (1ULL << i);
        double p_in = 0.1 + 0.75 * ((trial / 2) % 4) / 3.0;
        double p_out = 0.15 + 0.7 * ((trial / 8) % 4) / 3.0;
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                if (part[i] == part[j]) {
                    if (U(rng) < p_in) D.add_arc(i, j);
                } else if (digons) {
                    if (U(rng) < p_out) D.add_arc(i, j);
                    if (U(rng) < p_out) D.add_arc(j, i);
                } else {
                    double r = U(rng);
                    if (r < p_out * 0.5) D.add_arc(i, j);
                    else if (r < p_out) D.add_arc(j, i);
                }
            }
        }
        if (!D.is_source_free()) continue;
        total++;

        // Out-kernel averaging
        int best_raw_diff = 100, best_sh_diff = 100;
        for (int k = 0; k < 3; ++k) {
            Mask K = D.dag_out_kernel(A[k]);
            int diff = __builtin_popcountll(K) - __builtin_popcountll(D.Nplus(K));
            best_raw_diff = min(best_raw_diff, diff);
        }
        int p[3] = {0, 1, 2};
        do {
            auto B = cascade_shift(D, A[p[0]], A[p[1]], A[p[2]]);
            Mask K = D.dag_out_kernel(B[0]);
            int diff = __builtin_popcountll(K) - __builtin_popcountll(D.Nplus(K));
            best_sh_diff = min(best_sh_diff, diff);
        } while (next_permutation(p, p + 3));
        if (best_raw_diff > 0) avg_raw_pos++;
        if (best_sh_diff > 0) avg_sh_pos++;
        max_avg_sh = max(max_avg_sh, best_sh_diff);

        if (trial < 800) {
            auto F_raw = full_lift_family(D, A, false);
            auto F_sh = full_lift_family(D, A, true);
            auto chk = [&](const vector<Mask>& F, int& c1, int& c2, int& c3, double& mxf, double& mnw) {
                int b = n;
                for (Mask q : F) b = min(b, __builtin_popcountll(q));
                if (b > n / 2) c1++;
                double f = eval_fsqk(n, F), w = eval_wlqk(D, F);
                if (f > 0.5 + 1e-6) c2++;
                if (w < 0.5 - 1e-6) c3++;
                mxf = max(mxf, f); mnw = min(mnw, w);
            };
            chk(F_raw, lift_raw_sqk_ce, lift_raw_fsqk_ce, lift_raw_wlqk_ce, max_lift_raw_fsqk, min_lift_raw_wlqk);
            chk(F_sh, lift_sh_sqk_ce, lift_sh_fsqk_ce, lift_sh_wlqk_ce, max_lift_sh_fsqk, min_lift_sh_wlqk);
        }
    }

    cout << "Sweep (" << total << " sf 3-acyclic, n=6..13):\n";
    cout << "  Out-kernel avg raw >0: " << avg_raw_pos << " / " << total << "\n";
    cout << "  Out-kernel avg sh  >0: " << avg_sh_pos << " / " << total << " (max best_sh_diff=" << max_avg_sh << ")\n";
    cout << "  Full-Lift raw (800): SQK_CE=" << lift_raw_sqk_ce << " FSQK_CE=" << lift_raw_fsqk_ce
         << " (max=" << max_lift_raw_fsqk << ") WLQK_CE=" << lift_raw_wlqk_ce << " (min=" << min_lift_raw_wlqk << ")\n";
    cout << "  Full-Lift sh  (800): SQK_CE=" << lift_sh_sqk_ce << " FSQK_CE=" << lift_sh_fsqk_ce
         << " (max=" << max_lift_sh_fsqk << ") WLQK_CE=" << lift_sh_wlqk_ce << " (min=" << min_lift_sh_wlqk << ")\n";
    return 0;
}
