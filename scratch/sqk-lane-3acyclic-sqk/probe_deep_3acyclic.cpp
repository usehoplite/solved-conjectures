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
            K |= srcs;
            rem &= ~(srcs | Nplus(srcs));
        }
        return K;
    }
    vector<Mask> all_qks(int limit = 20000) const {
        vector<Mask> res;
        Mask all = (n == 64 ? ~0ULL : ((1ULL << n) - 1));
        vector<Mask> adj(n);
        for (int i = 0; i < n; ++i) adj[i] = out[i] | in[i];
        function<void(int, Mask, Mask)> dfs = [&](int idx, Mask cur, Mask avail) {
            if ((int)res.size() >= limit) return;
            if (idx == n) {
                if (Nplus_closed(Nplus_closed(cur)) == all) res.push_back(cur);
                return;
            }
            if (Nplus_closed(Nplus_closed(cur | avail)) != all) return;
            if ((avail >> idx) & 1ULL) {
                dfs(idx + 1, cur | (1ULL << idx), avail & ~((1ULL << idx) | adj[idx]));
            }
            dfs(idx + 1, cur, avail & ~(1ULL << idx));
        };
        dfs(0, 0, all);
        return res;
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

vector<Mask> get_6perm_qks(const Digraph& D, const array<Mask, 3>& A, bool do_shift) {
    vector<Mask> F;
    int p[3] = {0, 1, 2};
    do {
        array<Mask, 3> B = {A[p[0]], A[p[1]], A[p[2]]};
        if (do_shift) B = cascade_shift(D, B[0], B[1], B[2]);
        Mask Q = stage3_qk(D, B[0], B[1], B[2]);
        F.push_back(Q);
    } while (next_permutation(p, p + 3));
    sort(F.begin(), F.end());
    F.erase(unique(F.begin(), F.end()), F.end());
    return F;
}

void print_graph(const string& name, const Digraph& D, const array<Mask, 3>& A) {
    cout << "=== " << name << " (n=" << D.n << ") ===\n";
    for (int k = 0; k < 3; ++k) {
        cout << "  A" << k+1 << " = {";
        bool first = true;
        for (int i = 0; i < D.n; ++i) if ((A[k] >> i) & 1ULL) {
            if (!first) cout << ","; first = false; cout << i;
        }
        cout << "}\n";
    }
    cout << "  arcs = [";
    bool first = true;
    for (int u = 0; u < D.n; ++u)
        for (int v = 0; v < D.n; ++v)
            if ((D.out[u] >> v) & 1ULL) {
                if (!first) cout << ", "; first = false;
                cout << "(" << u << "," << v << ")";
            }
    cout << "]\n";
}

int main() {
    cout << fixed << setprecision(5);

    {
        Digraph D(14);
        for (int i = 0; i < 7; ++i) {
            for (int d : {1, 2, 4}) D.add_arc(i, (i + d) % 7);
            D.add_arc(i, 7 + i);
        }
        auto Qs = D.all_qks();
        int minq = 14;
        for (Mask q : Qs) minq = min(minq, __builtin_popcountll(q));
        cout << "P7+ (n=14) ALL QKs: count=" << Qs.size() << " min|Q|=" << minq
             << " FSQK=" << eval_fsqk(14, Qs) << " WLQK=" << eval_wlqk(D, Qs) << "\n";
    }
    {
        Digraph D(15);
        for (int i = 0; i < 15; ++i)
            for (int d : {1, 2, 4, 8}) D.add_arc(i, (i + d) % 15);
        Mask A1 = 0, A2 = 0, A3 = 0;
        for (int i = 0; i < 5; ++i) A1 |= (1ULL << i);
        for (int i = 5; i < 10; ++i) A2 |= (1ULL << i);
        for (int i = 10; i < 15; ++i) A3 |= (1ULL << i);
        assert(D.is_acyclic(A1) && D.is_acyclic(A2) && D.is_acyclic(A3));
        auto Qs = D.all_qks();
        int minq = 15;
        for (Mask q : Qs) minq = min(minq, __builtin_popcountll(q));
        auto F6 = get_6perm_qks(D, {A1, A2, A3}, false);
        auto F6s = get_6perm_qks(D, {A1, A2, A3}, true);
        cout << "C15(1,2,4,8) (n=15, 3-acyc): ALL QKs=" << Qs.size() << " min|Q|=" << minq
             << " FSQK=" << eval_fsqk(15, Qs) << " WLQK=" << eval_wlqk(D, Qs)
             << " | 6perm_raw: FSQK=" << eval_fsqk(15, F6) << " WLQK=" << eval_wlqk(D, F6)
             << " | 6perm_sh: FSQK=" << eval_fsqk(15, F6s) << " WLQK=" << eval_wlqk(D, F6s) << "\n";
    }
    {
        for (int m : {2, 3, 4}) {
            int n = 5 * (1 + m);
            if (n > 25) continue;
            Digraph D(n);
            for (int i = 0; i < 5; ++i) {
                D.add_arc(i, (i + 1) % 5);
                D.add_arc(i, (i + 2) % 5);
                for (int r = 0; r < m; ++r) D.add_arc(i, 5 + i * m + r);
            }
            auto Qs = D.all_qks();
            int minq = n;
            for (Mask q : Qs) minq = min(minq, __builtin_popcountll(q));
            cout << "T5+" << m << "sinks (n=" << n << "): ALL QKs=" << Qs.size() << " min|Q|=" << minq
                 << " FSQK=" << eval_fsqk(n, Qs) << " WLQK=" << eval_wlqk(D, Qs) << "\n";
        }
    }

    mt19937_64 rng(999111ULL);
    uniform_real_distribution<double> U(0.0, 1.0);
    bool found_raw_w0 = false, found_sh_w0 = false, found_sh_sqk = false, found_comp_inv = false;
    for (int n = 5; n <= 12; ++n) {
        for (int trial = 0; trial < 30000; ++trial) {
            if (found_raw_w0 && found_sh_w0 && found_sh_sqk && found_comp_inv) break;
            Digraph D(n);
            vector<int> part(n);
            for (int i = 0; i < n; ++i) part[i] = i % 3;
            array<Mask, 3> A = {0, 0, 0};
            for (int i = 0; i < n; ++i) A[part[i]] |= (1ULL << i);
            double p_in = 0.2 + 0.6 * (trial % 4) / 3.0;
            double p_out = 0.25 + 0.65 * ((trial / 4) % 4) / 3.0;
            for (int i = 0; i < n; ++i) {
                for (int j = i + 1; j < n; ++j) {
                    if (part[i] == part[j]) {
                        if (U(rng) < p_in) D.add_arc(i, j);
                    } else {
                        double r = U(rng);
                        if (r < p_out * 0.5) D.add_arc(i, j);
                        else if (r < p_out) D.add_arc(j, i);
                    }
                }
            }
            if (!D.is_source_free()) continue;
            auto F_raw = get_6perm_qks(D, A, false);
            auto F_sh = get_6perm_qks(D, A, true);
            if (!found_comp_inv) {
                Mask Q = F_raw[0];
                Mask Qcomp = stage3_qk(D, A[0] & ~Q, A[1] & ~Q, A[2] & ~Q);
                if (!D.is_qk(Qcomp)) {
                    found_comp_inv = true;
                    print_graph("Min Oriented Comp-Stage Invalid", D, A);
                    cout << "  Q=" << Q << " Qcomp=" << Qcomp << "\n";
                }
            }
            if (!found_raw_w0 && eval_wlqk(D, F_raw) < 1e-6) {
                found_raw_w0 = true;
                print_graph("Min Oriented 6perm_raw WLQK=0", D, A);
            }
            if (!found_sh_w0 && eval_wlqk(D, F_sh) < 1e-6) {
                found_sh_w0 = true;
                print_graph("Min Oriented 6perm_sh WLQK=0", D, A);
            }
            if (!found_sh_sqk) {
                int best_sz = n;
                for (Mask q : F_sh) best_sz = min(best_sz, __builtin_popcountll(q));
                if (best_sz > n / 2) {
                    found_sh_sqk = true;
                    print_graph("Min Oriented 6perm_sh SQK CE", D, A);
                    cout << "  min|Q|=" << best_sz << " > floor(" << n << "/2)=" << n/2 << "\n";
                }
            }
        }
    }

    double max_all_fsqk = 0.0, min_all_wlqk = 1.0;
    int all_sqk_ce = 0, all_fsqk_ce = 0, all_wlqk_ce = 0;
    for (int trial = 0; trial < 1500; ++trial) {
        int n = 6 + (trial % 9);
        bool digons = (trial % 2 == 1);
        Digraph D(n);
        vector<int> part(n);
        for (int i = 0; i < n; ++i) part[i] = i % 3;
        double p_in = 0.15 + 0.7 * ((trial / 2) % 4) / 3.0;
        double p_out = 0.2 + 0.65 * ((trial / 8) % 4) / 3.0;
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
        auto Qs = D.all_qks();
        int best_sz = n;
        for (Mask q : Qs) best_sz = min(best_sz, __builtin_popcountll(q));
        if (best_sz > n / 2) all_sqk_ce++;
        double f = eval_fsqk(n, Qs);
        double w = eval_wlqk(D, Qs);
        if (f > 0.5 + 1e-6) all_fsqk_ce++;
        if (w < 0.5 - 1e-6) all_wlqk_ce++;
        max_all_fsqk = max(max_all_fsqk, f);
        min_all_wlqk = min(min_all_wlqk, w);
    }
    cout << "\nALL-QK sweep on 3-acyclic (n=6..14, ori+digons):\n";
    cout << "  SQK_CE=" << all_sqk_ce << " FSQK_CE=" << all_fsqk_ce << " (max=" << max_all_fsqk
         << ") WLQK_CE=" << all_wlqk_ce << " (min=" << min_all_wlqk << ")\n";
    return 0;
}
