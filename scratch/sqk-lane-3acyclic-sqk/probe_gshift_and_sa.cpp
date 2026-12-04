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
    void rem_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
    bool is_oriented() const {
        for (int u = 0; u < n; ++u)
            if (out[u] & in[u]) return false;
        return true;
    }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    bool is_strongly_connected() const {
        for (int s = 0; s < n; ++s) {
            Mask vis = (1ULL << s), q = vis;
            while (q) {
                int u = __builtin_ctzll(q); q &= q - 1;
                Mask nxt = out[u] & ~vis;
                vis |= nxt; q |= nxt;
            }
            Mask all = (n == 64 ? ~0ULL : ((1ULL << n) - 1));
            if (vis != all) return false;
        }
        return true;
    }
    Mask Nplus(Mask S) const {
        Mask res = 0, x = S;
        while (x) { int u = __builtin_ctzll(x); x &= x - 1; res |= out[u]; }
        return res;
    }
    Mask Nplus_closed(Mask S) const { return S | Nplus(S); }
    bool is_acyclic(Mask S) const {
        Mask rem = S;
        while (rem) {
            Mask srcs = 0, x = rem;
            while (x) {
                int u = __builtin_ctzll(x); x &= x - 1;
                if ((in[u] & rem) == 0) srcs |= (1ULL << u);
            }
            if (!srcs) return false;
            rem &= ~srcs;
        }
        return true;
    }
    Mask dag_out_kernel(Mask S) const {
        Mask K = 0, rem = S;
        while (rem) {
            Mask srcs = 0, x = rem;
            while (x) {
                int u = __builtin_ctzll(x); x &= x - 1;
                if ((in[u] & rem) == 0) srcs |= (1ULL << u);
            }
            K |= srcs;
            rem &= ~(srcs | Nplus(srcs));
        }
        return K;
    }
    vector<Mask> all_qks_sub(Mask Vsub, int limit = 1500) const {
        vector<int> verts;
        for (int i = 0; i < n; ++i) if ((Vsub >> i) & 1ULL) verts.push_back(i);
        int m = (int)verts.size();
        vector<Mask> adj(m);
        for (int i = 0; i < m; ++i) adj[i] = (out[verts[i]] | in[verts[i]]) & Vsub;
        vector<Mask> res;
        function<void(int, Mask, Mask)> dfs = [&](int idx, Mask cur, Mask avail) {
            if ((int)res.size() >= limit) return;
            if (idx == m) {
                Mask r1 = cur | (Nplus(cur) & Vsub);
                Mask r2 = r1 | (Nplus(r1) & Vsub);
                if (r2 == Vsub) res.push_back(cur);
                return;
            }
            Mask r1 = (cur | avail) | (Nplus(cur | avail) & Vsub);
            Mask r2 = r1 | (Nplus(r1) & Vsub);
            if (r2 != Vsub) return;
            int v = verts[idx];
            if ((avail >> v) & 1ULL)
                dfs(idx + 1, cur | (1ULL << v), avail & ~((1ULL << v) | adj[idx]));
            dfs(idx + 1, cur, avail & ~(1ULL << v));
        };
        dfs(0, 0, Vsub);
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

// Build G_shift^(t): n = 3t + 9, oriented, SC, 3-acyclic, Cascade-Shift = Identity
pair<Digraph, array<Mask, 3>> build_G_shift(int t) {
    int n = 3 * t + 9;
    Digraph D(n);
    auto K_idx = [&](int k, int r) { return k * t + r; };
    auto b_idx = [&](int k) { return 3 * t + k; };
    auto c_idx = [&](int k) { return 3 * t + 3 + k; };
    auto d_idx = [&](int k) { return 3 * t + 6 + k; };
    array<Mask, 3> A = {0, 0, 0};
    for (int k = 0; k < 3; ++k) {
        for (int r = 0; r < t; ++r) A[k] |= (1ULL << K_idx(k, r));
        A[k] |= (1ULL << b_idx(k)) | (1ULL << c_idx(k)) | (1ULL << d_idx(k));
    }
    for (int k = 0; k < 3; ++k) {
        int kp = (k + 1) % 3, km = (k + 2) % 3;
        // Intra-part: K_k -> {b_k, c_k, d_k}
        for (int r = 0; r < t; ++r) {
            D.add_arc(K_idx(k, r), b_idx(k));
            D.add_arc(K_idx(k, r), c_idx(k));
            D.add_arc(K_idx(k, r), d_idx(k));
        }
        // b_k -> K_{k+1} U {b_{k+1}, c_{k+1}}
        for (int r = 0; r < t; ++r) D.add_arc(b_idx(k), K_idx(kp, r));
        D.add_arc(b_idx(k), b_idx(kp));
        D.add_arc(b_idx(k), c_idx(kp));
        // c_k -> d_{k+1}, c_{k-1}
        D.add_arc(c_idx(k), d_idx(kp));
        D.add_arc(c_idx(k), c_idx(km));
        // d_k -> K_{k-1} U {b_{k-1}, d_{k-1}}
        for (int r = 0; r < t; ++r) D.add_arc(d_idx(k), K_idx(km, r));
        D.add_arc(d_idx(k), b_idx(km));
        D.add_arc(d_idx(k), d_idx(km));
    }
    return {D, A};
}

int min_full_lift_sh_size(const Digraph& D, const array<Mask, 3>& A) {
    int best = D.n;
    Mask all = (1ULL << D.n) - 1;
    int p[3] = {0, 1, 2};
    do {
        auto B = cascade_shift(D, A[p[0]], A[p[1]], A[p[2]]);
        Mask K = D.dag_out_kernel(B[0]);
        Mask R = all & ~D.Nplus_closed(K);
        auto QRs = D.all_qks_sub(R, 400);
        for (Mask qr : QRs) {
            Mask Q = (K & ~D.Nplus(qr)) | qr;
            best = min(best, __builtin_popcountll(Q));
            if (best <= D.n / 2) return best;
        }
    } while (next_permutation(p, p + 3));
    return best;
}

int main() {
    cout << fixed << setprecision(5);
    // 1. Verify G_shift^(t) for t = 4, 5, 6
    for (int t : {4, 5, 6}) {
        auto [D, A] = build_G_shift(t);
        assert(D.is_oriented());
        assert(D.is_strongly_connected());
        assert(D.is_acyclic(A[0]) && D.is_acyclic(A[1]) && D.is_acyclic(A[2]));
        int p[3] = {0, 1, 2};
        int min_diff = 100, min_q = 100;
        bool all_id = true;
        set<Mask> qset;
        do {
            auto B = cascade_shift(D, A[p[0]], A[p[1]], A[p[2]]);
            if (B[0] != A[p[0]] || B[1] != A[p[1]] || B[2] != A[p[2]]) all_id = false;
            Mask K = D.dag_out_kernel(B[0]);
            int diff = __builtin_popcountll(K) - __builtin_popcountll(D.Nplus(K));
            min_diff = min(min_diff, diff);
            Mask Q = stage3_qk(D, B[0], B[1], B[2]);
            qset.insert(Q);
            min_q = min(min_q, __builtin_popcountll(Q));
        } while (next_permutation(p, p + 3));
        cout << "G_shift^(" << t << ") (n=" << D.n << "): ori=1 SC=1 3-acyc=1 shift_id=" << all_id
             << " min(|K|-|N+(K)|)=" << min_diff << " |6perm_sh|=" << qset.size()
             << " min|Q|=" << min_q << "/" << D.n << " (" << (double)min_q/D.n << ")\n";
    }

    // 2. SA on Cascade-Shifted Full-Lift SQK (oriented & digons, n=7..11)
    mt19937_64 rng(1234567ULL);
    uniform_real_distribution<double> U(0.0, 1.0);
    bool found_sh_lift_ce = false;
    for (int n : {7, 9, 11}) {
        if (found_sh_lift_ce) break;
        for (bool digons : {false, true}) {
            if (found_sh_lift_ce) break;
            for (int restart = 0; restart < 15; ++restart) {
                if (found_sh_lift_ce) break;
                Digraph D(n);
                vector<int> part(n);
                for (int i = 0; i < n; ++i) part[i] = i % 3;
                array<Mask, 3> A = {0, 0, 0};
                for (int i = 0; i < n; ++i) A[part[i]] |= (1ULL << i);
                while (true) {
                    D = Digraph(n);
                    for (int i = 0; i < n; ++i)
                        for (int j = i + 1; j < n; ++j) {
                            if (part[i] == part[j]) { if (U(rng) < 0.35) D.add_arc(i, j); }
                            else if (digons) {
                                if (U(rng) < 0.3) D.add_arc(i, j);
                                if (U(rng) < 0.3) D.add_arc(j, i);
                            } else {
                                double r = U(rng);
                                if (r < 0.25) D.add_arc(i, j);
                                else if (r < 0.5) D.add_arc(j, i);
                            }
                        }
                    if (D.is_source_free()) break;
                }
                int cur = min_full_lift_sh_size(D, A);
                for (int step = 0; step < 600; ++step) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    if (part[u] == part[v] && u > v) swap(u, v);
                    Digraph D2 = D;
                    if (part[u] == part[v] || digons) {
                        if (D2.has_arc(u, v)) D2.rem_arc(u, v);
                        else D2.add_arc(u, v);
                    } else {
                        int st = (D2.has_arc(u, v) ? 1 : (D2.has_arc(v, u) ? 2 : 0));
                        int ns = (st + 1 + (rng() % 2)) % 3;
                        D2.rem_arc(u, v); D2.rem_arc(v, u);
                        if (ns == 1) D2.add_arc(u, v);
                        else if (ns == 2) D2.add_arc(v, u);
                    }
                    if (!D2.is_source_free()) continue;
                    int nxt = min_full_lift_sh_size(D2, A);
                    if (nxt > n / 2) {
                        found_sh_lift_ce = true;
                        cout << "FOUND Shifted Full-Lift SQK CE! n=" << n << " digons=" << digons
                             << " min_lift_sh=" << nxt << " > " << n/2 << "\n";
                        cout << "  arcs = [";
                        bool f = true;
                        for (int a = 0; a < n; ++a)
                            for (int b = 0; b < n; ++b)
                                if (D2.has_arc(a, b)) { if (!f) cout << ", "; f = false; cout << "(" << a << "," << b << ")"; }
                        cout << "]\n";
                        break;
                    }
                    double T = 0.5 * (1.0 - (double)step / 600.0) + 0.05;
                    if (nxt >= cur || U(rng) < exp((nxt - cur) / T)) { D = D2; cur = nxt; }
                }
            }
        }
    }
    if (!found_sh_lift_ce) cout << "Shifted Full-Lift SQK: 0 CEs found in SA!\n";

    // 3. ALL-QK SA on 3-acyclic at n = 14, 15, 16 (oriented & digons)
    double worst_fsqk = 0.0, worst_wlqk = 1.0;
    int evals = 0;
    for (int n : {14, 15, 16}) {
        for (bool digons : {false, true}) {
            for (int mode = 0; mode < 2; ++mode) {
                for (int restart = 0; restart < 4; ++restart) {
                    Digraph D(n);
                    vector<int> part(n);
                    for (int i = 0; i < n; ++i) part[i] = i % 3;
                    while (true) {
                        D = Digraph(n);
                        for (int i = 0; i < n; ++i)
                            for (int j = i + 1; j < n; ++j) {
                                if (part[i] == part[j]) { if (U(rng) < 0.45) D.add_arc(i, j); }
                                else if (digons) {
                                    if (U(rng) < 0.4) D.add_arc(i, j);
                                    if (U(rng) < 0.4) D.add_arc(j, i);
                                } else {
                                    double r = U(rng);
                                    if (r < 0.35) D.add_arc(i, j);
                                    else if (r < 0.7) D.add_arc(j, i);
                                }
                            }
                        if (D.is_source_free()) break;
                    }
                    auto eval_g = [&](const Digraph& G) -> double {
                        auto Qs = G.all_qks_sub((1ULL << G.n) - 1, 350);
                        if ((int)Qs.size() >= 350) return 0.0;
                        evals++;
                        if (mode == 0) {
                            double f = eval_fsqk(G.n, Qs);
                            if (f > worst_fsqk) worst_fsqk = f;
                            return f;
                        } else {
                            double w = eval_wlqk(G, Qs);
                            if (w < worst_wlqk) worst_wlqk = w;
                            return 1.0 - w;
                        }
                    };
                    double cur = eval_g(D);
                    for (int step = 0; step < 200; ++step) {
                        int u = rng() % n, v = rng() % n;
                        if (u == v) continue;
                        if (part[u] == part[v] && u > v) swap(u, v);
                        Digraph D2 = D;
                        if (part[u] == part[v] || digons) {
                            if (D2.has_arc(u, v)) D2.rem_arc(u, v);
                            else D2.add_arc(u, v);
                        } else {
                            int st = (D2.has_arc(u, v) ? 1 : (D2.has_arc(v, u) ? 2 : 0));
                            int ns = (st + 1 + (rng() % 2)) % 3;
                            D2.rem_arc(u, v); D2.rem_arc(v, u);
                            if (ns == 1) D2.add_arc(u, v);
                            else if (ns == 2) D2.add_arc(v, u);
                        }
                        if (!D2.is_source_free()) continue;
                        double nxt = eval_g(D2);
                        double T = 0.06 * (1.0 - (double)step / 200.0) + 0.005;
                        if (nxt >= cur - 1e-9 || U(rng) < exp((nxt - cur) / T)) { D = D2; cur = nxt; }
                    }
                }
            }
        }
    }
    cout << "ALL-QK SA (n=14..16, ori+digons): evals=" << evals
         << " worst_FSQK=" << worst_fsqk << " worst_WLQK=" << worst_wlqk << "\n";
    return 0;
}
