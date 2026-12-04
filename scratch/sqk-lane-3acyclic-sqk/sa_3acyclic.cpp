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
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    Mask Nplus(Mask S) const {
        Mask res = 0, x = S;
        while (x) { int u = __builtin_ctzll(x); x &= x - 1; res |= out[u]; }
        return res;
    }
    Mask Nplus_closed(Mask S) const { return S | Nplus(S); }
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
    vector<Mask> all_qks_sub(Mask Vsub, int limit = 2000) const {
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
    vector<Mask> all_qks(int limit = 3000) const {
        Mask all = (n == 64 ? ~0ULL : ((1ULL << n) - 1));
        return all_qks_sub(all, limit);
    }
};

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

bool has_triple_disjoint(const vector<Mask>& Qs) {
    int m = (int)Qs.size();
    for (int i = 0; i < m; ++i)
        for (int j = i; j < m; ++j) {
            Mask ij = Qs[i] & Qs[j];
            if (ij == 0) return true;
            for (int k = j; k < m; ++k)
                if ((ij & Qs[k]) == 0) return true;
        }
    return false;
}

// Compute min |Q| in Full-Lift family (raw)
int min_full_lift_size(const Digraph& D, const array<Mask, 3>& A) {
    int best = D.n;
    Mask all = (1ULL << D.n) - 1;
    for (int k = 0; k < 3; ++k) {
        Mask K = D.dag_out_kernel(A[k]);
        Mask R = all & ~D.Nplus_closed(K);
        auto QRs = D.all_qks_sub(R, 400);
        for (Mask qr : QRs) {
            Mask Q = (K & ~D.Nplus(qr)) | qr;
            best = min(best, __builtin_popcountll(Q));
            if (best <= D.n / 2) return best;
        }
    }
    return best;
}

void print_graph(const string& name, const Digraph& D, const array<Mask, 3>& A) {
    cout << "=== " << name << " (n=" << D.n << ") ===\n";
    for (int k = 0; k < 3; ++k) {
        cout << "  A" << k+1 << " = {";
        bool f = true;
        for (int i = 0; i < D.n; ++i) if ((A[k] >> i) & 1ULL) { if (!f) cout << ","; f = false; cout << i; }
        cout << "}\n";
    }
    cout << "  arcs = [";
    bool f = true;
    for (int u = 0; u < D.n; ++u)
        for (int v = 0; v < D.n; ++v)
            if (D.has_arc(u, v)) { if (!f) cout << ", "; f = false; cout << "(" << u << "," << v << ")"; }
    cout << "]\n";
}

// SA over source-free 3-acyclic digraphs (maintaining part[i] in {0,1,2}, intra-part i<j only)
int main() {
    cout << fixed << setprecision(5);
    mt19937_64 rng(777333ULL);
    uniform_real_distribution<double> U(0.0, 1.0);

    // 1. SA attack on Full-Lift SQK (maximize min |Q| in Full-Lift)
    cout << "--- SA Attack 1: Full-Lift Integral SQK (n=7..13, ori & digons) ---\n";
    bool found_lift_ce = false;
    for (int n : {7, 9, 10, 11, 13}) {
        if (found_lift_ce) break;
        for (bool digons : {false, true}) {
            if (found_lift_ce) break;
            for (int restart = 0; restart < 12; ++restart) {
                if (found_lift_ce) break;
                Digraph D(n);
                vector<int> part(n);
                for (int i = 0; i < n; ++i) part[i] = i % 3;
                array<Mask, 3> A = {0, 0, 0};
                for (int i = 0; i < n; ++i) A[part[i]] |= (1ULL << i);
                // Init random source-free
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
                int cur = min_full_lift_size(D, A);
                for (int step = 0; step < 800; ++step) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    if (part[u] == part[v] && u > v) swap(u, v);
                    Digraph D2 = D;
                    if (part[u] == part[v]) {
                        if (D2.has_arc(u, v)) D2.rem_arc(u, v);
                        else D2.add_arc(u, v);
                    } else if (digons) {
                        if (D2.has_arc(u, v)) D2.rem_arc(u, v);
                        else D2.add_arc(u, v);
                    } else {
                        int state = (D2.has_arc(u, v) ? 1 : (D2.has_arc(v, u) ? 2 : 0));
                        int nstate = (state + 1 + (rng() % 2)) % 3;
                        D2.rem_arc(u, v); D2.rem_arc(v, u);
                        if (nstate == 1) D2.add_arc(u, v);
                        else if (nstate == 2) D2.add_arc(v, u);
                    }
                    if (!D2.is_source_free()) continue;
                    int nxt = min_full_lift_size(D2, A);
                    if (nxt > n / 2) {
                        found_lift_ce = true;
                        cout << "FOUND Full-Lift SQK CE! n=" << n << " digons=" << digons << " min_lift=" << nxt << " > " << n/2 << "\n";
                        print_graph("Full-Lift SQK CE", D2, A);
                        break;
                    }
                    double T = 0.5 * (1.0 - (double)step / 800.0) + 0.05;
                    if (nxt >= cur || U(rng) < exp((nxt - cur) / T)) {
                        D = D2; cur = nxt;
                    }
                }
            }
        }
    }
    if (!found_lift_ce) cout << "  0 Full-Lift SQK CEs found!\n";

    // 2. SA attack on ALL-QK Full FSQK (> 1/2), Plain WLQK (< 1/2), and Triple-Disjoint QKs
    cout << "\n--- SA Attack 2: ALL-QK FSQK / WLQK / Triple-Disjoint on 3-acyclic (n=7..13, ori+digons) ---\n";
    double worst_fsqk = 0.0, worst_wlqk = 1.0;
    int td_ce = 0, total_evals = 0;
    for (int n : {7, 8, 9, 10, 11, 12, 13}) {
        for (bool digons : {false, true}) {
            for (int mode = 0; mode < 2; ++mode) { // 0=max FSQK, 1=min WLQK
                for (int restart = 0; restart < 6; ++restart) {
                    Digraph D(n);
                    vector<int> part(n);
                    for (int i = 0; i < n; ++i) part[i] = i % 3;
                    while (true) {
                        D = Digraph(n);
                        for (int i = 0; i < n; ++i)
                            for (int j = i + 1; j < n; ++j) {
                                if (part[i] == part[j]) { if (U(rng) < 0.4) D.add_arc(i, j); }
                                else if (digons) {
                                    if (U(rng) < 0.35) D.add_arc(i, j);
                                    if (U(rng) < 0.35) D.add_arc(j, i);
                                } else {
                                    double r = U(rng);
                                    if (r < 0.3) D.add_arc(i, j);
                                    else if (r < 0.6) D.add_arc(j, i);
                                }
                            }
                        if (D.is_source_free()) break;
                    }
                    auto eval_graph = [&](const Digraph& G) -> double {
                        auto Qs = G.all_qks(400);
                        if ((int)Qs.size() >= 400) return (mode == 0 ? 0.0 : 1.0); // too many QKs, easy
                        total_evals++;
                        if (!has_triple_disjoint(Qs)) td_ce++;
                        if (mode == 0) {
                            double f = eval_fsqk(G.n, Qs);
                            if (f > worst_fsqk) worst_fsqk = f;
                            return f;
                        } else {
                            double w = eval_wlqk(G, Qs);
                            if (w < worst_wlqk) worst_wlqk = w;
                            return 1.0 - w; // maximize 1 - wlqk
                        }
                    };
                    double cur = eval_graph(D);
                    for (int step = 0; step < 300; ++step) {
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
                        double nxt = eval_graph(D2);
                        double T = 0.08 * (1.0 - (double)step / 300.0) + 0.005;
                        if (nxt >= cur - 1e-9 || U(rng) < exp((nxt - cur) / T)) {
                            D = D2; cur = nxt;
                        }
                    }
                }
            }
        }
    }
    cout << "  Total exact-LP SA evals: " << total_evals << "\n";
    cout << "  Worst ALL-QK FSQK: " << worst_fsqk << " (CEs > 0.5: " << (worst_fsqk > 0.5 + 1e-6 ? "YES" : "0") << ")\n";
    cout << "  Worst ALL-QK WLQK: " << worst_wlqk << " (CEs < 0.5: " << (worst_wlqk < 0.5 - 1e-6 ? "YES" : "0") << ")\n";
    cout << "  Triple-Disjoint QK CEs: " << td_ce << "\n";
    return 0;
}
