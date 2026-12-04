#include <bits/stdc++.h>
using namespace std;
using u32 = uint32_t;

struct Digraph {
    int n;
    vector<u32> out, in;
    Digraph(int n=0): n(n), out(n,0), in(n,0) {}
    void add_arc(int u, int v) { if (u!=v) { out[u] |= (1u<<v); in[v] |= (1u<<u); } }
    void rem_arc(int u, int v) { out[u] &= ~(1u<<v); in[v] &= ~(1u<<u); }
};

// Part 1: Test sum_{v in W} (|E(v)| - |S(v)| - need(v)) for Delta^+ <= 3
pair<int,int> eval_sum_clow(const Digraph& D) {
    int n = D.n;
    int sum_m = 0, max_m = -1e9;
    for (int v = 0; v < n; v++) {
        if (D.out[v] == 0) continue;
        u32 Npv = (1u << v) | D.out[v];
        u32 Sv = 0;
        for (int u = 0; u < n; u++) {
            if ((Npv >> u) & 1) continue;
            if ((D.in[u] & ~Npv) == 0) Sv |= (1u << u);
        }
        u32 NpSv = 0;
        for (u32 m = Sv; m; m &= m - 1) NpSv |= D.out[__builtin_ctz(m)];
        u32 Ev = D.out[v] | NpSv;
        int need = ((NpSv >> v) & 1) ? 0 : 1;
        int margin = __builtin_popcount(Ev) - __builtin_popcount(Sv) - need;
        sum_m += margin;
        max_m = max(max_m, margin);
    }
    return {sum_m, max_m};
}

void test_sum_delta_plus_3(int n, bool allow_digons, bool sink_free, mt19937& rng) {
    int best_sum = 1e9, best_max_at_sum = 1e9;
    Digraph bestD;
    for (int r = 0; r < 50; r++) {
        Digraph D(n);
        int n_core = sink_free ? n : uniform_int_distribution<int>(max(3, n/3), n)(rng);
        for (int i = 0; i < n_core; i++) D.add_arc(i, (i+1)%n_core);
        for (int s = n_core; s < n; s++) {
            vector<int> cands;
            for (int u = 0; u < n_core; u++) if (__builtin_popcount(D.out[u]) < 3) cands.push_back(u);
            if (cands.empty()) break;
            D.add_arc(cands[uniform_int_distribution<int>(0, (int)cands.size()-1)(rng)], s);
        }
        for (int u = 0; u < n_core; u++) {
            int tgt = uniform_int_distribution<int>(1, 3)(rng);
            for (int t = 0; t < 15 && __builtin_popcount(D.out[u]) < tgt; t++) {
                int v = uniform_int_distribution<int>(0, n-1)(rng);
                if (u == v || ((D.out[u]>>v)&1)) continue;
                if (!allow_digons && ((D.out[v]>>u)&1)) continue;
                D.add_arc(u, v);
            }
        }
        bool ok = true;
        for (int i = 0; i < n; i++) if (D.in[i] == 0) ok = false;
        if (!ok) continue;
        auto [cs, cm] = eval_sum_clow(D);
        if (cs < best_sum) { best_sum = cs; best_max_at_sum = cm; bestD = D; }
        double T = 3.0;
        for (int st = 0; st < 4000; st++) {
            int u = uniform_int_distribution<int>(0, n-1)(rng);
            int v = uniform_int_distribution<int>(0, n-1)(rng);
            if (u == v) continue;
            int mv = uniform_int_distribution<int>(0, 2)(rng);
            int a1=-1, b1=-1, a2=-1, b2=-1;
            if (mv == 0) {
                if (!((D.out[u]>>v)&1) && __builtin_popcount(D.out[u]) < 3) {
                    if (allow_digons || !((D.out[v]>>u)&1)) { D.add_arc(u, v); a1=u; b1=v; }
                }
            } else if (mv == 1) {
                if (((D.out[u]>>v)&1) && __builtin_popcount(D.in[v]) >= 2) {
                    if (!sink_free || __builtin_popcount(D.out[u]) >= 2) { D.rem_arc(u, v); a2=u; b2=v; }
                }
            } else {
                if (D.out[u] != 0 && !((D.out[u]>>v)&1)) {
                    if (allow_digons || !((D.out[v]>>u)&1)) {
                        vector<int> outs;
                        for (u32 m = D.out[u]; m; m &= m - 1) outs.push_back(__builtin_ctz(m));
                        int w = outs[uniform_int_distribution<int>(0, (int)outs.size()-1)(rng)];
                        if (__builtin_popcount(D.in[w]) >= 2) {
                            D.rem_arc(u, w); D.add_arc(u, v); a1=u; b1=v; a2=u; b2=w;
                        }
                    }
                }
            }
            if (a1 == -1 && a2 == -1) continue;
            auto [ns, nm] = eval_sum_clow(D);
            int diff = ns - cs;
            if (diff <= 0 || uniform_real_distribution<double>(0,1)(rng) < exp(-diff / T)) {
                cs = ns; cm = nm;
                if (cs < best_sum) { best_sum = cs; best_max_at_sum = cm; bestD = D; }
            } else {
                if (a1 != -1) D.rem_arc(a1, b1);
                if (a2 != -1) D.add_arc(a2, b2);
            }
            T *= 0.999;
        }
    }
    cout << "[Sum Delta^+<=3 n=" << n << " dig=" << allow_digons << " sf=" << sink_free
         << "] min_sum_margin=" << best_sum << " (max_m=" << best_max_at_sum << ")" << endl;
}

struct Simplex {
    int m, n;
    vector<int> B, N;
    vector<vector<double>> D;
    const double EPS = 1e-9;
    Simplex(const vector<vector<double>>& A, const vector<double>& b, const vector<double>& c)
        : m(b.size()), n(c.size()), B(m), N(n + 1), D(m + 2, vector<double>(n + 2)) {
        for (int i = 0; i < m; i++) {
            for (int j = 0; j < n; j++) D[i][j] = A[i][j];
            B[i] = n + i; D[i][n] = -1; D[i][n + 1] = b[i];
        }
        for (int j = 0; j < n; j++) { N[j] = j; D[m][j] = -c[j]; }
        N[n] = -1; D[m + 1][n] = 1;
    }
    void Pivot(int r, int s) {
        double inv = 1.0 / D[r][s];
        for (int i = 0; i < m + 2; i++) if (i != r) {
            double f = D[i][s] * inv;
            if (fabs(f) < 1e-15) continue;
            for (int j = 0; j < n + 2; j++) if (j != s) D[i][j] -= D[r][j] * f;
        }
        for (int j = 0; j < n + 2; j++) if (j != s) D[r][j] *= inv;
        for (int i = 0; i < m + 2; i++) if (i != r) D[i][s] *= -inv;
        D[r][s] = inv; swap(B[r], N[s]);
    }
    bool SolvePhase(int phase) {
        int x = phase == 1 ? m + 1 : m;
        while (true) {
            int s = -1;
            for (int j = 0; j <= n; j++) {
                if (phase == 2 && N[j] == -1) continue;
                if (s == -1 || D[x][j] < D[x][s] - EPS || (fabs(D[x][j] - D[x][s]) <= EPS && N[j] < N[s])) s = j;
            }
            if (D[x][s] > -EPS) return true;
            int r = -1;
            for (int i = 0; i < m; i++) {
                if (D[i][s] < EPS) continue;
                if (r == -1 || D[i][n + 1] / D[i][s] < D[r][n + 1] / D[r][s] - EPS ||
                    (fabs(D[i][n + 1] / D[i][s] - D[r][n + 1] / D[r][s]) <= EPS && B[i] < B[r])) r = i;
            }
            if (r == -1) return false;
            Pivot(r, s);
        }
    }
    double Solve(vector<double>& x) {
        int r = 0;
        for (int i = 1; i < m; i++) if (D[i][n + 1] < D[r][n + 1]) r = i;
        if (D[r][n + 1] < -EPS) {
            Pivot(r, n);
            if (!SolvePhase(1) || D[m + 1][n + 1] < -EPS) return -1e100;
            for (int i = 0; i < m; i++) if (B[i] == -1) {
                int s = -1;
                for (int j = 0; j <= n; j++)
                    if (s == -1 || D[i][j] < D[i][s] - EPS || (fabs(D[i][j] - D[i][s]) <= EPS && N[j] < N[s])) s = j;
                Pivot(i, s);
            }
        }
        if (!SolvePhase(2)) return 1e100;
        x.assign(n, 0);
        for (int i = 0; i < m; i++) if (B[i] < n) x[B[i]] = D[i][n + 1];
        return D[m][n + 1];
    }
};

void gen_alpha2(int n, bool allow_digons, mt19937& rng, vector<u32>& out, vector<u32>& in) {
    out.assign(n, 0); in.assign(n, 0);
    vector<u32> nonedge(n, 0);
    vector<pair<int,int>> pairs;
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) pairs.push_back({i, j});
    shuffle(pairs.begin(), pairs.end(), rng);
    double p_nonedge = uniform_real_distribution<double>(0.15, 0.7)(rng);
    for (auto [u, v] : pairs) {
        if (uniform_real_distribution<double>(0,1)(rng) < p_nonedge && (nonedge[u] & nonedge[v]) == 0) {
            nonedge[u] |= (1u << v); nonedge[v] |= (1u << u);
        }
    }
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
        if ((nonedge[i] >> j) & 1) continue;
        int r = uniform_int_distribution<int>(0, allow_digons ? 2 : 1)(rng);
        if (r == 0) { out[i] |= (1u << j); in[j] |= (1u << i); }
        else if (r == 1) { out[j] |= (1u << i); in[i] |= (1u << j); }
        else { out[i] |= (1u << j); in[j] |= (1u << i); out[j] |= (1u << i); in[i] |= (1u << j); }
    }
}

// Check whether u has valid M-completions covering M(u) at >= 1/2
bool u_has_half_mcomp(int u, int n, const vector<u32>& out, const vector<u32>& in, const vector<u32>& out2) {
    u32 full = (1u << n) - 1;
    u32 Mu = full & ~((1u << u) | out[u] | in[u]);
    if (Mu == 0) return out2[u] == full; // must be a 1-v QK
    vector<int> Mverts, MQK;
    for (int x = 0; x < n; x++) {
        if ((Mu >> x) & 1) {
            Mverts.push_back(x);
            if ((out2[u] | out2[x]) == full) MQK.push_back(x);
        }
    }
    if (MQK.empty()) return false;
    int k = MQK.size(), m = Mverts.size();
    // LP: max t s.t. sum_{j} p_j I(v in N^+[MQK[j]]) >= t for all v in Mverts, sum p = 1, p >= 0
    vector<vector<double>> A(m + 2, vector<double>(k + 1, 0.0));
    vector<double> b(m + 2, 0.0);
    for (int i = 0; i < m; i++) {
        int v = Mverts[i];
        for (int j = 0; j < k; j++) {
            int x = MQK[j];
            if (x == v || ((out[x] >> v) & 1)) A[i][j] = -1.0;
        }
        A[i][k] = 1.0;
    }
    for (int j = 0; j < k; j++) { A[m][j] = 1.0; A[m + 1][j] = -1.0; }
    b[m] = 1.0; b[m + 1] = -1.0;
    vector<double> c(k + 1, 0.0); c[k] = 1.0;
    Simplex lp(A, b, c);
    vector<double> x;
    return lp.Solve(x) >= 0.5 - 1e-6;
}

int main() {
    mt19937 rng(314159);
    cout << "=== Part 1: Sum of Clow Margins for Delta^+ <= 3 ===" << endl;
    for (int n : {6, 8, 10, 12, 16}) {
        test_sum_delta_plus_3(n, false, false, rng);
        test_sum_delta_plus_3(n, false, true, rng);
        test_sum_delta_plus_3(n, true, true, rng);
    }
    cout << "=== Part 2: alpha<=2 Exact M_QK-Completion Bipartisan Coverage ===" << endl;
    for (int n : {6, 8, 10}) {
        int total = 0, unb_ok = 0, mqk_ok = 0;
        for (int trial = 0; trial < 1000; trial++) {
            vector<u32> out, in;
            gen_alpha2(n, (trial % 2 == 1), rng, out, in);
            total++;
            u32 full = (1u << n) - 1;
            vector<u32> out2(n);
            for (int u = 0; u < n; u++) {
                u32 m = (1u << u) | out[u];
                for (u32 a = out[u]; a; a &= a - 1) m |= out[__builtin_ctz(a)];
                out2[u] = m;
            }
            vector<vector<double>> A(n + 2, vector<double>(n, 0.0));
            vector<double> b(n + 2, 0.0);
            for (int v = 0; v < n; v++) {
                for (int u = 0; u < n; u++) {
                    bool uv = (out[u] >> v) & 1, vu = (out[v] >> u) & 1;
                    A[v][u] = -((uv && !vu) ? 1 : ((!uv && vu) ? -1 : 0));
                }
            }
            for (int u = 0; u < n; u++) { A[n][u] = 1.0; A[n + 1][u] = -1.0; }
            b[n] = 1.0; b[n + 1] = -1.0;

            vector<double> c_unb(n, 0.0), c_mqk(n, 0.0);
            for (int u = 0; u < n; u++) {
                u32 Bu = in[u] & ~out2[u];
                if (Bu == 0) c_unb[u] = 1.0;
                if (u_has_half_mcomp(u, n, out, in, out2)) c_mqk[u] = 1.0;
            }
            vector<double> p;
            Simplex lp1(A, b, c_unb);
            if (lp1.Solve(p) >= 1.0 - 1e-6) unb_ok++;
            Simplex lp2(A, b, c_mqk);
            if (lp2.Solve(p) >= 1.0 - 1e-6) mqk_ok++;
        }
        cout << "  [n=" << n << "] tested=" << total
             << " Lane89(B=0)_ok=" << unb_ok
             << " Gen1(M_QK>=1/2)_ok=" << mqk_ok << endl;
    }
    return 0;
}
