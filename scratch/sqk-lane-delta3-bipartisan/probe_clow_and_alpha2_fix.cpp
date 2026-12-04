#include <bits/stdc++.h>
using namespace std;
using u32 = uint32_t;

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

// Part 1: Check Clow Thm 1.2 (t=1) on structured Delta^+ <= 3 digraphs:
// (a) k-regular core (k=2) + 1 private sink per vertex (so d^+ = 3)
// (b) k-regular core (k=1) + 2 private sinks per vertex (so d^+ = 3)
// (c) 2-regular core where each vertex has 1 sink, some shared?
pair<int,int> eval_clow(int n, const vector<u32>& out, const vector<u32>& in) {
    int best = -1e9, best_strict = -1e9;
    for (int v = 0; v < n; v++) {
        u32 Npv = (1u << v) | out[v];
        u32 Sv = 0;
        for (int u = 0; u < n; u++) {
            if ((Npv >> u) & 1) continue;
            if ((in[u] & ~Npv) == 0) Sv |= (1u << u);
        }
        u32 NpSv = 0;
        for (u32 m = Sv; m; m &= m - 1) NpSv |= out[__builtin_ctz(m)];
        u32 Ev = out[v] | NpSv;
        int szE = __builtin_popcount(Ev), szS = __builtin_popcount(Sv);
        int need = ((NpSv >> v) & 1) ? 0 : 1;
        best = max(best, szE - szS - need);
        best_strict = max(best_strict, szE - szS - 1);
    }
    return {best, best_strict};
}

void test_structured_delta_plus_3() {
    cout << "=== Part 1: Structured Delta^+ <= 3 checks ===" << endl;
    // 1a: Circulant C_m(1, 2) + 1 private sink per vertex (oriented, d^+=3)
    for (int m = 5; m <= 12; m++) {
        int n = 2 * m;
        vector<u32> out(n, 0), in(n, 0);
        for (int i = 0; i < m; i++) {
            int a = (i + 1) % m, b = (i + 2) % m;
            out[i] |= (1u << a) | (1u << b) | (1u << (m + i));
            in[a] |= (1u << i); in[b] |= (1u << i); in[m + i] |= (1u << i);
        }
        auto [b1, b2] = eval_clow(n, out, in);
        cout << "  C_" << m << "(1,2)+1sink: clow=" << b1 << " strict=" << b2 << endl;
    }
    // 1b: C_m(1, 3) + 1 private sink per vertex (oriented, d^+=3) for m=7..12
    for (int m = 7; m <= 12; m++) {
        int n = 2 * m;
        vector<u32> out(n, 0), in(n, 0);
        for (int i = 0; i < m; i++) {
            int a = (i + 1) % m, b = (i + 3) % m;
            out[i] |= (1u << a) | (1u << b) | (1u << (m + i));
            in[a] |= (1u << i); in[b] |= (1u << i); in[m + i] |= (1u << i);
        }
        auto [b1, b2] = eval_clow(n, out, in);
        cout << "  C_" << m << "(1,3)+1sink: clow=" << b1 << " strict=" << b2 << endl;
    }
    // 1c: C_m(1) + 2 private sinks per vertex (oriented, d^+=3)
    for (int m = 3; m <= 8; m++) {
        int n = 3 * m;
        vector<u32> out(n, 0), in(n, 0);
        for (int i = 0; i < m; i++) {
            int a = (i + 1) % m;
            out[i] |= (1u << a) | (1u << (m + 2*i)) | (1u << (m + 2*i + 1));
            in[a] |= (1u << i); in[m + 2*i] |= (1u << i); in[m + 2*i + 1] |= (1u << i);
        }
        auto [b1, b2] = eval_clow(n, out, in);
        cout << "  C_" << m << "(1)+2sinks: clow=" << b1 << " strict=" << b2 << endl;
    }
    // 1d: C_2^{<->} + 2 private sinks per vertex (digons, d^+=3, n=6)!
    {
        int n = 6;
        vector<u32> out(n, 0), in(n, 0);
        // 0 <-> 1, 0 -> 2,3, 1 -> 4,5
        out[0] = (1u<<1)|(1u<<2)|(1u<<3);
        out[1] = (1u<<0)|(1u<<4)|(1u<<5);
        for (int u = 0; u < n; u++) for (int v = 0; v < n; v++) if ((out[u]>>v)&1) in[v] |= (1u<<u);
        auto [b1, b2] = eval_clow(n, out, in);
        cout << "  K2^{<->}+2sinks (n=6, digons, d^+=3): clow=" << b1 << " strict=" << b2 << endl;
    }
    // 1e: C_3^{<->} + 1 private sink per vertex (digons, d^+=3, n=6)!
    {
        int n = 6;
        vector<u32> out(n, 0), in(n, 0);
        for (int i = 0; i < 3; i++) {
            out[i] |= (1u << ((i+1)%3)) | (1u << ((i+2)%3)) | (1u << (3+i));
        }
        for (int u = 0; u < n; u++) for (int v = 0; v < n; v++) if ((out[u]>>v)&1) in[v] |= (1u<<u);
        auto [b1, b2] = eval_clow(n, out, in);
        cout << "  K3^{<->}+1sink (n=6, digons, d^+=3): clow=" << b1 << " strict=" << b2 << endl;
    }
    // 1f: 2-diregular 3-cycle blowup or K4-matching? Wait: what about C_3 + 2 sinks where each sink has d^-=1?
    // In C_m(1)+2sinks, core vertex 0 has N^+(0)={1, s0a, s0b}. S(0)={2, s1a, s1b} (size 3!).
    // N^+(S(0)) = N^+(2) = {3, s2a, s2b}! So E(0) has size 6 >> 3!
    // WHAT IF core vertex 0 has N^+(0)={1, 2, s0}, and 1->s1a,s1b, 2->s2a,s2b?!
    // WAIT A SECOND!! 1 has d^+=2 (only sinks? No, 1 must feed someone in core!).
    // If 1 -> 3, s1a, s1b (d^+=3), 2 -> 3, s2a, s2b (d^+=3), 3 -> 0, s3a, s3b (d^+=3):
    // Check S(0): N^+[0]={0,1,2,s0}. Deleting N^+[0] creates s1a, s1b, s2a, s2b, AND 3 (5 sources!!)!
    // WAIT A SECOND!! CHECK THAT GRAPH RIGHT NOW!!
    {
        // 0 -> 1, 2, s0 (out=3)
        // 1 -> 3, s1a, s1b (out=3)
        // 2 -> 3, s2a, s2b (out=3)
        // 3 -> 0, s3a, s3b (out=3)
        // Wait: 3 has out-deg 3, so S(3) = {1, 2, s0}? No, 0->1,2,s0 so deleting N^+[3]={3,0,s3a,s3b} creates {1,2,s0} (3 sources), E(3)={0,s3a,s3b,3,s1a,s1b,s2a,s2b}...
        // What if EVERY core vertex has 2 sinks?! Then core is 1-regular (cycle), so d^+_core = 1, only 2 sink sources!
        // What if EVERY core vertex has 1 sink and 2 core out-neighbors?! Then deleting N^+[v] deletes 2 core vertices, creating ONLY 2 sink sources!
        cout << "  (Structural insight: in Delta^+<=3, a core vertex with a(v) core-outs & b(v) sinks has a(v)+b(v)<=3!)" << endl;
    }
}

// Part 2: On alpha<=2 digraphs, test:
// (A) For every alpha<=2 digraph, what is the LP value of ALL QKs (Plain WLQK) vs M-Completion QKs?
// (B) Test "Restricted Bipartisan Game" on V_QK, or "Modified Bipartisan Game" where we test
//     whether there exists a strategy p supported on V_QK beating ALL v in V!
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

void test_alpha2_mechanisms() {
    cout << "=== Part 2: Testing alpha<=2 Bipartisan Game Mechanisms ===" << endl;
    mt19937 rng(9999);
    for (int n : {6, 8, 10}) {
        int total = 0, unb_p_ok = 0, vqk_bipartisan_ok = 0, pair_game_ok = 0;
        int u_in_no_qk_in_supp = 0;
        double min_all_qk_wlqk = 1.0;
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
            // Find all QKs (size 1 or 2 since alpha <= 2)
            vector<u32> qks;
            vector<u32> qk_cov;
            u32 in_some_qk = 0;
            for (int u = 0; u < n; u++) {
                if (out2[u] == full) {
                    qks.push_back(1u << u);
                    qk_cov.push_back((1u << u) | out[u]);
                    in_some_qk |= (1u << u);
                }
            }
            for (int u = 0; u < n; u++) {
                for (int v = u + 1; v < n; v++) {
                    if (((out[u] | in[u]) >> v) & 1) continue;
                    if ((out2[u] | out2[v]) == full) {
                        qks.push_back((1u << u) | (1u << v));
                        qk_cov.push_back((1u << u) | out[u] | (1u << v) | out[v]);
                        in_some_qk |= (1u << u) | (1u << v);
                    }
                }
            }
            // Check 1: Does there exist a probability dist p on V_QK such that for ALL v in V,
            // p(N^-[v]) + 0.5 p(M(v)) >= 0.5? (i.e. bipartisan opt p supported on V_QK!)
            {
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
                vector<double> c(n, 0.0);
                for (int u = 0; u < n; u++) if ((in_some_qk >> u) & 1) c[u] = 1.0;
                Simplex lp(A, b, c);
                vector<double> p;
                if (lp.Solve(p) >= 1.0 - 1e-6) vqk_bipartisan_ok++;
            }
            // Check 2: Test the EXACT 2-vertex / 1-vertex QK LP value (Plain WLQK)!
            {
                int k = qks.size();
                // Maximize t s.t. sum_j x_j I(v in N^+[Q_j]) >= t, sum x_j = 1, x >= 0
                // Variables: x_0..x_{k-1}, t
                vector<vector<double>> A(n + 2, vector<double>(k + 1, 0.0));
                vector<double> b(n + 2, 0.0);
                for (int v = 0; v < n; v++) {
                    for (int j = 0; j < k; j++) if ((qk_cov[j] >> v) & 1) A[v][j] = -1.0;
                    A[v][k] = 1.0;
                }
                for (int j = 0; j < k; j++) { A[n][j] = 1.0; A[n + 1][j] = -1.0; }
                b[n] = 1.0; b[n + 1] = -1.0;
                vector<double> c(k + 1, 0.0);
                c[k] = 1.0;
                Simplex lp(A, b, c);
                vector<double> x;
                double val = lp.Solve(x);
                if (val < min_all_qk_wlqk) min_all_qk_wlqk = val;
            }
        }
        cout << "  [n=" << n << "] tested=" << total
             << " vqk_bipartisan_ok=" << vqk_bipartisan_ok
             << " min_all_qk_wlqk=" << min_all_qk_wlqk << endl;
    }
}

int main() {
    test_structured_delta_plus_3();
    test_alpha2_mechanisms();
    return 0;
}
