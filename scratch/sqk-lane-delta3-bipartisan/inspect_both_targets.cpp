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

int main() {
    mt19937 rng(20261204);
    int n = 6, found = 0;
    int sf_found = 0;
    for (int trial = 0; trial < 10000 && found < 5; trial++) {
        vector<u32> out, in;
        gen_alpha2(n, (trial % 2 == 1), rng, out, in);
        u32 full = (1u << n) - 1;
        vector<u32> out2(n), Mset(n), Bset(n), Mcov(n);
        bool sf = true;
        for (int u = 0; u < n; u++) {
            if (in[u] == 0) sf = false;
            u32 m = (1u << u) | out[u];
            for (u32 a = out[u]; a; a &= a - 1) m |= out[__builtin_ctz(a)];
            out2[u] = m;
        }
        for (int u = 0; u < n; u++) {
            Mset[u] = full & ~((1u << u) | out[u] | in[u]);
            Bset[u] = in[u] & ~out2[u];
            u32 mc = 0;
            for (u32 m = Mset[u]; m; m &= m - 1) {
                int x = __builtin_ctz(m);
                if ((Bset[u] & ~out2[x]) == 0) mc |= (1u << x);
            }
            Mcov[u] = mc;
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
        vector<double> c2(n, 0.0);
        for (int u = 0; u < n; u++) if (Bset[u] == 0 || Mcov[u] != 0) c2[u] = 1.0;
        Simplex lp2(A, b, c2);
        vector<double> p2;
        double val2 = lp2.Solve(p2);
        if (val2 < 1.0 - 1e-6) {
            found++;
            if (sf) sf_found++;
            cout << "Witness #" << found << " (sf=" << sf << " digons=" << (trial%2) << ") val2=" << val2 << " adj=[";
            for (int i = 0; i < n; i++) cout << out[i] << (i+1<n?",":"");
            cout << "]" << endl;
            for (int u = 0; u < n; u++) {
                if (p2[u] > 1e-6) {
                    cout << "  supp u=" << u << " p=" << p2[u] << " B=" << Bset[u] << " M=" << Mset[u] << " Mcov=" << Mcov[u] << endl;
                }
            }
        }
    }
    cout << "Total found=" << found << " sf_found=" << sf_found << endl;
    return 0;
}
