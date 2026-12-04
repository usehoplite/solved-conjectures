#include <bits/stdc++.h>
using namespace std;

// Tiny two-phase / big-M simplex solver for:
// minimize c^T x subject to A x <= b, x >= 0
// Here we want: given constraints a_i^T w <= 0 (for Phi(v)<=Phi(vs), etc.)
// and q_j^T w <= t, sum w = 1, w >= 0, minimize t.
// Rewrite as: sum_{k=0}^{n-1} w_k = 1, w_k >= 0,
// Substitute w_{n-1} = 1 - sum_{k=0}^{n-2} w_k? No, standard simplex with slack variables is 30 lines!
// Even simpler: use standard simplex on max (-t) with equality sum w = 1 via two inequalities <= 1 and >= 1,
// or just maximize (1 - 2*t) with w >= 0, sum w <= 1, -sum w <= -1!

struct Simplex {
    int m, n;
    vector<int> B, N;
    vector<vector<double>> D;

    Simplex(const vector<vector<double>>& A, const vector<double>& b, const vector<double>& c)
        : m(b.size()), n(c.size()), B(m), N(n + 1), D(m + 2, vector<double>(n + 2)) {
        for (int i = 0; i < m; i++) {
            for (int j = 0; j < n; j++) D[i][j] = A[i][j];
            B[i] = n + i;
            D[i][n] = -1;
            D[i][n + 1] = b[i];
        }
        for (int j = 0; j < n; j++) { N[j] = j; D[m][j] = -c[j]; }
        N[n] = -1; D[m + 1][n] = 1;
    }

    void pivot(int r, int s) {
        double inv = 1.0 / D[r][s];
        for (int i = 0; i < m + 2; i++) if (i != r)
            for (int j = 0; j < n + 2; j++) if (j != s)
                D[i][j] -= D[r][j] * D[i][s] * inv;
        for (int j = 0; j < n + 2; j++) if (j != s) D[r][j] *= inv;
        for (int i = 0; i < m + 2; i++) if (i != r) D[i][s] *= -inv;
        D[r][s] = inv;
        swap(B[r], N[s]);
    }

    bool simplex(int phase) {
        int x = phase == 1 ? m + 1 : m;
        int iters = 0;
        while (++iters < 2000) {
            int s = -1;
            for (int j = 0; j <= n; j++) {
                if (phase == 2 && N[j] == -1) continue;
                if (s == -1 || D[x][j] < D[x][s] - 1e-11 || (fabs(D[x][j] - D[x][s]) <= 1e-11 && N[j] < N[s])) s = j;
            }
            if (D[x][s] >= -1e-9) return true;
            int r = -1;
            for (int i = 0; i < m; i++) {
                if (D[i][s] <= 1e-9) continue;
                if (r == -1 || D[i][n + 1] / D[i][s] < D[r][n + 1] / D[r][s] - 1e-11 ||
                    (fabs(D[i][n + 1] / D[i][s] - D[r][n + 1] / D[r][s]) <= 1e-11 && B[i] < B[r])) r = i;
            }
            if (r == -1) return false;
            pivot(r, s);
        }
        return false;
    }

    double solve(vector<double>& x) {
        int r = 0;
        for (int i = 1; i < m; i++) if (D[i][n + 1] < D[r][n + 1]) r = i;
        if (D[r][n + 1] < -1e-9) {
            pivot(r, n);
            if (!simplex(1) || D[m + 1][n + 1] < -1e-8) return -1e18;
            for (int i = 0; i < m; i++) if (B[i] == -1) {
                int s = -1;
                for (int j = 0; j <= n; j++)
                    if (s == -1 || D[i][j] < D[i][s] - 1e-11 || (fabs(D[i][j] - D[i][s]) <= 1e-11 && N[j] < N[s])) s = j;
                pivot(i, s);
            }
        }
        if (!simplex(2)) return 1e18;
        x.assign(n, 0);
        for (int i = 0; i < m; i++) if (B[i] < n) x[B[i]] = D[i][n + 1];
        return D[m][n + 1];
    }
};

static const int MAXN = 12;
struct Digraph { int n; uint32_t out[MAXN], in[MAXN]; };
inline uint32_t out_mask(const Digraph& g, uint32_t s) {
    uint32_t r = 0; while (s) { int u = __builtin_ctz(s); s &= s-1; r |= g.out[u]; } return r;
}
bool has_alpha_gt_2(const Digraph& g) {
    uint32_t full = (1u << g.n) - 1;
    for (int i = 0; i < g.n; ++i) {
        uint32_t ni = full & ~(g.out[i] | g.in[i] | (1u<<i));
        for (uint32_t m1 = ni >> (i+1); m1; m1 &= m1-1) {
            int j = i + 1 + __builtin_ctz(m1);
            if ((ni & ~(g.out[j] | g.in[j] | (1u<<j))) >> (j+1)) return true;
        }
    }
    return false;
}
bool is_qk(const Digraph& g, uint32_t q) {
    uint32_t oq = out_mask(g, q);
    if (oq & q) return false;
    return (q | oq | out_mask(g, oq)) == ((1u << g.n) - 1);
}

pair<double, vector<double>> check_lp(const Digraph& g, int& out_vs, int& out_us, uint32_t& out_B) {
    int n = g.n;
    uint32_t full = (1u << n) - 1;
    vector<uint32_t> qks;
    uint32_t in_qk = 0, qkp[MAXN] = {};
    for (int i = 0; i < n; ++i) {
        if (is_qk(g, 1u<<i)) { qks.push_back(1u<<i); in_qk |= 1u<<i; }
        for (int j = i + 1; j < n; ++j)
            if (!((g.out[i]>>j)&1) && !((g.out[j]>>i)&1)) {
                uint32_t p = (1u<<i)|(1u<<j);
                if (is_qk(g, p)) { qks.push_back(p); in_qk |= p; qkp[i]|=1u<<j; qkp[j]|=1u<<i; }
            }
    }
    vector<vector<double>> phi_vec(n, vector<double>(n, 0.0));
    for (int i = 0; i < n; ++i) {
        uint32_t m1 = (1u<<i) | g.out[i], Mv = full & ~(g.out[i]|g.in[i]|(1u<<i));
        for (int k = 0; k < n; ++k) {
            if ((m1>>k)&1) phi_vec[i][k] += 1.0;
            if ((Mv>>k)&1) phi_vec[i][k] += 0.5;
        }
    }
    vector<vector<double>> phi_rows;
    for (int i = 0; i < n; ++i) if ((in_qk>>i)&1) {
        vector<double> row(n + 1, 0.0);
        uint32_t m1 = (1u<<i) | g.out[i], m2 = qkp[i];
        for (int k = 0; k < n; ++k) {
            if ((m1>>k)&1) row[k] += 1.0;
            if ((m2>>k)&1) row[k] += 0.5;
        }
        row[n] = -1.0; // <= t
        phi_rows.push_back(row);
    }

    double best_t = 1.0;
    vector<double> best_w;
    for (int vs = 0; vs < n; ++vs) {
        uint32_t Mv = full & ~(g.out[vs]|g.in[vs]|(1u<<vs));
        vector<int> us_list;
        if (Mv) { for (int u = 0; u < n; ++u) if ((Mv>>u)&1) us_list.push_back(u); }
        else us_list.push_back(-1);

        for (int us : us_list) {
            uint32_t Is = (us == -1) ? (1u<<vs) : ((1u<<vs)|(1u<<us));
            uint32_t B = full & ~(Is | out_mask(g, Is) | out_mask(g, out_mask(g, Is)));
            if (!B) continue;
            bool has2 = false;
            for (int i = 0; i < n && !has2; ++i) if ((B>>i)&1)
                for (int j = i + 1; j < n && !has2; ++j) if ((B>>j)&1)
                    if (!((g.out[i]>>j)&1) && !((g.out[j]>>i)&1)) {
                        uint32_t ob = (g.out[i]|g.out[j]) & B;
                        if ((((1u<<i)|(1u<<j)) | ob | (out_mask(g, ob) & B)) == B) has2 = true;
                    }
            if (has2) continue;

            // Maximize (-t) subject to A x <= b, x = (w_0..w_{n-1}, t) >= 0
            vector<vector<double>> A;
            vector<double> b;
            // sum w <= 1 and -sum w <= -1
            vector<double> s1(n+1, 1.0); s1[n] = 0.0; A.push_back(s1); b.push_back(1.0);
            vector<double> s2(n+1, -1.0); s2[n] = 0.0; A.push_back(s2); b.push_back(-1.0);
            for (int v = 0; v < n; ++v) if (v != vs) {
                vector<double> row(n+1, 0.0);
                for (int k = 0; k < n; ++k) row[k] = phi_vec[v][k] - phi_vec[vs][k];
                A.push_back(row); b.push_back(0.0);
            }
            if (us != -1) {
                uint32_t mus = ((1u<<us)|g.out[us]) & Mv;
                for (int u : us_list) if (u != us) {
                    uint32_t mu = ((1u<<u)|g.out[u]) & Mv;
                    vector<double> row(n+1, 0.0);
                    for (int k = 0; k < n; ++k) {
                        if ((mu>>k)&1) row[k] += 1.0;
                        if ((mus>>k)&1) row[k] -= 1.0;
                    }
                    A.push_back(row); b.push_back(0.0);
                }
            }
            for (auto& r : phi_rows) { A.push_back(r); b.push_back(0.0); }
            for (uint32_t q : qks) if (q & B) {
                vector<double> row(n+1, 0.0);
                uint32_t m = q | out_mask(g, q);
                for (int k = 0; k < n; ++k) if ((m>>k)&1) row[k] = 1.0;
                row[n] = -1.0;
                A.push_back(row); b.push_back(0.0);
            }
            vector<double> c(n+1, 0.0); c[n] = -1.0; // maximize -t => minimize t
            Simplex sp(A, b, c);
            vector<double> x;
            double val = sp.solve(x);
            if (val > -1e17 && val < 1e17) {
                double t = -val;
                if (t < best_t - 1e-7) {
                    best_t = t;
                    best_w.assign(x.begin(), x.begin() + n);
                    out_vs = vs; out_us = us; out_B = B;
                    if (best_t < 0.499) return {best_t, best_w};
                }
            }
        }
    }
    return {best_t, best_w};
}

int main() {
    mt19937_64 rng(1672026ULL);
    auto t0 = chrono::steady_clock::now();
    int checked = 0, breaks = 0;
    double min_t = 1.0;
    for (int it = 0; it < 50000; ++it) {
        if (chrono::duration_cast<chrono::seconds>(chrono::steady_clock::now() - t0).count() >= 18) break;
        int n = 6 + (it % 5); // 6..10
        Digraph g{}; g.n = n;
        int a = n / 2;
        bool digon = (it % 4 == 0);
        int pct = 25 + (rng() % 50);
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j) {
                if (i < a && j >= a && (int)(rng() % 100) < pct) continue;
                int r = rng() % (digon ? 8 : 2);
                if (digon && r == 0) { g.out[i]|=1u<<j; g.in[j]|=1u<<i; g.out[j]|=1u<<i; g.in[i]|=1u<<j; }
                else if (r & 1) { g.out[i]|=1u<<j; g.in[j]|=1u<<i; }
                else { g.out[j]|=1u<<i; g.in[i]|=1u<<j; }
            }
        if (has_alpha_gt_2(g)) continue;
        checked++;
        int vs=-1, us=-1; uint32_t B=0;
        auto [t, w] = check_lp(g, vs, us, B);
        if (t < min_t - 1e-7) {
            min_t = t;
            cout << "it=" << it << " n=" << n << " min_t=" << fixed << setprecision(6) << min_t
                 << " vs=" << vs << " us=" << us << " B=" << B << "\n";
            if (t < 0.499) {
                breaks++;
                cout << "  BREAK! w=[";
                for (int i = 0; i < n; ++i) cout << (i?",":"") << w[i];
                cout << "]\n  arcs=[";
                bool f=true;
                for (int i=0;i<n;++i) for(int j=0;j<n;++j) if((g.out[i]>>j)&1){cout<<(f?"":",")<<"("<<i<<","<<j<<")";f=false;}
                cout << "]\n";
                if (breaks >= 3) break;
            }
        }
    }
    cout << "DONE checked=" << checked << " min_t=" << fixed << setprecision(6) << min_t << " breaks=" << breaks << "\n";
    return 0;
}
