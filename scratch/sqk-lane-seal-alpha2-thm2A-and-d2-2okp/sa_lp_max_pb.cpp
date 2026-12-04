#include <bits/stdc++.h>
using namespace std;

struct Simplex {
    int m, n;
    vector<int> B, N;
    vector<vector<double>> D;
    Simplex(const vector<vector<double>>& A, const vector<double>& b, const vector<double>& c)
        : m(b.size()), n(c.size()), B(m), N(n + 1), D(m + 2, vector<double>(n + 2)) {
        for (int i = 0; i < m; i++) {
            for (int j = 0; j < n; j++) D[i][j] = A[i][j];
            B[i] = n + i; D[i][n] = -1; D[i][n + 1] = b[i];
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
        D[r][s] = inv; swap(B[r], N[s]);
    }
    bool simplex(int phase) {
        int x = phase == 1 ? m + 1 : m, iters = 0;
        while (++iters < 1500) {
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

static const int MAXN = 13;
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
    int n = g.n; uint32_t full = (1u << n) - 1;
    vector<uint32_t> qks; uint32_t in_qk = 0, qkp[MAXN] = {};
    for (int i = 0; i < n; ++i) {
        if (is_qk(g, 1u<<i)) { qks.push_back(1u<<i); in_qk |= 1u<<i; }
        for (int j = i + 1; j < n; ++j)
            if (!((g.out[i]>>j)&1) && !((g.out[j]>>i)&1)) {
                uint32_t p = (1u<<i)|(1u<<j);
                if (is_qk(g, p)) { qks.push_back(p); in_qk |= p; qkp[i]|=1u<<j; qkp[j]|=1u<<i; }
            }
    }
    vector<vector<double>> phi_vec(n, vector<double>(n, 0.0)), phi_rows;
    for (int i = 0; i < n; ++i) {
        uint32_t m1 = (1u<<i) | g.out[i], Mv = full & ~(g.out[i]|g.in[i]|(1u<<i));
        for (int k = 0; k < n; ++k) {
            if ((m1>>k)&1) phi_vec[i][k] += 1.0;
            if ((Mv>>k)&1) phi_vec[i][k] += 0.5;
        }
        if ((in_qk>>i)&1) {
            vector<double> row(n+1, 0.0);
            for (int k = 0; k < n; ++k) {
                if ((m1>>k)&1) row[k] += 1.0;
                if ((qkp[i]>>k)&1) row[k] += 0.5;
            }
            row[n] = -1.0; phi_rows.push_back(row);
        }
    }
    double best_t = 1.0; vector<double> best_w;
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
                for (int j = i+1; j < n && !has2; ++j) if ((B>>j)&1)
                    if (!((g.out[i]>>j)&1) && !((g.out[j]>>i)&1)) {
                        uint32_t ob = (g.out[i]|g.out[j]) & B;
                        if ((((1u<<i)|(1u<<j))|ob|(out_mask(g,ob)&B)) == B) has2 = true;
                    }
            if (has2) continue;
            vector<vector<double>> A; vector<double> b;
            vector<double> s1(n+1, 1.0); s1[n]=0; A.push_back(s1); b.push_back(1.0);
            vector<double> s2(n+1, -1.0); s2[n]=0; A.push_back(s2); b.push_back(-1.0);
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
                vector<double> row(n+1, 0.0); uint32_t m = q | out_mask(g, q);
                for (int k = 0; k < n; ++k) if ((m>>k)&1) row[k] = 1.0;
                row[n] = -1.0; A.push_back(row); b.push_back(0.0);
            }
            vector<double> c(n+1, 0.0); c[n] = -1.0;
            Simplex sp(A, b, c); vector<double> x; double val = sp.solve(x);
            if (val > -1e17 && val < 1e17) {
                double t = -val;
                if (t < best_t - 1e-7) {
                    best_t = t; best_w.assign(x.begin(), x.begin() + n);
                    out_vs = vs; out_us = us; out_B = B;
                    if (best_t < 0.499) return {best_t, best_w};
                }
            }
        }
    }
    return {best_t, best_w};
}

int main() {
    mt19937_64 rng(999167ULL);
    auto t0 = chrono::steady_clock::now();
    double min_t = 1.0; int evals = 0, restarts = 0;
    Digraph best_g{}; vector<double> best_w; int bvs=-1, bus=-1; uint32_t bB=0;

    while (chrono::duration_cast<chrono::seconds>(chrono::steady_clock::now() - t0).count() < 16) {
        restarts++;
        int n = 9 + (restarts % 3); // 7..9
        Digraph g{}; g.n = n; int a = n / 2;
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j) {
                if (i < a && j >= a && (rng() % 100) < 40) continue;
                if (rng() & 1) { g.out[i]|=1u<<j; g.in[j]|=1u<<i; }
                else { g.out[j]|=1u<<i; g.in[i]|=1u<<j; }
            }
        if (has_alpha_gt_2(g)) continue;
        int vs=-1, us=-1; uint32_t B=0;
        auto [cur_t, cur_w] = check_lp(g, vs, us, B); evals++;
        if (cur_t < min_t - 1e-7) { min_t = cur_t; best_g = g; best_w = cur_w; bvs=vs; bus=us; bB=B; }
        if (min_t < 0.499) break;
        for (int step = 0; step < 120; ++step) {
            Digraph ng = g;
            int i = rng() % n, j = rng() % (n - 1); if (j >= i) j++;
            int st = (((ng.out[i]>>j)&1)<<1) | ((ng.out[j]>>i)&1);
            int nst = (st + 1 + (rng() % 2)) % 3;
            ng.out[i] &= ~(1u<<j); ng.in[j] &= ~(1u<<i);
            ng.out[j] &= ~(1u<<i); ng.in[i] &= ~(1u<<j);
            if (nst & 2) { ng.out[i]|=1u<<j; ng.in[j]|=1u<<i; }
            if (nst & 1) { ng.out[j]|=1u<<i; ng.in[i]|=1u<<j; }
            if (has_alpha_gt_2(ng)) continue;
            int nvs=-1, nus=-1; uint32_t nB=0;
            auto [nt, nw] = check_lp(ng, nvs, nus, nB); evals++;
            if (nt <= cur_t + 1e-7 || exp((cur_t - nt) / 0.03) > (double)(rng() % 1000000) / 1000000.0) {
                g = ng; cur_t = nt;
                if (cur_t < min_t - 1e-7) { min_t = cur_t; best_g = g; best_w = nw; bvs=nvs; bus=nus; bB=nB; }
                if (min_t < 0.499) break;
            }
        }
        if (min_t < 0.499) break;
    }
    cout << "restarts=" << restarts << " evals=" << evals << " min_t=" << fixed << setprecision(6) << min_t
         << " vs=" << bvs << " us=" << bus << " B=" << bB << "\n";
    if (best_g.n > 0) {
        cout << "  n=" << best_g.n << " w=[";
        for (int i = 0; i < best_g.n; ++i) cout << (i?",":"") << best_w[i];
        cout << "]\n  arcs=[";
        bool f=true;
        for (int i=0;i<best_g.n;++i) for(int j=0;j<best_g.n;++j) if((best_g.out[i]>>j)&1){cout<<(f?"":",")<<"("<<i<<","<<j<<")";f=false;}
        cout << "]\n";
    }
    return 0;
}
