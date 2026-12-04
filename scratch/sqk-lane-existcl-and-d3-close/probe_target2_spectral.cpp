#include <bits/stdc++.h>
using namespace std;

// Test for B-covered-irreducible alpha<=2 Delta(D_bar)<=3 digraphs:
// 1. Can B(u) subseteq T ever occur?
// 2. For the blocker-averaged test vector lambda_x = w_x + sum_{u in T} w_u beta_u(x)
//    (with beta_u uniform on representative blockers in B(u) cap S_ok, or all of B(u) cap S_ok):
//    Compute lambda_max(N) where N_ij = max(0, -H_ij) (H = Q + Q^T, diag(H) = 1)!
//    If lambda_max(N) <= 1, then w^T H w >= w^T (I - N) w >= 0 for ALL w >= 0 => V x S_ok >= 1/2!

struct Digraph {
    int n;
    uint32_t out[20], in[20];
    Digraph(int n_ = 0) : n(n_) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    void set_arc(int u, int v, bool val) {
        if (u == v) return;
        if (val) { out[u] |= (1u << v); in[v] |= (1u << u); }
        else { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    }
    void orient(int u, int v) { set_arc(u, v, true); set_arc(v, u, false); }
    void nonedge(int u, int v) { set_arc(u, v, false); set_arc(v, u, false); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    uint32_t M(int u) const { return ((1u << n) - 1u) & ~(out[u] | in[u] | (1u << u)); }
};

struct Info {
    bool alpha2;
    int max_dbar, bcov;
    uint32_t T, Sok, B[20], M[20];
    int mqk[20];
    bool Bu_sub_T;
    double lmax_N;
    double max_row_N;
};

// Power iteration for largest eigenvalue of symmetric nonnegative matrix N (size n x n)
double spectral_radius(const vector<vector<double>>& N) {
    int n = N.size();
    vector<double> x(n, 1.0 / sqrt(max(1, n)));
    double lam = 0.0;
    for (int it = 0; it < 80; ++it) {
        vector<double> y(n, 0.0);
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                y[i] += N[i][j] * x[j];
        double norm = 0.0;
        for (double v : y) norm += v * v;
        norm = sqrt(norm);
        if (norm < 1e-12) return 0.0;
        lam = norm;
        for (int i = 0; i < n; ++i) x[i] = y[i] / norm;
    }
    return lam;
}

Info eval(const Digraph& D, bool compute_N = false) {
    Info I{}; I.alpha2 = true;
    int n = D.n; uint32_t full = (1u << n) - 1u;
    for (int u = 0; u < n; ++u) {
        I.M[u] = D.M(u);
        I.max_dbar = max(I.max_dbar, (int)__builtin_popcount(I.M[u]));
        uint32_t m = I.M[u];
        while (m) { int x = __builtin_ctz(m); m &= m - 1; if (I.M[u] & D.M(x)) I.alpha2 = false; }
    }
    for (int u = 0; u < n; ++u) {
        uint32_t n2 = (1u << u) | D.out[u], t = D.out[u];
        while (t) { int v = __builtin_ctz(t); t &= t - 1; n2 |= D.out[v]; }
        I.B[u] = full & ~(n2 | I.M[u]);
        bool bc = false; uint32_t bt = I.B[u];
        while (bt) { int b = __builtin_ctz(bt); bt &= bt - 1; if ((I.M[u] & D.in[b]) == 0) { bc = true; break; } }
        if (bc) I.bcov++;
        uint32_t Mu = I.M[u];
        if (Mu == 0) { I.mqk[u] = (I.B[u] == 0 ? 1 : 0); if (I.B[u] != 0) I.T |= (1u << u); }
        else {
            uint32_t mq = 0, mt = Mu;
            while (mt) {
                int m = __builtin_ctz(mt); mt &= mt - 1;
                uint32_t r2 = n2 | (1u << m) | D.out[m], om = D.out[m];
                while (om) { int y = __builtin_ctz(om); om &= om - 1; r2 |= D.out[y]; }
                if (r2 == full) mq |= (1u << m);
            }
            I.mqk[u] = __builtin_popcount(mq);
            bool ok = false; uint32_t t1 = mq;
            while (t1 && !ok) {
                int m1 = __builtin_ctz(t1); t1 &= t1 - 1;
                uint32_t c1 = Mu & ((1u << m1) | D.out[m1]);
                if (c1 == Mu) { ok = true; break; }
                uint32_t t2 = t1;
                while (t2) {
                    int m2 = __builtin_ctz(t2); t2 &= t2 - 1;
                    if ((c1 | (Mu & ((1u << m2) | D.out[m2]))) == Mu) { ok = true; break; }
                }
            }
            if (!ok) I.T |= (1u << u);
        }
    }
    I.Sok = full & ~I.T;
    uint32_t tt = I.T;
    while (tt) {
        int u = __builtin_ctz(tt); tt &= tt - 1;
        if ((I.B[u] & I.Sok) == 0) I.Bu_sub_T = true;
    }
    I.lmax_N = 0.0; I.max_row_N = 0.0;
    if (compute_N && !I.Bu_sub_T && I.T != 0) {
        auto F = [&](int v, int x) -> double {
            if (v == x || D.has_arc(x, v)) return 1.0;
            if ((I.M[x] >> v) & 1u) return 0.5;
            return 0.0;
        };
        // Build representative blockers for each u in T:
        // Pick up to 1 blocker in B(u) cap Sok for each distinct in-neighbor m in M(u) (or all of B(u) cap Sok if uniform)
        vector<vector<pair<int, double>>> beta(n);
        for (int u = 0; u < n; ++u) if ((I.T >> u) & 1u) {
            uint32_t bs = I.B[u] & I.Sok;
            // Group by unique in-neighbor in M(u) if |M(u) cap N^-(b)| == 1
            vector<int> chosen;
            uint32_t seen_m = 0;
            uint32_t t = bs;
            while (t) {
                int b = __builtin_ctz(t); t &= t - 1;
                uint32_t inm = I.M[u] & D.in[b];
                if (__builtin_popcount(inm) == 1 && !(seen_m & inm)) {
                    chosen.push_back(b);
                    seen_m |= inm;
                }
            }
            if (chosen.empty()) {
                t = bs;
                while (t) { int b = __builtin_ctz(t); t &= t - 1; chosen.push_back(b); }
            }
            for (int b : chosen) beta[u].push_back({b, 1.0 / chosen.size()});
        }
        vector<vector<double>> Q(n, vector<double>(n, 0.0));
        for (int v = 0; v < n; ++v) {
            for (int u = 0; u < n; ++u) {
                if ((I.Sok >> u) & 1u) Q[v][u] = F(v, u) - 0.5;
                else {
                    double s = 0.0;
                    for (auto [b, prob] : beta[u]) s += prob * (F(v, b) - 0.5);
                    Q[v][u] = s;
                }
            }
        }
        vector<vector<double>> N(n, vector<double>(n, 0.0));
        for (int i = 0; i < n; ++i) {
            double rs = 0.0;
            for (int j = 0; j < n; ++j) {
                if (i == j) continue;
                double hij = Q[i][j] + Q[j][i];
                if (hij < 0) { N[i][j] = -hij; rs += -hij; }
            }
            I.max_row_N = max(I.max_row_N, rs);
        }
        I.lmax_N = spectral_radius(N);
    }
    return I;
}

int main() {
    mt19937_64 rng(2026120499ULL);

    // 1. Check spectral radius on our 4 explicit witnesses
    vector<pair<string, pair<int, vector<pair<int,int>>>>> wits = {
        {"nonedge_T_n12", {12, {{0,4},{0,6},{1,3},{1,6},{1,9},{2,1},{2,4},{2,6},{2,7},{2,8},{2,9},{3,2},{3,4},{3,6},{3,9},{3,11},{4,5},{4,6},{4,8},{4,9},{5,0},{5,3},{5,7},{5,11},{6,2},{6,4},{6,5},{6,10},{7,0},{7,1},{7,2},{7,3},{7,5},{7,6},{7,9},{8,0},{8,1},{8,3},{8,6},{8,7},{8,10},{9,0},{9,1},{9,3},{9,5},{10,0},{10,1},{10,2},{10,4},{10,5},{10,7},{10,8},{10,9},{11,0},{11,1},{11,2},{11,4},{11,6},{11,9},{11,10}}}},
        {"Bu_T_n11", {11, {{0,5},{0,7},{1,2},{1,4},{1,6},{2,3},{2,4},{2,6},{2,7},{2,8},{3,1},{3,5},{3,10},{4,0},{4,1},{4,3},{5,3},{5,7},{6,0},{6,3},{6,5},{6,8},{7,1},{7,2},{7,3},{7,6},{7,9},{8,0},{8,1},{8,2},{8,4},{8,5},{8,6},{8,7},{8,10},{9,0},{9,1},{9,3},{9,4},{9,5},{9,6},{9,10},{10,0},{10,2},{10,4},{10,5},{10,7},{10,9}}}},
        {"Mb_T_n10", {10, {{0,4},{0,6},{0,7},{0,8},{0,9},{1,2},{1,3},{1,4},{1,5},{1,7},{1,8},{1,9},{2,3},{3,6},{3,7},{3,8},{4,2},{4,3},{5,0},{5,1},{5,6},{6,0},{6,2},{6,3},{6,7},{6,9},{7,2},{7,5},{8,4},{8,5},{8,7},{9,2},{9,3},{9,4},{9,5},{9,8}}}},
        {"mqk1_n8", {8, {{1,0},{1,2},{1,4},{2,0},{2,4},{2,6},{2,7},{3,1},{3,2},{3,5},{3,6},{4,0},{4,2},{4,3},{4,7},{5,2},{5,4},{5,7},{6,0},{6,1},{6,4},{6,5},{6,7},{7,3}}}}
    };
    cout << "=== Spectral radius lambda_max(N) on 4 explicit witnesses ===\n";
    vector<Digraph> seeds;
    for (auto& [name, pr] : wits) {
        Digraph D(pr.first);
        for (auto [u,v] : pr.second) D.set_arc(u, v, true);
        Info I = eval(D, true);
        cout << "  " << name << ": lmax(N)=" << fixed << setprecision(5) << I.lmax_N
             << ", max_row_N=" << I.max_row_N << ", Bu_sub_T=" << I.Bu_sub_T << "\n";
        seeds.push_back(D);
    }

    // 2. SA maximizing lmax(N) (and checking Bu_sub_T) across B-covered-irreducible Delta<=3 alpha<=2!
    cout << "\n=== SA maximizing lambda_max(N) on B-cov-irred Delta<=3 alpha<=2 ===\n";
    double global_max_lmax = 0.0;
    int bu_sub_t_hits = 0, valid_tested = 0, gt1_hits = 0;
    Digraph worstD;
    for (int sidx = 0; sidx < (int)seeds.size(); ++sidx) {
        int n = seeds[sidx].n;
        for (int r = 0; r < 50; ++r) {
            Digraph D = seeds[sidx];
            Info cur = eval(D, true);
            double curVal = cur.lmax_N;
            double temp = 0.05;
            for (int step = 0; step < 600; ++step) {
                Digraph nD = D;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                int op = rng() % 3;
                if (op == 0) nD.set_arc(u, v, !nD.has_arc(u, v));
                else if (op == 1) { bool h = nD.has_arc(u,v); nD.set_arc(u,v,!h); nD.set_arc(v,u,h); }
                else nD.orient(u, v);
                Info nI = eval(nD, false);
                if (!nI.alpha2 || nI.max_dbar > 3 || nI.bcov > 0 || nI.T == 0) continue;
                valid_tested++;
                if (nI.Bu_sub_T) { bu_sub_t_hits++; continue; }
                nI = eval(nD, true);
                if (nI.lmax_N > 1.0 + 1e-9) gt1_hits++;
                if (nI.lmax_N > global_max_lmax) { global_max_lmax = nI.lmax_N; worstD = nD; }
                if (nI.lmax_N >= curVal || uniform_real_distribution<double>(0,1)(rng) < exp((nI.lmax_N - curVal)/temp)) {
                    D = nD; cur = nI; curVal = nI.lmax_N;
                }
                temp *= 0.995;
            }
        }
    }
    cout << "Valid tested: " << valid_tested << ", Bu_sub_T hits: " << bu_sub_t_hits
         << ", lmax(N) > 1 hits: " << gt1_hits << ", global_max_lmax(N) = " << fixed << setprecision(5) << global_max_lmax << "\n";
    return 0;
}
