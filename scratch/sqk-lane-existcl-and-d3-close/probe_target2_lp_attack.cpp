#include <bits/stdc++.h>
using namespace std;

// Fast double-precision simplex for game value of matrix A (rows m x cols k)
// Returns max t s.t. A p >= t, sum p = 1, p >= 0
double game_val(const vector<vector<double>>& A) {
    int m = A.size();
    if (m == 0) return 1.0;
    int k = A[0].size();
    if (k == 0) return 0.0;
    // Dual: max sum x_i s.t. (A+1)^T x <= 1, x >= 0
    // Tableau: (k+1) x (m + k + 1)
    int cols = m + k;
    vector<vector<double>> tab(k + 1, vector<double>(cols + 1, 0.0));
    for (int j = 0; j < k; ++j) {
        for (int i = 0; i < m; ++i) tab[j][i] = A[i][j] + 1.0;
        tab[j][m + j] = 1.0;
        tab[j][cols] = 1.0;
    }
    for (int i = 0; i < m; ++i) tab[k][i] = -1.0;

    for (int iter = 0; iter < 500; ++iter) {
        int enter = -1;
        double best_c = -1e-10;
        for (int c = 0; c < cols; ++c) {
            if (tab[k][c] < best_c) { best_c = tab[k][c]; enter = c; }
        }
        if (enter == -1) break;
        int leave = -1;
        double best_r = 1e18;
        for (int r = 0; r < k; ++r) {
            if (tab[r][enter] > 1e-10) {
                double ratio = tab[r][cols] / tab[r][enter];
                if (ratio < best_r) { best_r = ratio; leave = r; }
            }
        }
        if (leave == -1) return 0.0;
        double piv = tab[leave][enter];
        for (int c = 0; c <= cols; ++c) tab[leave][c] /= piv;
        for (int r = 0; r <= k; ++r) {
            if (r == leave) continue;
            double f = tab[r][enter];
            if (fabs(f) < 1e-14) continue;
            for (int c = 0; c <= cols; ++c) tab[r][c] -= f * tab[leave][c];
        }
    }
    double opt = tab[k][cols];
    return (opt > 1e-12) ? (1.0 / opt - 1.0) : 0.0;
}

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
    int max_dbar;
    int bcov;
    uint32_t T, Sok;
    uint32_t B[20], M[20];
    int mqk[20];
    bool nonedge_T, Mb_T, Bu_T;
    double lp_val;
};

Info eval(const Digraph& D, bool compute_lp = false) {
    Info I{};
    I.alpha2 = true;
    int n = D.n;
    uint32_t full = (1u << n) - 1u;
    for (int u = 0; u < n; ++u) {
        I.M[u] = D.M(u);
        I.max_dbar = max(I.max_dbar, (int)__builtin_popcount(I.M[u]));
        uint32_t m = I.M[u];
        while (m) {
            int x = __builtin_ctz(m); m &= m - 1;
            if (I.M[u] & D.M(x)) I.alpha2 = false;
        }
    }
    for (int u = 0; u < n; ++u) {
        uint32_t n2 = (1u << u) | D.out[u];
        uint32_t t = D.out[u];
        while (t) { int v = __builtin_ctz(t); t &= t - 1; n2 |= D.out[v]; }
        I.B[u] = full & ~(n2 | I.M[u]);
        bool bc = false;
        uint32_t bt = I.B[u];
        while (bt) { int b = __builtin_ctz(bt); bt &= bt - 1; if ((I.M[u] & D.in[b]) == 0) { bc = true; break; } }
        if (bc) I.bcov++;
        uint32_t Mu = I.M[u];
        if (Mu == 0) {
            I.mqk[u] = (I.B[u] == 0 ? 1 : 0);
            if (I.B[u] != 0) I.T |= (1u << u);
        } else {
            uint32_t mq = 0, mt = Mu;
            while (mt) {
                int m = __builtin_ctz(mt); mt &= mt - 1;
                uint32_t r2 = n2 | (1u << m) | D.out[m];
                uint32_t om = D.out[m];
                while (om) { int y = __builtin_ctz(om); om &= om - 1; r2 |= D.out[y]; }
                if (r2 == full) mq |= (1u << m);
            }
            I.mqk[u] = __builtin_popcount(mq);
            bool ok = false;
            uint32_t t1 = mq;
            while (t1 && !ok) {
                int m1 = __builtin_ctz(t1); t1 &= t1 - 1;
                uint32_t c1 = Mu & ((1u << m1) | D.out[m1]);
                if (c1 == Mu) { ok = true; break; }
                uint32_t t2 = t1;
                while (t2) {
                    int m2 = __builtin_ctz(t2); t2 &= t2 - 1;
                    uint32_t c2 = Mu & ((1u << m2) | D.out[m2]);
                    if ((c1 | c2) == Mu) { ok = true; break; }
                }
            }
            if (!ok) I.T |= (1u << u);
        }
    }
    I.Sok = full & ~I.T;
    uint32_t tt = I.T;
    while (tt) {
        int u = __builtin_ctz(tt); tt &= tt - 1;
        if (I.M[u] & I.T) I.nonedge_T = true;
        if (I.B[u] & I.T) I.Bu_T = true;
        uint32_t bt = I.B[u];
        while (bt) { int b = __builtin_ctz(bt); bt &= bt - 1; if (I.M[b] & I.T) I.Mb_T = true; }
    }
    I.lp_val = 1.0;
    if (compute_lp && I.Sok != 0) {
        vector<int> sverts;
        for (int i = 0; i < n; ++i) if ((I.Sok >> i) & 1u) sverts.push_back(i);
        vector<vector<double>> A(n, vector<double>(sverts.size(), 0.0));
        for (int j = 0; j < (int)sverts.size(); ++j) {
            int u = sverts[j];
            for (int v = 0; v < n; ++v) {
                if (v == u || D.has_arc(u, v)) A[v][j] = 1.0;
                else if ((I.M[u] >> v) & 1u) A[v][j] = 0.5;
            }
        }
        I.lp_val = game_val(A);
    }
    return I;
}

int main() {
    mt19937_64 rng(123456789ULL);

    // 1. Search specifically for M(b) cap T != empty with b in B(u) cap S_ok (free non-edges!)
    cout << "=== Search for M(b) cap T != empty (free non-edges, n=10..13) ===\n";
    bool found_MbT = false;
    Digraph MbT_D;
    for (int n : {10, 11, 12, 13}) {
        if (found_MbT) break;
        for (int r = 0; r < 200 && !found_MbT; ++r) {
            Digraph D(n);
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (rng() & 1) D.orient(i, j); else D.orient(j, i);
            // Plant u0=0 (M={1,2,3}), u1=4 (M={5,6,7}), and try to make 5 in B(0) (so 4 in M(5) cap T!)
            D.nonedge(0,1); D.nonedge(0,2); D.nonedge(0,3);
            D.orient(1,2); D.orient(2,3); D.orient(3,1);
            D.nonedge(4,5); D.nonedge(4,6); D.nonedge(4,7);
            D.orient(5,6); D.orient(6,7); D.orient(7,5);
            D.orient(5, 0);
            Info cur = eval(D, false);
            auto sc = [&](const Info& I) {
                double s = -25.0 * I.bcov - 100.0 * (!I.alpha2) - 50.0 * max(0, I.max_dbar - 3);
                if (I.T & 1u) s += 30;
                if (I.T & 16u) s += 30;
                if (I.B[0] & (1u << 5)) s += 25;
                if (I.Mb_T) s += 200;
                s -= 7.0 * (I.mqk[0] + I.mqk[4]);
                return s;
            };
            double curS = sc(cur);
            double temp = 4.0;
            for (int step = 0; step < 1800; ++step) {
                if (cur.alpha2 && cur.max_dbar <= 3 && cur.bcov == 0 && cur.Mb_T) {
                    Info fullI = eval(D, true);
                    cout << "FOUND M(b) cap T != empty! n=" << n << " |T|=" << __builtin_popcount(fullI.T)
                         << " LP=" << fixed << setprecision(6) << fullI.lp_val << "\n";
                    cout << "  T={"; for(int i=0;i<n;++i) if((fullI.T>>i)&1) cout<<i<<" "; cout<<"}\n";
                    for(int i=0;i<n;++i) if((fullI.T>>i)&1) {
                        cout << "  u="<<i<<": M={"; for(int j=0;j<n;++j) if((fullI.M[i]>>j)&1) cout<<j<<" ";
                        cout<<"} B={"; for(int j=0;j<n;++j) if((fullI.B[i]>>j)&1) cout<<j<<" ";
                        cout<<"} |mqk|="<<fullI.mqk[i]<<"\n";
                    }
                    cout << "  arcs: ";
                    for(int i=0;i<n;++i) for(int j=0;j<n;++j) if(D.has_arc(i,j)) cout<<"("<<i<<","<<j<<") ";
                    cout << "\n";
                    found_MbT = true; MbT_D = D; break;
                }
                Digraph nD = D;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if ((u==0 && (v==1||v==2||v==3)) || (v==0 && (u==1||u==2||u==3))) continue;
                if ((u==4 && (v==5||v==6||v==7)) || (v==4 && (u==5||u==6||u==7))) continue;
                if (rng() % 3 == 0) nD.set_arc(u, v, !nD.has_arc(u, v));
                else if (rng() & 1) nD.orient(u, v); else nD.orient(v, u);
                Info nI = eval(nD, false);
                double nS = sc(nI);
                if (nS >= curS || uniform_real_distribution<double>(0,1)(rng) < exp((nS - curS)/temp)) {
                    D = nD; cur = nI; curS = nS;
                }
                temp *= 0.998;
            }
        }
    }
    if (!found_MbT) cout << "NOT FOUND: M(b) cap T != empty\n";

    // 2. LP-minimizing SA seeded on non-edge-in-T (n=12), B(u)-cap-T (n=11), and M(b)-cap-T!
    cout << "\n=== LP-minimizing SA on B-cov-irred Delta<=3 alpha<=2 with edge cases ===\n";
    vector<pair<string, Digraph>> seeds;
    {
        Digraph D(12);
        vector<pair<int,int>> a = {{0,4},{0,6},{1,3},{1,6},{1,9},{2,1},{2,4},{2,6},{2,7},{2,8},{2,9},{3,2},{3,4},{3,6},{3,9},{3,11},{4,5},{4,6},{4,8},{4,9},{5,0},{5,3},{5,7},{5,11},{6,2},{6,4},{6,5},{6,10},{7,0},{7,1},{7,2},{7,3},{7,5},{7,6},{7,9},{8,0},{8,1},{8,3},{8,6},{8,7},{8,10},{9,0},{9,1},{9,3},{9,5},{10,0},{10,1},{10,2},{10,4},{10,5},{10,7},{10,8},{10,9},{11,0},{11,1},{11,2},{11,4},{11,6},{11,9},{11,10}};
        for (auto [u,v] : a) D.set_arc(u, v, true);
        seeds.push_back({"nonedge_T_n12", D});
    }
    {
        Digraph D(11);
        vector<pair<int,int>> a = {{0,5},{0,7},{1,2},{1,4},{1,6},{2,3},{2,4},{2,6},{2,7},{2,8},{3,1},{3,5},{3,10},{4,0},{4,1},{4,3},{5,3},{5,7},{6,0},{6,3},{6,5},{6,8},{7,1},{7,2},{7,3},{7,6},{7,9},{8,0},{8,1},{8,2},{8,4},{8,5},{8,6},{8,7},{8,10},{9,0},{9,1},{9,3},{9,4},{9,5},{9,6},{9,10},{10,0},{10,2},{10,4},{10,5},{10,7},{10,9}};
        for (auto [u,v] : a) D.set_arc(u, v, true);
        seeds.push_back({"Bu_T_n11", D});
    }
    if (found_MbT) seeds.push_back({"Mb_T", MbT_D});

    for (auto& [sname, seedD] : seeds) {
        double gmin = 1.0;
        int valid_cnt = 0, edge_cnt = 0;
        int n = seedD.n;
        for (int r = 0; r < 40; ++r) {
            Digraph D = seedD;
            Info cur = eval(D, true);
            double curObj = cur.lp_val;
            double temp = 0.02;
            for (int step = 0; step < 800; ++step) {
                Digraph nD = D;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                int op = rng() % 3;
                if (op == 0) nD.set_arc(u, v, !nD.has_arc(u, v));
                else if (op == 1) { bool h = nD.has_arc(u,v); nD.set_arc(u,v,!h); nD.set_arc(v,u,h); }
                else { nD.orient(u, v); }
                Info nI = eval(nD, false);
                if (!nI.alpha2 || nI.max_dbar > 3 || nI.bcov > 0) continue;
                bool keep_prop = (sname == "nonedge_T_n12" && nI.nonedge_T) ||
                                 (sname == "Bu_T_n11" && nI.Bu_T) ||
                                 (sname == "Mb_T" && nI.Mb_T);
                valid_cnt++;
                if (keep_prop) edge_cnt++;
                nI = eval(nD, true);
                double nObj = nI.lp_val + (keep_prop ? 0.0 : 0.05);
                if (nObj < curObj || uniform_real_distribution<double>(0,1)(rng) < exp((curObj - nObj)/temp)) {
                    D = nD; cur = nI; curObj = nObj;
                    if (keep_prop && cur.lp_val < gmin) {
                        gmin = cur.lp_val;
                        if (gmin < 0.5 - 1e-6) {
                            cout << "  !!! LP < 1/2 FOUND in " << sname << ": " << gmin << " !!!\n";
                        }
                    }
                }
                temp *= 0.996;
            }
        }
        cout << "  Seed " << sname << ": valid=" << valid_cnt << ", prop_held=" << edge_cnt
             << ", min_LP=" << fixed << setprecision(6) << gmin << "\n";
    }
    return 0;
}
