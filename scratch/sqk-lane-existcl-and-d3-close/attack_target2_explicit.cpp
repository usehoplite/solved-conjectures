#include <bits/stdc++.h>
using namespace std;

// Direct construction & targeted search for B-covered-irreducible alpha<=2 Delta(D_bar)<=3 with:
// (A) M(b) cap T != empty (starting from n=11: u0=0, M(0)={1,2,3}, B(0)={4,5,6}=M(7), u1=7, B(7)={8,9,10})
// (B) B(u) cap T != empty (starting from two D7_bip copies n=14, or smaller n=10..13)
// (C) Non-edge inside T (starting from n=10..14 with explicit planted blockers!)

struct Digraph {
    int n;
    uint32_t out[24], in[24];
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
    uint32_t T;
    uint32_t B[24], M[24];
    int mqk[24];
    bool nonedge_T, Mb_T, Bu_T;
};

Info eval(const Digraph& D) {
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
    uint32_t tt = I.T;
    while (tt) {
        int u = __builtin_ctz(tt); tt &= tt - 1;
        if (I.M[u] & I.T) I.nonedge_T = true;
        if (I.B[u] & I.T) I.Bu_T = true;
        uint32_t bt = I.B[u];
        while (bt) { int b = __builtin_ctz(bt); bt &= bt - 1; if (I.M[b] & I.T) I.Mb_T = true; }
    }
    return I;
}

void dump(const Digraph& D, const Info& I, const string& name) {
    cout << "FOUND [" << name << "] n=" << D.n << " |T|=" << __builtin_popcount(I.T)
         << " bcov=" << I.bcov << " max_dbar=" << I.max_dbar << " alpha2=" << I.alpha2 << "\n";
    cout << "  T={"; for(int i=0;i<D.n;++i) if((I.T>>i)&1) cout<<i<<" "; cout<<"}\n";
    for(int i=0;i<D.n;++i) if((I.T>>i)&1) {
        cout << "  u="<<i<<": M={"; for(int j=0;j<D.n;++j) if((I.M[i]>>j)&1) cout<<j<<" ";
        cout<<"} B={"; for(int j=0;j<D.n;++j) if((I.B[i]>>j)&1) cout<<j<<" ";
        cout<<"} |mqk|="<<I.mqk[i]<<"\n";
    }
    cout << "  nonedges: ";
    for(int i=0;i<D.n;++i) for(int j=i+1;j<D.n;++j) if(!D.has_arc(i,j)&&!D.has_arc(j,i)) cout<<"("<<i<<","<<j<<") ";
    cout << "\n  arcs: ";
    for(int i=0;i<D.n;++i) for(int j=0;j<D.n;++j) if(D.has_arc(i,j)) cout<<"("<<i<<","<<j<<") ";
    cout << "\n";
}

// Helper: make a D7_bip on vertices {u, m0,m1,m2, b0,b1,b2}
void init_d7(Digraph& D, int u, int m0, int m1, int m2, int b0, int b1, int b2) {
    int M[3] = {m0, m1, m2}, B[3] = {b0, b1, b2};
    for (int i = 0; i < 3; ++i) {
        D.nonedge(u, M[i]);
        D.orient(M[i], M[(i+1)%3]);
        D.orient(B[i], u);
        D.orient(B[i], B[(i+1)%3]);
        // b_i is blocker for m_i: m_{i+2} -> b_i, b_i -> m_i, b_i -> m_{i+1}
        D.orient(M[(i+2)%3], B[i]);
        D.orient(B[i], M[i]);
        D.orient(B[i], M[(i+1)%3]);
    }
}

int main() {
    mt19937_64 rng(202612041ULL);

    // TEST 1: Explicit n=11 for M(b) cap T != empty!
    // u0=0, M(0)={1,2,3}, B(0)={4,5,6}=M(7), u1=7, B(7)={8,9,10}
    {
        bool found = false;
        for (int trial = 0; trial < 2000 && !found; ++trial) {
            Digraph D(11);
            init_d7(D, 0, 1, 2, 3, 4, 5, 6);
            init_d7(D, 7, 4, 5, 6, 8, 9, 10);
            // Randomize arcs between {0,1,2,3} and {7,8,9,10}
            int L[4] = {0,1,2,3}, R[4] = {7,8,9,10};
            for (int a : L) for (int b : R) {
                if (rng() & 1) D.orient(a, b); else D.orient(b, a);
            }
            // SA on ONLY the arcs between L and R (plus allowing digons or keeping oriented)
            Info curI = eval(D);
            auto sc = [&](const Info& I) {
                double s = -20.0 * I.bcov - 100.0 * (!I.alpha2) - 50.0 * max(0, I.max_dbar - 3);
                if ((I.T & 1u)) s += 30;
                if ((I.T & (1u << 7))) s += 30;
                if (I.Mb_T) s += 100;
                s -= 5.0 * (I.mqk[0] + I.mqk[7]);
                return s;
            };
            double curS = sc(curI);
            for (int step = 0; step < 500; ++step) {
                if (curI.alpha2 && curI.max_dbar <= 3 && curI.bcov == 0 && curI.Mb_T) {
                    dump(D, curI, "M(b) cap T != empty (n=11)");
                    found = true; break;
                }
                Digraph nD = D;
                int a = L[rng() % 4], b = R[rng() % 4];
                if (rng() & 1) nD.orient(a, b); else nD.orient(b, a);
                Info nI = eval(nD);
                double nS = sc(nI);
                if (nS >= curS || uniform_real_distribution<double>(0,1)(rng) < exp((nS - curS) / 2.0)) {
                    D = nD; curI = nI; curS = nS;
                }
            }
        }
        if (!found) cout << "NOT FOUND: M(b) cap T != empty (n=11 fixed nonedges)\n";
    }

    // TEST 2: Explicit n=10..14 for Non-edge inside T!
    // u0=0, u1=1 non-adjacent.
    // M(0)={1,2,3} C3, B(0)={6,7,8}; M(1)={0,4,5} C3, B(1)={9,10,11} (n=12)
    // Also try shared blockers (n=9,10,11)
    {
        bool found = false;
        for (int n : {12, 11, 10, 13, 14}) {
            if (found) break;
            for (int trial = 0; trial < 300 && !found; ++trial) {
                Digraph D(n);
                for (int i = 0; i < n; ++i)
                    for (int j = i + 1; j < n; ++j)
                        if (rng() & 1) D.orient(i, j); else D.orient(j, i);
                // Plant M(0)={1,2,3}, M(1)={0,4,5}
                D.nonedge(0,1); D.nonedge(0,2); D.nonedge(0,3);
                D.orient(1,2); D.orient(2,3); D.orient(3,1);
                D.nonedge(1,4); D.nonedge(1,5);
                D.orient(0,4); D.orient(4,5); D.orient(5,0);
                // If n >= 12, plant B(0)={6,7,8}, B(1)={9,10,11}
                if (n >= 12) {
                    init_d7(D, 0, 1, 2, 3, 6, 7, 8);
                    init_d7(D, 1, 0, 4, 5, 9, 10, 11);
                    // Wait: init_d7 sets 6,7,8 -> 0 and 9,10,11 -> 1
                }
                Info curI = eval(D);
                auto sc = [&](const Info& I) {
                    double s = -25.0 * I.bcov - 100.0 * (!I.alpha2) - 50.0 * max(0, I.max_dbar - 3);
                    if ((I.T & 1u)) s += 30;
                    if ((I.T & 2u)) s += 30;
                    if (I.nonedge_T) s += 200;
                    s -= 8.0 * (I.mqk[0] + I.mqk[1]);
                    return s;
                };
                double curS = sc(curI);
                double temp = 4.0;
                for (int step = 0; step < 2000; ++step) {
                    if (curI.alpha2 && curI.max_dbar <= 3 && curI.bcov == 0 && curI.nonedge_T) {
                        dump(D, curI, "Non-edge inside T");
                        found = true; break;
                    }
                    Digraph nD = D;
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    // Keep non-edges of 0 and 1 fixed
                    if ((u == 0 && (v==1||v==2||v==3)) || (v == 0 && (u==1||u==2||u==3))) continue;
                    if ((u == 1 && (v==0||v==4||v==5)) || (v == 1 && (u==0||u==4||u==5))) continue;
                    if (rng() % 3 == 0) nD.set_arc(u, v, !nD.has_arc(u, v));
                    else if (rng() & 1) nD.orient(u, v); else nD.orient(v, u);
                    Info nI = eval(nD);
                    double nS = sc(nI);
                    if (nS >= curS || uniform_real_distribution<double>(0,1)(rng) < exp((nS - curS) / temp)) {
                        D = nD; curI = nI; curS = nS;
                    }
                    temp *= 0.998;
                }
            }
        }
        if (!found) cout << "NOT FOUND: Non-edge inside T\n";
    }

    // TEST 3: Explicit n=10..14 for B(u) cap T != empty!
    // u0=0, M(0)={1,2,3}, u1=4 in B(0) (so 4->0), M(4)={5,6,7}
    {
        bool found = false;
        for (int n : {11, 12, 13, 14}) {
            if (found) break;
            for (int trial = 0; trial < 300 && !found; ++trial) {
                Digraph D(n);
                for (int i = 0; i < n; ++i)
                    for (int j = i + 1; j < n; ++j)
                        if (rng() & 1) D.orient(i, j); else D.orient(j, i);
                D.nonedge(0,1); D.nonedge(0,2); D.nonedge(0,3);
                D.orient(1,2); D.orient(2,3); D.orient(3,1);
                D.nonedge(4,5); D.nonedge(4,6); D.nonedge(4,7);
                D.orient(5,6); D.orient(6,7); D.orient(7,5);
                if (n >= 14) {
                    init_d7(D, 0, 1, 2, 3, 8, 9, 10);
                    init_d7(D, 4, 5, 6, 7, 11, 12, 13);
                }
                D.orient(4, 0);
                Info curI = eval(D);
                auto sc = [&](const Info& I) {
                    double s = -25.0 * I.bcov - 100.0 * (!I.alpha2) - 50.0 * max(0, I.max_dbar - 3);
                    if ((I.T & 1u)) s += 30;
                    if ((I.T & (1u << 4))) s += 30;
                    if ((I.B[0] & (1u << 4))) s += 25;
                    if (I.Bu_T) s += 200;
                    s -= 8.0 * (I.mqk[0] + I.mqk[4]);
                    return s;
                };
                double curS = sc(curI);
                double temp = 4.0;
                for (int step = 0; step < 2000; ++step) {
                    if (curI.alpha2 && curI.max_dbar <= 3 && curI.bcov == 0 && curI.Bu_T) {
                        dump(D, curI, "B(u) cap T != empty");
                        found = true; break;
                    }
                    Digraph nD = D;
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    if ((u == 0 && (v==1||v==2||v==3)) || (v == 0 && (u==1||u==2||u==3))) continue;
                    if ((u == 4 && (v==5||v==6||v==7)) || (v == 4 && (u==5||u==6||u==7))) continue;
                    if (rng() % 3 == 0) nD.set_arc(u, v, !nD.has_arc(u, v));
                    else if (rng() & 1) nD.orient(u, v); else nD.orient(v, u);
                    Info nI = eval(nD);
                    double nS = sc(nI);
                    if (nS >= curS || uniform_real_distribution<double>(0,1)(rng) < exp((nS - curS) / temp)) {
                        D = nD; curI = nI; curS = nS;
                    }
                    temp *= 0.998;
                }
            }
        }
        if (!found) cout << "NOT FOUND: B(u) cap T != empty\n";
    }

    return 0;
}
