#include <bits/stdc++.h>
using namespace std;

// Targeted SA trying to construct B-covered-irreducible alpha<=2 Delta(D_bar)<=3 with B(u) subseteq T!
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
    int min_Bu_cap_Sok; // min over u in T of |B(u) cap S_ok|
};

Info eval(const Digraph& D) {
    Info I{}; I.alpha2 = true; I.min_Bu_cap_Sok = 99;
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
        int c = __builtin_popcount(I.B[u] & I.Sok);
        I.min_Bu_cap_Sok = min(I.min_Bu_cap_Sok, c);
        if (c == 0) I.Bu_sub_T = true;
    }
    return I;
}

int main() {
    mt19937_64 rng(2026120488ULL);
    int global_min_bs = 99;
    bool found_0 = false, found_1 = false;
    for (int n : {11, 12, 13, 14, 15}) {
        if (found_0) break;
        for (int r = 0; r < 120 && !found_0; ++r) {
            Digraph D(n);
            for (int i = 0; i < n; ++i) for (int j = i + 1; j < n; ++j)
                if (rng() & 1) D.orient(i, j); else D.orient(j, i);
            // Plant u0=0 (M={1,2,3}), and two blockers u1=4 (M={5,6,7}), u2=8 (M={9,10,11} if n>=12)
            D.nonedge(0,1); D.nonedge(0,2); D.nonedge(0,3); D.orient(1,2); D.orient(2,3); D.orient(3,1);
            D.nonedge(4,5); D.nonedge(4,6); D.nonedge(4,7); D.orient(5,6); D.orient(6,7); D.orient(7,5);
            D.orient(4, 0);
            if (n >= 12) {
                D.nonedge(8,9); D.nonedge(8,10); D.nonedge(8,11); D.orient(9,10); D.orient(10,11); D.orient(11,9);
                D.orient(8, 0);
            }
            Info cur = eval(D);
            auto sc = [&](const Info& I) {
                double s = -25.0 * I.bcov - 100.0 * (!I.alpha2) - 50.0 * max(0, I.max_dbar - 3);
                if (I.T & 1u) s += 30;
                if (I.T & (1u << 4)) s += 25;
                if (n >= 12 && (I.T & (1u << 8))) s += 25;
                if (I.T & 1u) {
                    int bs0 = __builtin_popcount(I.B[0] & I.Sok);
                    int bt0 = __builtin_popcount(I.B[0] & I.T);
                    s += 20.0 * bt0 - 25.0 * bs0;
                }
                if (I.Bu_sub_T) s += 300;
                return s;
            };
            double curS = sc(cur), temp = 4.0;
            for (int step = 0; step < 1500; ++step) {
                if (cur.alpha2 && cur.max_dbar <= 3 && cur.bcov == 0 && cur.T != 0) {
                    if (cur.min_Bu_cap_Sok < global_min_bs) global_min_bs = cur.min_Bu_cap_Sok;
                    if (cur.min_Bu_cap_Sok == 1 && !found_1) {
                        found_1 = true;
                        cout << "FOUND |B(u) cap S_ok| == 1 at n=" << n << " |T|=" << __builtin_popcount(cur.T) << "\n";
                        cout << "  T={"; for(int i=0;i<n;++i) if((cur.T>>i)&1) cout<<i<<" "; cout<<"}\n";
                        for(int i=0;i<n;++i) if((cur.T>>i)&1) {
                            cout << "  u="<<i<<": M={"; for(int j=0;j<n;++j) if((cur.M[i]>>j)&1) cout<<j<<" ";
                            cout<<"} B={"; for(int j=0;j<n;++j) if((cur.B[i]>>j)&1) cout<<j<<" ";
                            cout<<"} |B cap Sok|="<<__builtin_popcount(cur.B[i]&cur.Sok)<<"\n";
                        }
                    }
                    if (cur.Bu_sub_T) {
                        found_0 = true;
                        cout << "FOUND B(u) subseteq T at n=" << n << " |T|=" << __builtin_popcount(cur.T) << "\n";
                        break;
                    }
                }
                Digraph nD = D;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if (rng() % 3 == 0) nD.set_arc(u, v, !nD.has_arc(u, v));
                else if (rng() & 1) nD.orient(u, v); else nD.orient(v, u);
                Info nI = eval(nD);
                double nS = sc(nI);
                if (nS >= curS || uniform_real_distribution<double>(0,1)(rng) < exp((nS - curS)/temp)) {
                    D = nD; cur = nI; curS = nS;
                }
                temp *= 0.998;
            }
        }
    }
    cout << "Done! global_min |B(u) cap S_ok| = " << global_min_bs << ", found B(u) subseteq T = " << found_0 << "\n";
    return 0;
}
