#include <bits/stdc++.h>
using namespace std;

// Check if non-edge in T, B(u) cap T != empty, or M(b) cap T != empty can occur with |M_QK(u)| == 0!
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
    uint32_t T, B[20], M[20];
    int mqk[20];
    bool nonedge_T_0, Bu_T_0, Mb_T_0; // requiring mqk == 0 on both endpoints
};

Info eval(const Digraph& D) {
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
    uint32_t tt = I.T;
    while (tt) {
        int u = __builtin_ctz(tt); tt &= tt - 1;
        if (I.mqk[u] != 0) continue;
        uint32_t m = I.M[u] & I.T;
        while (m) { int v = __builtin_ctz(m); m &= m - 1; if (I.mqk[v] == 0) I.nonedge_T_0 = true; }
        uint32_t b = I.B[u] & I.T;
        while (b) { int v = __builtin_ctz(b); b &= b - 1; if (I.mqk[v] == 0) I.Bu_T_0 = true; }
        uint32_t bt = I.B[u];
        while (bt) {
            int x = __builtin_ctz(bt); bt &= bt - 1;
            uint32_t mx = I.M[x] & I.T;
            while (mx) { int v = __builtin_ctz(mx); mx &= mx - 1; if (I.mqk[v] == 0) I.Mb_T_0 = true; }
        }
    }
    return I;
}

int main() {
    mt19937_64 rng(987654321ULL);
    for (int mode = 0; mode < 3; ++mode) {
        string mname = (mode == 0 ? "nonedge_T (mqk=0)" : (mode == 1 ? "Bu_T (mqk=0)" : "Mb_T (mqk=0)"));
        bool found = false;
        for (int n : {11, 12, 13, 14}) {
            if (found) break;
            for (int r = 0; r < 150 && !found; ++r) {
                Digraph D(n);
                for (int i = 0; i < n; ++i) for (int j = i + 1; j < n; ++j)
                    if (rng() & 1) D.orient(i, j); else D.orient(j, i);
                if (mode == 0) {
                    D.nonedge(0,1); D.nonedge(0,2); D.nonedge(0,3); D.orient(1,2); D.orient(2,3); D.orient(3,1);
                    D.nonedge(1,4); D.nonedge(1,5); D.orient(0,4); D.orient(4,5); D.orient(5,0);
                } else {
                    D.nonedge(0,1); D.nonedge(0,2); D.nonedge(0,3); D.orient(1,2); D.orient(2,3); D.orient(3,1);
                    D.nonedge(4,5); D.nonedge(4,6); D.nonedge(4,7); D.orient(5,6); D.orient(6,7); D.orient(7,5);
                    if (mode == 1) D.orient(4, 0); else D.orient(5, 0);
                }
                Info cur = eval(D);
                auto sc = [&](const Info& I) {
                    double s = -25.0 * I.bcov - 100.0 * (!I.alpha2) - 50.0 * max(0, I.max_dbar - 3);
                    int u1 = (mode == 0 ? 1 : 4);
                    if (I.T & 1u) s += 20;
                    if (I.T & (1u << u1)) s += 20;
                    s -= 12.0 * (I.mqk[0] + I.mqk[u1]);
                    if (mode == 1 && (I.B[0] & (1u << 4))) s += 20;
                    if (mode == 2 && (I.B[0] & (1u << 5))) s += 20;
                    if ((mode == 0 && I.nonedge_T_0) || (mode == 1 && I.Bu_T_0) || (mode == 2 && I.Mb_T_0)) s += 300;
                    return s;
                };
                double curS = sc(cur), temp = 4.0;
                for (int step = 0; step < 1500; ++step) {
                    bool hit = cur.alpha2 && cur.max_dbar <= 3 && cur.bcov == 0 &&
                               ((mode == 0 && cur.nonedge_T_0) || (mode == 1 && cur.Bu_T_0) || (mode == 2 && cur.Mb_T_0));
                    if (hit) {
                        cout << "FOUND " << mname << " at n=" << n << " |T|=" << __builtin_popcount(cur.T) << "\n";
                        found = true; break;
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
        if (!found) cout << "NOT FOUND: " << mname << "\n";
    }
    return 0;
}
