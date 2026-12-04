#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1ULL << v); in[v] |= (1ULL << u); } }
    void rebuild_in() {
        in.assign(n, 0);
        for (int u = 0; u < n; ++u) {
            u64 m = out[u];
            while (m) { int v = __builtin_ctzll(m); m &= m - 1; in[v] |= (1ULL << u); }
        }
    }
    bool is_source_free(u64 sub) const {
        u64 m = sub;
        while (m) { int v = __builtin_ctzll(m); m &= m - 1; if ((in[v] & sub) == 0) return false; }
        return true;
    }
    u64 nplus(u64 S) const {
        u64 res = 0, m = S;
        while (m) { int u = __builtin_ctzll(m); m &= m - 1; res |= out[u]; }
        return res;
    }
    bool is_indep(u64 S) const { return (nplus(S) & S) == 0; }
    bool is_qk(u64 Q) const {
        if (!is_indep(Q)) return false;
        u64 d1 = Q | nplus(Q);
        u64 d2 = d1 | nplus(d1);
        u64 all = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
        return (d2 & all) == all;
    }
};

u64 bipartite_ok(const Digraph& D, u64 S, u64 C_a, u64 C_b) {
    u64 SA = S & C_a, SB = S & C_b, K = 0;
    while (true) {
        u64 UA = SA & ~D.nplus(SB);
        if (UA == 0) { K |= SB; break; }
        K |= UA; SA &= ~UA; SB &= ~D.nplus(UA);
    }
    return K;
}

u64 ok_shifted(const Digraph& D, u64 S, u64 A1, u64 Ca1, u64 Cb1, u64 X, u64 Ca2, u64 Cb2) {
    u64 KX = bipartite_ok(D, S & X, Ca2, Cb2);
    u64 K1 = bipartite_ok(D, (S & A1) & ~D.nplus(KX), Ca1, Cb1);
    return KX | K1;
}

bool exists_disj(const Digraph& D, u64 allowed, u64 Q, u64 target) {
    u64 d1 = Q | D.nplus(Q);
    u64 d2 = d1 | D.nplus(d1);
    u64 uncov = target & ~d2;
    if (!uncov) return true;
    int best_cnt = 1000; u64 best_cands = 0;
    u64 m = uncov;
    while (m) {
        int v = __builtin_ctzll(m); m &= m - 1;
        u64 cands = (1ULL << v) | D.in[v];
        u64 in1 = D.in[v];
        while (in1) { int u = __builtin_ctzll(in1); in1 &= in1 - 1; cands |= D.in[u]; }
        cands &= allowed;
        int cnt = __builtin_popcountll(cands);
        if (cnt == 0) return false;
        if (cnt < best_cnt) { best_cnt = cnt; best_cands = cands; if (cnt == 1) break; }
    }
    while (best_cands) {
        int u = __builtin_ctzll(best_cands); best_cands &= best_cands - 1;
        if (exists_disj(D, allowed & ~((1ULL << u) | D.out[u] | D.in[u]), Q | (1ULL << u), target)) return true;
    }
    return false;
}

mt19937_64 rng(777);

int main() {
    // Find smallest n (5..10) where D - Q1* has NO QK of D
    for (int n = 5; n <= 9; ++n) {
        bool found = false;
        for (int trial = 0; trial < 30000 && !found; ++trial) {
            array<u64, 5> C{};
            vector<int> col(n);
            for (int i = 0; i < 5; ++i) { col[i] = i; C[i] |= (1ULL << i); }
            for (int i = 5; i < n; ++i) { col[i] = rng() % 5; C[col[i]] |= (1ULL << i); }
            Digraph D(n);
            for (int i = 0; i < 5; ++i) D.add_arc(i, (i + 1) % 5);
            for (int u = 0; u < n; ++u) for (int v = 0; v < n; ++v) {
                if (u == v || col[u] == col[v]) continue;
                if (v < 5 && col[u] != (v + 4) % 5) continue;
                if ((D.out[v] >> u) & 1) continue;
                if ((rng() % 100) < 35) D.add_arc(u, v);
            }
            for (int v = 5; v < n; ++v) if (D.in[v] == 0) {
                int u = rng() % n;
                while (col[u] == col[v] || ((D.out[v] >> u) & 1)) u = rng() % n;
                D.add_arc(u, v);
            }
            D.rebuild_in();
            if (!D.is_source_free((1ULL << n) - 1)) continue;
            u64 A1 = C[0] | C[1], A2 = C[2] | C[3], I = C[4];
            u64 X = A2 & ~D.nplus(A1);
            u64 tA1 = A1 | X, tA2 = A2 & ~X;
            u64 U = tA1 & ~D.nplus(tA2);
            u64 R1 = I & ~D.nplus(U | tA2);
            u64 KU = ok_shifted(D, U & ~D.nplus(R1), A1, C[0], C[1], X, C[2], C[3]);
            u64 KW = bipartite_ok(D, tA2 & ~(D.nplus(R1) | D.nplus(KU)), C[2], C[3]);
            u64 Q1 = R1 | KU | KW;
            u64 all = (1ULL << n) - 1;
            if (!exists_disj(D, all & ~Q1, 0, all)) {
                found = true;
                cout << "Smallest n=" << n << " where D - Q1* has NO QK of D:\n";
                for (int c = 0; c < 5; ++c) {
                    cout << "  C" << c << ":";
                    for (int v = 0; v < n; ++v) if (C[c] & (1ULL << v)) cout << " " << v;
                    cout << "\n";
                }
                cout << "  Q1*:";
                for (int v = 0; v < n; ++v) if (Q1 & (1ULL << v)) cout << " " << v;
                cout << "  (R1=" << R1 << " KU=" << KU << " KW=" << KW << ")\n";
                cout << "  Arcs:";
                for (int u = 0; u < n; ++u) for (int v = 0; v < n; ++v)
                    if ((D.out[u] >> v) & 1) cout << " " << u << "->" << v;
                cout << "\n";
            }
        }
        if (found) break;
    }
    return 0;
}
