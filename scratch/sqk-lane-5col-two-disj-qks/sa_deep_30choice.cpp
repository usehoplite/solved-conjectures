#include <bits/stdc++.h>
using namespace std;

using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    void rebuild_in() {
        in.assign(n, 0);
        for (int u = 0; u < n; ++u) {
            u64 m = out[u];
            while (m) {
                int v = __builtin_ctzll(m);
                m &= m - 1;
                in[v] |= (1ULL << u);
            }
        }
    }
    bool is_source_free(u64 sub) const {
        u64 m = sub;
        while (m) {
            int v = __builtin_ctzll(m);
            m &= m - 1;
            if ((in[v] & sub) == 0) return false;
        }
        return true;
    }
    u64 nplus(u64 S) const {
        u64 res = 0, m = S;
        while (m) {
            int u = __builtin_ctzll(m);
            m &= m - 1;
            res |= out[u];
        }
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
        K |= UA;
        SA &= ~UA;
        SB &= ~D.nplus(UA);
    }
    return K;
}

u64 ok_shifted(const Digraph& D, u64 S, u64 A1, u64 Ca1, u64 Cb1, u64 X, u64 Ca2, u64 Cb2) {
    u64 KX = bipartite_ok(D, S & X, Ca2, Cb2);
    u64 K1 = bipartite_ok(D, (S & A1) & ~D.nplus(KX), Ca1, Cb1);
    return KX | K1;
}

bool thm1_q2_ok(const Digraph& D, u64 Ca1, u64 Cb1, u64 Ca2, u64 Cb2, u64 I) {
    u64 A1 = Ca1 | Cb1, A2 = Ca2 | Cb2;
    u64 X = A2 & ~D.nplus(A1);
    u64 tA1 = A1 | X, tA2 = A2 & ~X;
    u64 U = tA1 & ~D.nplus(tA2);
    u64 R1 = I & ~D.nplus(U | tA2);
    u64 KU = ok_shifted(D, U & ~D.nplus(R1), A1, Ca1, Cb1, X, Ca2, Cb2);
    u64 B1 = tA1 & ~KU;
    u64 Y0 = tA2 & ~D.nplus(B1);
    u64 R2 = (I & ~R1) & ~D.nplus(Y0 | B1);
    u64 KY0 = bipartite_ok(D, Y0 & ~D.nplus(R2), Ca2, Cb2);
    u64 KB1 = ok_shifted(D, B1 & ~(D.nplus(R2) | D.nplus(KY0)), A1, Ca1, Cb1, X, Ca2, Cb2);
    u64 Q2 = R2 | KY0 | KB1;
    return D.is_qk(Q2);
}

// Also check ALL 4 bipartition orientations of (Ca1,Cb1) and (Ca2,Cb2) -> 30 * 4 = 120 variants!
pair<int,int> count_choices(const Digraph& D, const array<u64, 5>& C) {
    int ok30 = 0, ok120 = 0;
    for (int i = 0; i < 5; ++i) {
        int rem[4], idx = 0;
        for (int j = 0; j < 5; ++j) if (j != i) rem[idx++] = j;
        int pairs[6][4] = {
            {rem[0], rem[1], rem[2], rem[3]},
            {rem[2], rem[3], rem[0], rem[1]},
            {rem[0], rem[2], rem[1], rem[3]},
            {rem[1], rem[3], rem[0], rem[2]},
            {rem[0], rem[3], rem[1], rem[2]},
            {rem[1], rem[2], rem[0], rem[3]}
        };
        for (int p = 0; p < 6; ++p) {
            int a = pairs[p][0], b = pairs[p][1], c = pairs[p][2], d = pairs[p][3];
            bool r00 = thm1_q2_ok(D, C[a], C[b], C[c], C[d], C[i]);
            bool r01 = thm1_q2_ok(D, C[a], C[b], C[d], C[c], C[i]);
            bool r10 = thm1_q2_ok(D, C[b], C[a], C[c], C[d], C[i]);
            bool r11 = thm1_q2_ok(D, C[b], C[a], C[d], C[c], C[i]);
            if (r00) ok30++;
            ok120 += (int)r00 + (int)r01 + (int)r10 + (int)r11;
        }
    }
    return {ok30, ok120};
}

bool is_all_case2(const Digraph& D, const array<u64, 5>& C) {
    u64 all = (1ULL << D.n) - 1;
    for (int i = 0; i < 5; ++i) if (D.is_source_free(all & ~C[i])) return false;
    return true;
}

mt19937_64 rng(12345);

Digraph make_init(int n, bool dig, array<u64, 5>& C) {
    C.fill(0);
    vector<int> col(n);
    for (int i = 0; i < 5; ++i) { col[i] = i; C[i] |= (1ULL << i); }
    for (int i = 5; i < n; ++i) { col[i] = rng() % 5; C[col[i]] |= (1ULL << i); }
    Digraph D(n);
    // Start with a C5 on 0..4 (0->1->2->3->4->0), which is All-Case-2!
    for (int i = 0; i < 5; ++i) D.add_arc(i, (i + 1) % 5);
    // Add random arcs that preserve 0..4 being sources of D-C[(i+4)%5]
    for (int u = 0; u < n; ++u) {
        for (int v = 0; v < n; ++v) {
            if (u == v || col[u] == col[v]) continue;
            if (v < 5 && col[u] != (v + 4) % 5) continue;
            if (!dig && ((D.out[v] >> u) & 1)) continue;
            if ((rng() % 100) < 35) D.add_arc(u, v);
        }
    }
    for (int v = 5; v < n; ++v) {
        if (D.in[v] == 0) {
            int u = rng() % n;
            while (col[u] == col[v] || (!dig && ((D.out[v] >> u) & 1))) u = rng() % n;
            D.add_arc(u, v);
        }
    }
    D.rebuild_in();
    return D;
}

int main() {
    int best30 = 31, best120 = 121;
    Digraph bestD; array<u64, 5> bestC;
    long long evals = 0;

    for (int mode = 0; mode < 2; ++mode) { // 0: min ok30, 1: min ok120
        for (int restart = 0; restart < 200; ++restart) {
            int n = 10 + (restart % 15); // 10..24
            bool dig = (restart & 1);
            array<u64, 5> C;
            Digraph D = make_init(n, dig, C);
            if (!D.is_source_free((1ULL << n) - 1) || !is_all_case2(D, C)) continue;
            vector<int> col(n);
            for (int c = 0; c < 5; ++c) for (int v = 0; v < n; ++v) if (C[c] & (1ULL << v)) col[v] = c;
            auto [c30, c120] = count_choices(D, C);
            int cur = (mode == 0) ? c30 : c120;
            evals++;
            if (c30 < best30 || (c30 == best30 && c120 < best120)) {
                best30 = c30; best120 = c120; bestD = D; bestC = C;
            }
            double T = (mode == 0) ? 2.5 : 8.0;
            for (int step = 0; step < 1200; ++step) {
                T *= 0.995;
                int u = rng() % n, v = rng() % n;
                if (u == v || col[u] == col[v]) continue;
                Digraph D2 = D;
                bool has_uv = (D2.out[u] >> v) & 1;
                if (has_uv) {
                    D2.out[u] &= ~(1ULL << v);
                    D2.in[v] &= ~(1ULL << u);
                } else {
                    D2.out[u] |= (1ULL << v);
                    D2.in[v] |= (1ULL << u);
                    if (!dig) {
                        D2.out[v] &= ~(1ULL << u);
                        D2.in[u] &= ~(1ULL << v);
                    }
                }
                if (!D2.is_source_free((1ULL << n) - 1) || !is_all_case2(D2, C)) continue;
                auto [n30, n120] = count_choices(D2, C);
                int nxt = (mode == 0) ? n30 : n120;
                evals++;
                if (n30 < best30 || (n30 == best30 && n120 < best120)) {
                    best30 = n30; best120 = n120; bestD = D2; bestC = C;
                }
                if (n120 < best120) {
                    best120 = n120;
                    if (n120 == 0) {
                        cout << "FOUND 0/120! n=" << n << " dig=" << dig << "\n";
                        break;
                    }
                }
                int delta = nxt - cur;
                if (delta <= 0 || uniform_real_distribution<double>(0, 1)(rng) < exp(-delta / T)) {
                    D = D2; cur = nxt;
                }
            }
        }
    }
    cout << "Deep SA (" << evals << " evals): best30=" << best30 << "/30, best120=" << best120 << "/120\n";
    cout << "Best digraph n=" << bestD.n << ":\n";
    for (int c = 0; c < 5; ++c) {
        cout << "  C" << c << ": ";
        for (int v = 0; v < bestD.n; ++v) if (bestC[c] & (1ULL << v)) cout << v << " ";
        cout << "\n";
    }
    // Print per-I breakdown of bestD
    for (int i = 0; i < 5; ++i) {
        int rem[4], idx = 0;
        for (int j = 0; j < 5; ++j) if (j != i) rem[idx++] = j;
        int pairs[6][4] = {
            {rem[0], rem[1], rem[2], rem[3]}, {rem[2], rem[3], rem[0], rem[1]},
            {rem[0], rem[2], rem[1], rem[3]}, {rem[1], rem[3], rem[0], rem[2]},
            {rem[0], rem[3], rem[1], rem[2]}, {rem[1], rem[2], rem[0], rem[3]}
        };
        int c6 = 0, c24 = 0;
        for (int p = 0; p < 6; ++p) {
            int a = pairs[p][0], b = pairs[p][1], c = pairs[p][2], d = pairs[p][3];
            bool r00 = thm1_q2_ok(bestD, bestC[a], bestC[b], bestC[c], bestC[d], bestC[i]);
            bool r01 = thm1_q2_ok(bestD, bestC[a], bestC[b], bestC[d], bestC[c], bestC[i]);
            bool r10 = thm1_q2_ok(bestD, bestC[b], bestC[a], bestC[c], bestC[d], bestC[i]);
            bool r11 = thm1_q2_ok(bestD, bestC[b], bestC[a], bestC[d], bestC[c], bestC[i]);
            c6 += r00; c24 += r00 + r01 + r10 + r11;
        }
        cout << "  I=C" << i << ": " << c6 << "/6 (ok30), " << c24 << "/24 (ok120)\n";
    }
    return 0;
}
