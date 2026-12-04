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

pair<u64,u64> run_thm1(const Digraph& D, u64 Ca1, u64 Cb1, u64 Ca2, u64 Cb2, u64 I) {
    u64 A1 = Ca1 | Cb1, A2 = Ca2 | Cb2;
    u64 X = A2 & ~D.nplus(A1);
    u64 tA1 = A1 | X, tA2 = A2 & ~X;
    u64 U = tA1 & ~D.nplus(tA2);
    u64 R1 = I & ~D.nplus(U | tA2);
    u64 KU = ok_shifted(D, U & ~D.nplus(R1), A1, Ca1, Cb1, X, Ca2, Cb2);
    u64 KW = bipartite_ok(D, tA2 & ~(D.nplus(R1) | D.nplus(KU)), Ca2, Cb2);
    u64 Q1 = R1 | KU | KW;
    u64 B1 = tA1 & ~KU;
    u64 Y0 = tA2 & ~D.nplus(B1);
    u64 R2 = (I & ~R1) & ~D.nplus(Y0 | B1);
    u64 KY0 = bipartite_ok(D, Y0 & ~D.nplus(R2), Ca2, Cb2);
    u64 KB1 = ok_shifted(D, B1 & ~(D.nplus(R2) | D.nplus(KY0)), A1, Ca1, Cb1, X, Ca2, Cb2);
    u64 Q2 = R2 | KY0 | KB1;
    return {Q1, Q2};
}

bool exists_disj_qk(const Digraph& D, u64 allowed, u64 Q, u64 target) {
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
        if (exists_disj_qk(D, allowed & ~((1ULL << u) | D.out[u] | D.in[u]), Q | (1ULL << u), target)) return true;
    }
    return false;
}

int count_120(const Digraph& D, const array<u64, 5>& C, array<int, 5>& per_col) {
    int tot = 0;
    per_col.fill(0);
    for (int i = 0; i < 5; ++i) {
        int rem[4], idx = 0;
        for (int j = 0; j < 5; ++j) if (j != i) rem[idx++] = j;
        int pairs[6][4] = {
            {rem[0], rem[1], rem[2], rem[3]}, {rem[2], rem[3], rem[0], rem[1]},
            {rem[0], rem[2], rem[1], rem[3]}, {rem[1], rem[3], rem[0], rem[2]},
            {rem[0], rem[3], rem[1], rem[2]}, {rem[1], rem[2], rem[0], rem[3]}
        };
        for (int p = 0; p < 6; ++p) {
            int a = pairs[p][0], b = pairs[p][1], c = pairs[p][2], d = pairs[p][3];
            int ord[4][4] = {{a,b,c,d}, {a,b,d,c}, {b,a,c,d}, {b,a,d,c}};
            for (int k = 0; k < 4; ++k) {
                auto [Q1, Q2] = run_thm1(D, C[ord[k][0]], C[ord[k][1]], C[ord[k][2]], C[ord[k][3]], C[i]);
                if (D.is_qk(Q2)) { tot++; per_col[i]++; }
            }
        }
    }
    return tot;
}

bool is_all_case2(const Digraph& D, const array<u64, 5>& C) {
    u64 all = (1ULL << D.n) - 1;
    for (int i = 0; i < 5; ++i) if (D.is_source_free(all & ~C[i])) return false;
    return true;
}

int main() {
    // 1. Extract an n=8 oriented Case-2 5-colorable digraph where D - Q1* has NO QK of D
    mt19937_64 rng1(777);
    for (int trial = 0; trial < 200000; ++trial) {
        int n = 8;
        array<u64, 5> C{};
        vector<int> col(n);
        for (int i = 0; i < 5; ++i) { col[i] = i; C[i] |= (1ULL << i); }
        for (int i = 5; i < n; ++i) { col[i] = rng1() % 5; C[col[i]] |= (1ULL << i); }
        Digraph D(n);
        for (int i = 0; i < 5; ++i) D.add_arc(i, (i + 1) % 5);
        for (int u = 0; u < n; ++u) for (int v = 0; v < n; ++v) {
            if (u == v || col[u] == col[v]) continue;
            if (v < 5 && col[u] != (v + 4) % 5) continue;
            if ((D.out[v] >> u) & 1) continue;
            if ((rng1() % 100) < 35) D.add_arc(u, v);
        }
        for (int v = 5; v < n; ++v) if (D.in[v] == 0) {
            int u = rng1() % n;
            while (col[u] == col[v] || ((D.out[v] >> u) & 1)) u = rng1() % n;
            D.add_arc(u, v);
        }
        D.rebuild_in();
        if (!D.is_source_free((1ULL << n) - 1)) continue;
        auto [Q1, Q2] = run_thm1(D, C[0], C[1], C[2], C[3], C[4]);
        u64 all = (1ULL << n) - 1;
        if (!exists_disj_qk(D, all & ~Q1, 0, all)) {
            cout << "=== D8 (oriented, n=8, D - Q1* has 0 QKs of D) ===\n";
            cout << "col = [";
            for (int i = 0; i < n; ++i) cout << (i ? "," : "") << col[i];
            cout << "]\n";
            cout << "arcs = [";
            bool first = true;
            for (int u = 0; u < n; ++u) for (int v = 0; v < n; ++v)
                if ((D.out[u] >> v) & 1) { cout << (first ? "" : ",") << "(" << u << "," << v << ")"; first = false; }
            cout << "]\n";
            cout << "Q1* = {";
            first = true;
            for (int v = 0; v < n; ++v) if (Q1 & (1ULL << v)) { cout << (first ? "" : ",") << v; first = false; }
            cout << "}\n";
            break;
        }
    }

    // 2. Extract a small All-Case-2 5-colorable digraph failing on >= 3 of 5 colors (all 24/24 orientations each!)
    mt19937_64 rng2(12345);
    Digraph bestD; array<u64, 5> bestC; array<int, 5> bestPer;
    int best120 = 121;
    for (int restart = 0; restart < 120; ++restart) {
        int n = 10 + (restart % 7); // 10..16
        bool dig = (restart & 1);
        array<u64, 5> C{};
        vector<int> col(n);
        for (int i = 0; i < 5; ++i) { col[i] = i; C[i] |= (1ULL << i); }
        for (int i = 5; i < n; ++i) { col[i] = rng2() % 5; C[col[i]] |= (1ULL << i); }
        Digraph D(n);
        for (int i = 0; i < 5; ++i) D.add_arc(i, (i + 1) % 5);
        for (int u = 0; u < n; ++u) for (int v = 0; v < n; ++v) {
            if (u == v || col[u] == col[v]) continue;
            if (v < 5 && col[u] != (v + 4) % 5) continue;
            if (!dig && ((D.out[v] >> u) & 1)) continue;
            if ((rng2() % 100) < 35) D.add_arc(u, v);
        }
        for (int v = 5; v < n; ++v) if (D.in[v] == 0) {
            int u = rng2() % n;
            while (col[u] == col[v] || (!dig && ((D.out[v] >> u) & 1))) u = rng2() % n;
            D.add_arc(u, v);
        }
        D.rebuild_in();
        if (!D.is_source_free((1ULL << n) - 1) || !is_all_case2(D, C)) continue;
        array<int, 5> per;
        int cur = count_120(D, C, per);
        double T = 6.0;
        for (int step = 0; step < 1000; ++step) {
            T *= 0.994;
            int u = rng2() % n, v = rng2() % n;
            if (u == v || col[u] == col[v]) continue;
            Digraph D2 = D;
            bool has_uv = (D2.out[u] >> v) & 1;
            if (has_uv) { D2.out[u] &= ~(1ULL << v); D2.in[v] &= ~(1ULL << u); }
            else {
                D2.out[u] |= (1ULL << v); D2.in[v] |= (1ULL << u);
                if (!dig) { D2.out[v] &= ~(1ULL << u); D2.in[u] &= ~(1ULL << v); }
            }
            if (!D2.is_source_free((1ULL << n) - 1) || !is_all_case2(D2, C)) continue;
            array<int, 5> per2;
            int nxt = count_120(D2, C, per2);
            int zeros = 0; for (int i = 0; i < 5; ++i) if (per2[i] == 0) zeros++;
            if (zeros >= 3 && (nxt < best120 || (nxt == best120 && n < bestD.n))) {
                best120 = nxt; bestD = D2; bestC = C; bestPer = per2;
            }
            int delta = nxt - cur;
            if (delta <= 0 || uniform_real_distribution<double>(0, 1)(rng2) < exp(-delta / T)) {
                D = D2; cur = nxt;
            }
        }
    }
    if (bestD.n > 0) {
        cout << "=== D_comp (n=" << bestD.n << ", ok120=" << best120 << "/120, per_col=[";
        for (int i = 0; i < 5; ++i) cout << (i ? "," : "") << bestPer[i];
        cout << "]) ===\n";
        vector<int> col(bestD.n);
        for (int c = 0; c < 5; ++c) for (int v = 0; v < bestD.n; ++v) if (bestC[c] & (1ULL << v)) col[v] = c;
        cout << "col = [";
        for (int i = 0; i < bestD.n; ++i) cout << (i ? "," : "") << col[i];
        cout << "]\n";
        cout << "arcs = [";
        bool first = true;
        for (int u = 0; u < bestD.n; ++u) for (int v = 0; v < bestD.n; ++v)
            if ((bestD.out[u] >> v) & 1) { cout << (first ? "" : ",") << "(" << u << "," << v << ")"; first = false; }
        cout << "]\n";
        // Check if digon-free and sink-free
        int digons = 0, sinks = 0;
        for (int u = 0; u < bestD.n; ++u) {
            if (bestD.out[u] == 0) sinks++;
            for (int v = u + 1; v < bestD.n; ++v)
                if (((bestD.out[u] >> v) & 1) && ((bestD.out[v] >> u) & 1)) digons++;
        }
        cout << "digons=" << digons << ", sinks=" << sinks << "\n";
    }
    return 0;
}
