#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1ULL << v); in[v] |= (1ULL << u); } }
    bool is_sc() const {
        auto reach = [&](const vector<u64>& adj) {
            u64 vis = 1ULL, q = 1ULL;
            while (q) { int u = __builtin_ctzll(q); q &= q - 1; u64 nxt = adj[u] & ~vis; vis |= nxt; q |= nxt; }
            return vis == ((1ULL << n) - 1ULL);
        };
        return reach(out) && reach(in);
    }
    bool is_oriented() const {
        for (int u = 0; u < n; u++) if (out[u] & in[u]) return false;
        return true;
    }
    bool is_source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    bool is_sf_mask(u64 mask) const {
        u64 tmp = mask;
        while (tmp) { int v = __builtin_ctzll(tmp); tmp &= tmp - 1; if ((in[v] & mask) == 0) return false; }
        return true;
    }
    u64 reach2(u64 Q) const {
        u64 r1 = Q;
        for (int u = 0; u < n; u++) if ((Q >> u) & 1ULL) r1 |= out[u];
        u64 r2 = r1;
        for (int u = 0; u < n; u++) if ((r1 >> u) & 1ULL) r2 |= out[u];
        return r2;
    }
    bool is_qk(u64 Q) const {
        for (int u = 0; u < n; u++) if (((Q >> u) & 1ULL) && (out[u] & Q)) return false;
        return reach2(Q) == ((1ULL << n) - 1ULL);
    }
};

u64 ok_acyclic(const Digraph& D, u64 mask) {
    u64 rem = mask, K = 0;
    while (rem) {
        int s = -1;
        for (int v = 0; v < D.n; v++)
            if (((rem >> v) & 1ULL) && (D.in[v] & rem) == 0) { s = v; break; }
        assert(s != -1);
        K |= (1ULL << s);
        rem &= ~((1ULL << s) | D.out[s]);
    }
    return K;
}

u64 nplus(const Digraph& D, u64 S, u64 mask) {
    u64 res = 0, tmp = S;
    while (tmp) { int u = __builtin_ctzll(tmp); tmp &= tmp - 1; res |= D.out[u]; }
    return res & mask;
}

pair<u64, u64> two_set_2okp(const Digraph& D, u64 M, u64 A1, u64 A2) {
    A1 &= M; A2 &= M;
    u64 X = A2 & ~nplus(D, A1, M);
    u64 tA1 = A1 | X;
    u64 tA2 = A2 & ~X;
    auto ok_tA1 = [&](u64 Z) -> u64 {
        u64 KX = ok_acyclic(D, Z & X);
        u64 Z1 = (Z & A1) & ~nplus(D, KX, M);
        return KX | ok_acyclic(D, Z1);
    };
    u64 U = tA1 & ~nplus(D, tA2, M);
    u64 KU = ok_tA1(U);
    u64 Wp = tA2 & ~nplus(D, KU, M);
    u64 KWp = ok_acyclic(D, Wp);
    u64 Q1 = KU | KWp;

    u64 B1 = tA1 & ~KU;
    u64 Y = tA2 & ~KWp;
    u64 Y0 = Y & ~nplus(D, B1, M);
    u64 KY0 = ok_acyclic(D, Y0);
    u64 B1p = B1 & ~nplus(D, KY0, M);
    u64 KB1p = ok_tA1(B1p);
    u64 Q2 = KY0 | KB1p;
    return {Q1, Q2};
}

bool has_true_case1(const Digraph& D) {
    int n = D.n, N = 1 << n;
    vector<uint8_t> acyc(N, 0);
    acyc[0] = 1;
    for (int m = 1; m < N; m++)
        for (int v = 0; v < n; v++)
            if (((m >> v) & 1) && (D.in[v] & m) == 0 && acyc[m ^ (1 << v)]) { acyc[m] = 1; break; }
    int all = N - 1;
    for (int a3 = 0; a3 < N; a3++) {
        if (!acyc[a3]) continue;
        int H = all ^ a3;
        if (H == 0 || !D.is_sf_mask(H)) continue;
        bool ok_np = true;
        for (int v = 0; v < n; v++)
            if (((a3 >> v) & 1) && (D.in[v] & H) == 0) { ok_np = false; break; }
        if (!ok_np) continue;
        for (int a1 = H; ; a1 = (a1 - 1) & H) {
            if (acyc[a1] && acyc[H ^ a1]) return true;
            if (a1 == 0) break;
        }
    }
    return false;
}

int count_disj_qk_pairs(const Digraph& D) {
    int n = D.n;
    vector<u64> qks;
    for (u64 m = 1; m < (1ULL << n); m++) if (D.is_qk(m)) qks.push_back(m);
    int pairs = 0;
    for (size_t i = 0; i < qks.size(); i++)
        for (size_t j = i + 1; j < qks.size(); j++)
            if ((qks[i] & qks[j]) == 0) pairs++;
    return pairs;
}

// K3-peeling on 3-acyclic D = A1 u A2 u A3:
// 1. K3 = OK(A3), rem = D - N^+[K3] (subdigraph of A1 u A2, hence 2-OKP!)
// 2. Active-source peel rem -> I, S_iso, R_sf
// 3. Two disjoint QKs (Q1, Q2) of R_sf
// 4. For Q0 in {Q1, Q2}, B = I | Q0; extend by K3_add = K3 \ N^+(B) and U = S_iso \ reach2(B | K3_add)
int eval_k3_peel(const Digraph& D, u64 A1, u64 A2, u64 A3) {
    u64 all = (1ULL << D.n) - 1ULL;
    u64 K3 = ok_acyclic(D, A3);
    u64 rem = all & ~(K3 | nplus(D, K3, all));
    u64 I = 0;
    while (true) {
        int pick = -1;
        for (int s = 0; s < D.n; s++) {
            if (!((rem >> s) & 1ULL)) continue;
            if ((D.in[s] & rem) != 0 || (D.out[s] & rem) == 0) continue;
            pick = s; break;
        }
        if (pick == -1) break;
        I |= (1ULL << pick);
        rem &= ~((1ULL << pick) | D.out[pick]);
    }
    u64 S_iso = 0;
    for (int s = 0; s < D.n; s++)
        if (((rem >> s) & 1ULL) && (D.in[s] & rem) == 0) S_iso |= (1ULL << s);
    u64 R_sf = rem & ~S_iso;
    auto [Q1, Q2] = two_set_2okp(D, R_sf, A1, A2);
    int best = 999;
    for (u64 Q0 : {Q1, Q2}) {
        u64 B = I | Q0;
        u64 Kadd = K3 & ~nplus(D, B, all);
        u64 Q = B | Kadd;
        u64 U = S_iso & ~D.reach2(Q);
        Q |= U;
        if (D.is_qk(Q)) best = min(best, __builtin_popcountll(Q));
    }
    return best;
}

int main() {
    // 1. Test 14-vertex oriented hubless P7-pendant digraphs: i -> 7+i -> (i+shift) % 7!
    for (int shift = 1; shift <= 6; shift++) {
        Digraph G(14);
        for (int i = 0; i < 7; i++) {
            for (int d : {1, 2, 4}) G.add_arc(i, (i + d) % 7);
            G.add_arc(i, 7 + i);
            G.add_arc(7 + i, (i + shift) % 7);
        }
        bool tc1 = has_true_case1(G);
        int dp = count_disj_qk_pairs(G);
        cout << "P7_14_ori(shift=" << shift << "): ori=" << G.is_oriented()
             << " SC=" << G.is_sc() << " disj_pairs=" << dp << " true_case1=" << tc1 << "\n";
    }
    // Also test 14v with z_i -> 0 for all i!=0, and z_0 -> 1!
    {
        Digraph G(14);
        for (int i = 0; i < 7; i++) {
            for (int d : {1, 2, 4}) G.add_arc(i, (i + d) % 7);
            G.add_arc(i, 7 + i);
            G.add_arc(7 + i, (i == 0 ? 1 : 0));
        }
        cout << "P7_14_ori(to_0_1): ori=" << G.is_oriented()
             << " SC=" << G.is_sc() << " disj_pairs=" << count_disj_qk_pairs(G)
             << " true_case1=" << has_true_case1(G) << "\n";
    }

    // 2. Test K3-peeling on P7^{<->} (n=14) and P7^{ori} (n=15) across a 3-acyclic partition!
    // Partition of P7: A3={0}, A1={1,2,4}, A2={3,5,6} (check acyclicity: 1->2->4, 3->5->6!)
    {
        Digraph P7ori(15);
        for (int i = 0; i < 7; i++) {
            for (int d : {1, 2, 4}) P7ori.add_arc(i, (i + d) % 7);
            P7ori.add_arc(i, 7 + i);
            P7ori.add_arc(7 + i, 14);
        }
        P7ori.add_arc(14, 0);
        u64 A3 = (1ULL << 0);
        u64 A1 = (1ULL << 1) | (1ULL << 2) | (1ULL << 3) | (1ULL << 14);
        u64 A2 = ((1ULL << 15) - 1ULL) & ~(A1 | A3); // {4,5,6} u {7..13}
        // Check A1, A2, A3 acyclic!
        cout << "P7^ori K3-peel(A3={0}): best=" << eval_k3_peel(P7ori, A1, A2, A3)
             << " (<=7), 3perm=" << min({eval_k3_peel(P7ori, A1, A2, A3),
                                         eval_k3_peel(P7ori, A2, A3, A1),
                                         eval_k3_peel(P7ori, A3, A1, A2)}) << "\n";
    }

    // 3. Stress-test K3-peeling (3-perm) on 50,000 random 3-acyclic digraphs (with digons & sinks)!
    mt19937_64 rng(54321);
    int total = 0, fail1 = 0, fail3 = 0;
    for (int trial = 0; trial < 60000; trial++) {
        int n = 6 + (rng() % 19);
        int m1 = 1 + rng() % (n - 2);
        int m2 = 1 + rng() % (n - m1 - 1);
        u64 A[3] = {0, 0, 0};
        for (int i = 0; i < m1; i++) A[0] |= (1ULL << i);
        for (int i = m1; i < m1 + m2; i++) A[1] |= (1ULL << i);
        for (int i = m1 + m2; i < n; i++) A[2] |= (1ULL << i);
        Digraph D(n);
        double p_in = (trial % 3 == 0) ? 0.35 : (trial % 3 == 1) ? 0.12 : 0.55;
        double p_dig = (trial % 2 == 0) ? 0.0 : 0.25;
        int lo[3] = {0, m1, m1 + m2}, hi[3] = {m1, m1 + m2, n};
        for (int c = 0; c < 3; c++)
            for (int i = lo[c]; i < hi[c]; i++)
                for (int j = i + 1; j < hi[c]; j++)
                    if (uniform_real_distribution<>(0, 1)(rng) < p_in) D.add_arc(i, j);
        for (int c1 = 0; c1 < 3; c1++)
            for (int c2 = c1 + 1; c2 < 3; c2++)
                for (int i = lo[c1]; i < hi[c1]; i++)
                    for (int j = lo[c2]; j < hi[c2]; j++) {
                        double r = uniform_real_distribution<>(0, 1)(rng);
                        if (r < p_in) {
                            D.add_arc(i, j);
                            if (uniform_real_distribution<>(0, 1)(rng) < p_dig) D.add_arc(j, i);
                        } else if (r < 2 * p_in) D.add_arc(j, i);
                    }
        if (!D.is_source_free()) continue;
        total++;
        int half = n / 2;
        int b1 = eval_k3_peel(D, A[0], A[1], A[2]);
        int b3 = min({b1, eval_k3_peel(D, A[1], A[2], A[0]), eval_k3_peel(D, A[2], A[0], A[1])});
        if (b1 > half) fail1++;
        if (b3 > half) fail3++;
    }
    cout << "3-Acyclic K3-peel: total=" << total << " fail_1=" << fail1 << " fail_3perm=" << fail3 << "\n";
    return 0;
}
