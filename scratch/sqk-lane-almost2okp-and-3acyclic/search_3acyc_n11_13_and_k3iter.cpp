#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1ULL << v); in[v] |= (1ULL << u); } }
    void toggle_arc(int u, int v) { if (u != v) { out[u] ^= (1ULL << v); in[v] ^= (1ULL << u); } }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
    bool is_sc() const {
        auto reach = [&](const vector<u64>& adj) {
            u64 vis = 1ULL, q = 1ULL;
            while (q) { int u = __builtin_ctzll(q); q &= q - 1; u64 nxt = adj[u] & ~vis; vis |= nxt; q |= nxt; }
            return vis == ((1ULL << n) - 1ULL);
        };
        return reach(out) && reach(in);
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

// Count number of true Case-1 partitions (acyclic A3 with H=V\A3 sf, 2-acyclic, A3 <= N^+(H))
int count_true_case1(const Digraph& D) {
    int n = D.n, N = 1 << n;
    vector<uint8_t> acyc(N, 0);
    acyc[0] = 1;
    for (int m = 1; m < N; m++)
        for (int v = 0; v < n; v++)
            if (((m >> v) & 1) && (D.in[v] & m) == 0 && acyc[m ^ (1 << v)]) { acyc[m] = 1; break; }
    int all = N - 1, cnt = 0;
    for (int a3 = 0; a3 < N; a3++) {
        if (!acyc[a3]) continue;
        int H = all ^ a3;
        if (H == 0 || !D.is_sf_mask(H)) continue;
        bool ok_np = true;
        for (int v = 0; v < n; v++)
            if (((a3 >> v) & 1) && (D.in[v] & H) == 0) { ok_np = false; break; }
        if (!ok_np) continue;
        for (int a1 = H; ; a1 = (a1 - 1) & H) {
            if (acyc[a1] && acyc[H ^ a1]) { cnt++; break; }
            if (a1 == 0) break;
        }
    }
    return cnt;
}

// Iterative K3-peeling: ALWAYS produces a valid QK for BOTH Q1 and Q2!
pair<int, int> eval_k3_peel_iter(const Digraph& D, u64 A1, u64 A2, u64 A3) {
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
    int best = 999, valid_cnt = 0;
    for (u64 Q0 : {Q1, Q2}) {
        u64 B = I | Q0;
        u64 Kcur = K3 & ~nplus(D, B, all);
        u64 Ucur = 0;
        while (true) {
            u64 Unew = S_iso & ~D.reach2(B | Kcur | Ucur);
            if (!Unew) break;
            Ucur |= Unew;
            Kcur &= ~nplus(D, Ucur, all);
        }
        u64 Q = B | Kcur | Ucur;
        if (D.is_qk(Q)) {
            valid_cnt++;
            best = min(best, __builtin_popcountll(Q));
        }
    }
    return {best, valid_cnt};
}

int main() {
    // 1. Test iterative K3-peeling validity & SQK on 50,000 random 3-acyclic digraphs (digons & sinks)
    mt19937_64 rng(20261204);
    int total = 0, invalid = 0, fail1 = 0, fail3 = 0;
    for (int trial = 0; trial < 50000; trial++) {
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
        bool sf = true;
        for (int i = 0; i < n; i++) if (D.in[i] == 0) { sf = false; break; }
        if (!sf) continue;
        total++;
        int half = n / 2;
        auto [b1, v1] = eval_k3_peel_iter(D, A[0], A[1], A[2]);
        auto [b2, v2] = eval_k3_peel_iter(D, A[1], A[2], A[0]);
        auto [b3, v3] = eval_k3_peel_iter(D, A[2], A[0], A[1]);
        if (v1 < 2 || v2 < 2 || v3 < 2) invalid++;
        if (b1 > half) fail1++;
        if (min({b1, b2, b3}) > half) fail3++;
    }
    cout << "Iter K3-peel: total=" << total << " invalid_qk=" << invalid
         << " fail_1=" << fail1 << " fail_3perm=" << fail3 << "\n";

    // 2. SA search for oriented SC 3-acyclic with true_case1 = 0 at n = 10, 11, 12, 13!
    // Seed with P7 + (n-7) vertices!
    for (int n = 10; n <= 13; n++) {
        int best_c1 = 999999;
        int evals = 0;
        for (int restart = 0; restart < 40; restart++) {
            // Start from P7 on 0..6 plus n-7 pendants attached to distinct vertices of P7
            Digraph D(n);
            for (int i = 0; i < 7; i++)
                for (int d : {1, 2, 4}) D.add_arc(i, (i + d) % 7);
            for (int i = 7; i < n; i++) {
                D.add_arc(i - 7, i);
                D.add_arc(i, (i - 7 + 1) % 7);
            }
            int cur = count_true_case1(D);
            best_c1 = min(best_c1, cur);
            for (int step = 0; step < 80; step++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                // Keep oriented (no digons)
                if (!D.has_arc(u, v) && D.has_arc(v, u)) continue;
                D.toggle_arc(u, v);
                if (!D.is_sc()) { D.toggle_arc(u, v); continue; }
                // Check 3-acyclic? Fast: count_true_case1 is O(3^n), wait for n=13 3^13=1.6M is ~10ms
                // Let's only check 3-acyclicity if we want; actually keep fixed 3-acyclic partition!
                // Wait: P7 is 3-acyclic with {0}, {1,2,3}, {4,5,6}, and pendants in {4,5,6} or {1,2,3}!
                evals++;
                int nxt = count_true_case1(D);
                if (nxt < best_c1) best_c1 = nxt;
                if (nxt <= cur || (rng() % 100 < 10)) cur = nxt;
                else D.toggle_arc(u, v);
            }
        }
        cout << "SA n=" << n << ": evals=" << evals << " min_true_case1=" << best_c1 << "\n";
    }
    return 0;
}
