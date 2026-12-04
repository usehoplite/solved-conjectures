#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;

struct Digraph3 {
    int n;
    u64 out[64], in[64];
    u64 A[3];
    Digraph3(int n_=0) : n(n_) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
        A[0] = A[1] = A[2] = 0;
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
    }
    u64 Np(u64 S) const {
        u64 r = 0;
        while (S) { int u = __builtin_ctzll(S); S &= S - 1; r |= out[u]; }
        return r;
    }
    bool is_indep(u64 Q) const {
        u64 t = Q;
        while (t) { int u = __builtin_ctzll(t); t &= t - 1; if (out[u] & Q) return false; }
        return true;
    }
    u64 reach2(u64 Q, u64 V) const {
        u64 r1 = (Q | Np(Q)) & V;
        return (r1 | Np(r1)) & V;
    }
    bool is_qk(u64 Q) const {
        u64 all = (n == 64 ? ~0ULL : ((1ULL << n) - 1));
        return is_indep(Q) && reach2(Q, all) == all;
    }
};

u64 ok_acyclic(const Digraph3& D, u64 S) {
    u64 K = 0, rem = S;
    while (rem) {
        u64 srcs = 0, t = rem;
        while (t) { int u = __builtin_ctzll(t); t &= t - 1; if ((D.in[u] & rem) == 0) srcs |= (1ULL << u); }
        if (!srcs) return ~0ULL;
        int u = __builtin_ctzll(srcs);
        K |= (1ULL << u);
        rem &= ~((1ULL << u) | (D.out[u] & rem));
    }
    return K;
}

pair<u64, u64> two_set_2okp(const Digraph3& D, u64 V, u64 A1, u64 A2) {
    A1 &= V; A2 &= V;
    auto NpV = [&](u64 S) { return D.Np(S) & V; };
    u64 X = A2 & ~NpV(A1);
    u64 tA1 = A1 | X;
    u64 tA2 = A2 & ~X;
    u64 U = tA1 & ~NpV(tA2);
    u64 KU = ok_acyclic(D, U);
    u64 Wp = tA2 & ~NpV(KU);
    u64 KWp = ok_acyclic(D, Wp);
    u64 Q1 = KU | KWp;
    u64 B1 = tA1 & ~KU;
    u64 Y = tA2 & ~KWp;
    u64 Y0 = Y & ~NpV(B1);
    u64 KY0 = ok_acyclic(D, Y0);
    u64 B1p = B1 & ~NpV(KY0);
    u64 KB1p = ok_acyclic(D, B1p);
    u64 Q2 = KY0 | KB1p;
    return {Q1, Q2};
}

struct PeelRes { u64 I, S_iso, R_sf; };
PeelRes peel_active(const Digraph3& D, u64 V) {
    u64 rem = V, I = 0, S_iso = 0;
    while (rem) {
        u64 srcs = 0, t = rem;
        while (t) { int u = __builtin_ctzll(t); t &= t - 1; if ((D.in[u] & rem) == 0) srcs |= (1ULL << u); }
        if (!srcs) break;
        u64 act = 0, s2 = srcs;
        while (s2) { int u = __builtin_ctzll(s2); s2 &= s2 - 1; if (D.out[u] & rem) act |= (1ULL << u); }
        if (act) {
            int u = __builtin_ctzll(act);
            I |= (1ULL << u);
            rem &= ~((1ULL << u) | (D.out[u] & rem));
        } else {
            S_iso |= srcs;
            rem &= ~srcs;
        }
    }
    return {I, S_iso, rem};
}

// Iterative K3-Peeling for cyclic permutation (p0, p1, p2) where A[p2] is K3-part
int eval_k3_perm(const Digraph3& D, int p0, int p1, int p2, int& invalid_cnt) {
    int n = D.n;
    u64 all = (1ULL << n) - 1;
    u64 K3 = ok_acyclic(D, D.A[p2]);
    u64 R = all & ~(K3 | D.Np(K3));
    auto pr = peel_active(D, R);
    auto [Q1, Q2] = two_set_2okp(D, pr.R_sf, D.A[p0], D.A[p1]);
    int best = 999;
    for (u64 Q : {Q1, Q2}) {
        u64 B = pr.I | Q;
        u64 K = K3, W = 0;
        while (true) {
            u64 K_new = K & ~D.Np(B | W);
            u64 W_new = W | (pr.S_iso & ~D.reach2(K_new | B | W, all));
            if (K_new == K && W_new == W) break;
            K = K_new; W = W_new;
        }
        u64 QK = K | B | W;
        if (!D.is_qk(QK)) invalid_cnt++;
        else best = min(best, __builtin_popcountll(QK));
    }
    return best;
}

int eval_3perm(const Digraph3& D, int& invalid_cnt) {
    int b0 = eval_k3_perm(D, 0, 1, 2, invalid_cnt);
    int b1 = eval_k3_perm(D, 1, 2, 0, invalid_cnt);
    int b2 = eval_k3_perm(D, 2, 0, 1, invalid_cnt);
    return min({b0, b1, b2});
}

Digraph3 gen_3acyc(int n, mt19937_64& rng, double p_in, double p_cross, bool sink_rich) {
    Digraph3 D(n);
    for (int i = 0; i < n; i++) D.A[i % 3] |= (1ULL << i);
    auto can = [&](int u, int v) {
        if (u == v) return false;
        if ((u % 3) == (v % 3) && u > v) return false;
        return true;
    };
    uniform_real_distribution<double> U(0.0, 1.0);
    int sink_start = sink_rich ? (n * 2) / 3 : n;
    for (int i = 0; i < sink_start; i++) {
        for (int j = 0; j < n; j++) {
            if (!can(i, j)) continue;
            double p = ((i % 3) == (j % 3)) ? p_in : p_cross;
            if (U(rng) < p) D.add_arc(i, j);
        }
    }
    for (int i = 0; i < n; i++) {
        if (D.in[i] == 0) {
            for (int tries = 0; tries < 30; tries++) {
                int j = rng() % sink_start;
                if (can(j, i)) { D.add_arc(j, i); break; }
            }
            if (D.in[i] == 0) {
                for (int j = 0; j < n; j++) if (can(j, i)) { D.add_arc(j, i); break; }
            }
        }
    }
    return D;
}

int main() {
    mt19937_64 rng(153888);
    int total = 0, invalid_cnt = 0, ce_3perm = 0;
    int max_margin = -999;

    for (int restart = 0; restart < 1200; restart++) {
        int n = 12 + (rng() % 19); // n = 12..30
        bool sink_rich = (restart % 2 == 1);
        Digraph3 D = gen_3acyc(n, rng, 0.18, 0.18, sink_rich);
        int half = n / 2;
        int cur = eval_3perm(D, invalid_cnt);
        for (int st = 0; st < 250; st++) {
            total++;
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            if ((u % 3) == (v % 3) && u > v) swap(u, v);
            bool had = (D.out[u] >> v) & 1;
            if (had) {
                if (__builtin_popcountll(D.in[v]) <= 1) continue;
                D.del_arc(u, v);
            } else {
                D.add_arc(u, v);
            }
            int nxt = eval_3perm(D, invalid_cnt);
            max_margin = max(max_margin, nxt - half);
            if (nxt > half) {
                ce_3perm++;
                if (ce_3perm <= 5) {
                    cout << "CE TO 3-PERM ITER K3-PEELING! n=" << n << " half=" << half
                         << " best_3perm=" << nxt << " sink_rich=" << sink_rich << "\n";
                    cout << "edges=[";
                    for (int i = 0; i < n; i++) {
                        u64 o = D.out[i];
                        while (o) { int j = __builtin_ctzll(o); o &= o - 1; cout << "(" << i << "," << j << "),"; }
                    }
                    cout << "]\n";
                }
            }
            double temp = 1.0 * (1.0 - (double)st / 250.0) + 0.05;
            if (nxt >= cur || uniform_real_distribution<double>(0, 1)(rng) < exp((double)(nxt - cur) / temp)) {
                cur = nxt;
            } else {
                if (had) D.add_arc(u, v); else D.del_arc(u, v);
            }
        }
    }
    cout << "SUMMARY: total=" << total << " invalid_qks=" << invalid_cnt
         << " ce_3perm=" << ce_3perm << " max_margin=" << max_margin << "\n";
    return 0;
}
