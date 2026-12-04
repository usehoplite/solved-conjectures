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
    bool is_indep(u64 S) const {
        return (nplus(S) & S) == 0;
    }
    bool is_qk(u64 Q) const {
        if (!is_indep(Q)) return false;
        u64 d1 = Q | nplus(Q);
        u64 d2 = d1 | nplus(d1);
        u64 all = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
        return (d2 & all) == all;
    }
};

u64 bipartite_ok(const Digraph& D, u64 S, u64 C_a, u64 C_b) {
    u64 SA = S & C_a;
    u64 SB = S & C_b;
    u64 K = 0;
    while (true) {
        u64 UA = SA & ~D.nplus(SB);
        if (UA == 0) {
            K |= SB;
            break;
        }
        K |= UA;
        SA &= ~UA;
        SB &= ~D.nplus(UA);
    }
    return K;
}

u64 ok_shifted(const Digraph& D, u64 S, u64 A1, u64 Ca1, u64 Cb1, u64 X, u64 Ca2, u64 Cb2) {
    u64 SX = S & X;
    u64 S1 = S & A1;
    u64 KX = bipartite_ok(D, SX, Ca2, Cb2);
    u64 K1 = bipartite_ok(D, S1 & ~D.nplus(KX), Ca1, Cb1);
    return KX | K1;
}

struct Thm1Result {
    u64 Q1, Q2;
    u64 R1, KU, KW, B1, Y0, R2, KY0, KB1;
    u64 S_I;
    bool q1_ok, q2_ok, disj;
};

Thm1Result run_thm1(const Digraph& D, u64 Ca1, u64 Cb1, u64 Ca2, u64 Cb2, u64 I) {
    u64 A1 = Ca1 | Cb1;
    u64 A2 = Ca2 | Cb2;
    u64 H = A1 | A2;
    u64 X = A2 & ~D.nplus(A1);
    u64 tA1 = A1 | X;
    u64 tA2 = A2 & ~X;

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

    u64 S_I = H & ~D.nplus(H);

    Thm1Result res;
    res.Q1 = Q1; res.Q2 = Q2;
    res.R1 = R1; res.KU = KU; res.KW = KW;
    res.B1 = B1; res.Y0 = Y0; res.R2 = R2; res.KY0 = KY0; res.KB1 = KB1;
    res.S_I = S_I;
    res.q1_ok = D.is_qk(Q1);
    res.q2_ok = D.is_qk(Q2);
    res.disj = ((Q1 & Q2) == 0);
    return res;
}

bool test_routeB_B1(const Digraph& D, const Thm1Result& r, u64 Ca1, u64 Cb1, u64 Ca2, u64 Cb2, u64 I) {
    u64 A1 = Ca1 | Cb1;
    u64 A2 = Ca2 | Cb2;
    u64 X = A2 & ~D.nplus(A1);
    u64 d2 = r.Q2 | D.nplus(r.Q2) | D.nplus(D.nplus(r.Q2));
    u64 missed = (r.KU & r.S_I) & ~d2;
    if (missed == 0) return true;
    u64 Rforce = 0;
    u64 m = missed;
    while (m) {
        int s = __builtin_ctzll(m);
        m &= m - 1;
        u64 cand = D.in[s] & (I & ~r.R1);
        if (cand == 0) return false;
        int rs = __builtin_ctzll(cand);
        Rforce |= (1ULL << rs);
    }
    u64 R2p = r.R2 | Rforce;
    u64 KY0p = bipartite_ok(D, r.Y0 & ~D.nplus(R2p), Ca2, Cb2);
    u64 KB1p = ok_shifted(D, r.B1 & ~(D.nplus(R2p) | D.nplus(KY0p)), A1, Ca1, Cb1, X, Ca2, Cb2);
    u64 R2new = r.R2 | (Rforce & ~D.nplus(KY0p | KB1p));
    u64 Q2p = R2new | KY0p | KB1p;
    return D.is_qk(Q2p) && ((Q2p & r.Q1) == 0);
}

bool test_routeB_B2(const Digraph& D, const Thm1Result& r, u64 I) {
    u64 d2 = r.Q2 | D.nplus(r.Q2) | D.nplus(D.nplus(r.Q2));
    u64 missed = (r.KU & r.S_I) & ~d2;
    if (missed == 0) return true;
    u64 Rforce = 0;
    u64 m = missed;
    while (m) {
        int s = __builtin_ctzll(m);
        m &= m - 1;
        u64 cand = D.in[s] & (I & ~r.R1);
        int rs = __builtin_ctzll(cand);
        Rforce |= (1ULL << rs);
    }
    u64 Rf = Rforce & ~D.nplus(r.Q2);
    u64 Q2p = Rf | (r.Q2 & ~D.nplus(Rf));
    return D.is_qk(Q2p) && ((Q2p & r.Q1) == 0);
}

int count_30_choices(const Digraph& D, const array<u64, 5>& C, int* b1_cnt = nullptr, int* b2_cnt = nullptr) {
    int ok = 0, b1 = 0, b2 = 0;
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
            auto res = run_thm1(D, C[pairs[p][0]], C[pairs[p][1]], C[pairs[p][2]], C[pairs[p][3]], C[i]);
            assert(res.q1_ok && res.disj);
            if (res.q2_ok) ok++;
            if (b1_cnt && test_routeB_B1(D, res, C[pairs[p][0]], C[pairs[p][1]], C[pairs[p][2]], C[pairs[p][3]], C[i])) b1++;
            if (b2_cnt && test_routeB_B2(D, res, C[i])) b2++;
        }
    }
    if (b1_cnt) *b1_cnt = b1;
    if (b2_cnt) *b2_cnt = b2;
    return ok;
}

bool is_all_case2(const Digraph& D, const array<u64, 5>& C) {
    u64 all = (1ULL << D.n) - 1;
    for (int i = 0; i < 5; ++i) {
        if (D.is_source_free(all & ~C[i])) return false;
    }
    return true;
}

mt19937_64 rng(42);

Digraph random_5col(int n, double p_arc, bool allow_digons, array<u64, 5>& C, bool force_all_case2) {
    C.fill(0);
    vector<int> col(n);
    for (int i = 0; i < 5; ++i) { col[i] = i; C[i] |= (1ULL << i); }
    for (int i = 5; i < n; ++i) {
        col[i] = rng() % 5;
        C[col[i]] |= (1ULL << i);
    }
    Digraph D(n);
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            if (col[u] == col[v]) continue;
            bool uv_ok = !(force_all_case2 && v < 5 && col[u] != (v + 4) % 5);
            bool vu_ok = !(force_all_case2 && u < 5 && col[v] != (u + 4) % 5);
            if (allow_digons) {
                if (uv_ok && uniform_real_distribution<double>(0, 1)(rng) < p_arc) D.add_arc(u, v);
                if (vu_ok && uniform_real_distribution<double>(0, 1)(rng) < p_arc) D.add_arc(v, u);
            } else {
                if (uniform_real_distribution<double>(0, 1)(rng) < p_arc) {
                    if (uv_ok && vu_ok) {
                        if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                    } else if (uv_ok) D.add_arc(u, v);
                    else if (vu_ok) D.add_arc(v, u);
                }
            }
        }
    }
    for (int v = 0; v < n; ++v) {
        if (D.in[v] == 0) {
            if (force_all_case2 && v < 5) {
                int c = (v + 4) % 5;
                vector<int> cand;
                u64 m = C[c];
                while (m) { int u = __builtin_ctzll(m); m &= m - 1; cand.push_back(u); }
                int u = cand[rng() % cand.size()];
                D.add_arc(u, v);
                if (!allow_digons) D.out[v] &= ~(1ULL << u), D.in[u] &= ~(1ULL << v);
            } else {
                vector<int> cand;
                for (int u = 0; u < n; ++u) if (col[u] != col[v]) cand.push_back(u);
                int u = cand[rng() % cand.size()];
                D.add_arc(u, v);
                if (!allow_digons) D.out[v] &= ~(1ULL << u), D.in[u] &= ~(1ULL << v);
            }
        }
    }
    D.rebuild_in();
    return D;
}

int main() {
    int total_ac2 = 0;
    int min_30 = 31, min_b1 = 31, min_b2 = 31;
    long long single_thm1_fail = 0, single_b1_fail = 0, single_b2_fail = 0;
    long long single_total = 0;

    for (int trial = 0; trial < 20000; ++trial) {
        int n = 6 + (rng() % 15);
        double p = 0.15 + 0.65 * uniform_real_distribution<double>(0, 1)(rng);
        bool dig = (rng() & 1);
        array<u64, 5> C;
        Digraph D = random_5col(n, p, dig, C, true);
        if (!D.is_source_free((1ULL << n) - 1)) continue;
        if (!is_all_case2(D, C)) continue;
        total_ac2++;
        int b1 = 0, b2 = 0;
        int ok = count_30_choices(D, C, &b1, &b2);
        min_30 = min(min_30, ok);
        min_b1 = min(min_b1, b1);
        min_b2 = min(min_b2, b2);
        single_total += 30;
        single_thm1_fail += (30 - ok);
        single_b1_fail += (30 - b1);
        single_b2_fail += (30 - b2);
    }
    cout << "Random All-Case-2 5-col: " << total_ac2 << " digraphs (" << single_total << " choices)\n";
    cout << "  min_30=" << min_30 << "/30, single_thm1_fails=" << single_thm1_fail << "\n";
    cout << "  min_b1=" << min_b1 << "/30, single_b1_fails=" << single_b1_fail << "\n";
    cout << "  min_b2=" << min_b2 << "/30, single_b2_fails=" << single_b2_fail << "\n";

    int global_min_30 = 31;
    int global_min_b1 = 31;
    int global_min_b2 = 31;
    int sa_evals = 0;
    for (int restart = 0; restart < 120; ++restart) {
        int n = 8 + (restart % 13);
        bool dig = (restart & 1);
        array<u64, 5> C;
        Digraph D = random_5col(n, 0.35, dig, C, true);
        if (!D.is_source_free((1ULL << n) - 1) || !is_all_case2(D, C)) continue;
        vector<int> col(n);
        for (int c = 0; c < 5; ++c) for (int v = 0; v < n; ++v) if (C[c] & (1ULL << v)) col[v] = c;
        int cur_b1 = 0, cur_b2 = 0;
        int cur = count_30_choices(D, C, &cur_b1, &cur_b2);
        sa_evals++;
        global_min_30 = min(global_min_30, cur);
        global_min_b1 = min(global_min_b1, cur_b1);
        global_min_b2 = min(global_min_b2, cur_b2);
        double T = 2.0;
        for (int step = 0; step < 600; ++step) {
            T *= 0.993;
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
            int nb1 = 0, nb2 = 0;
            int nxt = count_30_choices(D2, C, &nb1, &nb2);
            sa_evals++;
            global_min_30 = min(global_min_30, nxt);
            global_min_b1 = min(global_min_b1, nb1);
            global_min_b2 = min(global_min_b2, nb2);
            int delta = nxt - cur;
            if (delta <= 0 || uniform_real_distribution<double>(0, 1)(rng) < exp(-delta / T)) {
                D = D2; cur = nxt;
            }
        }
    }
    cout << "SA All-Case-2 5-col (" << sa_evals << " evals): global_min_30=" << global_min_30
         << "/30, global_min_b1=" << global_min_b1 << "/30, global_min_b2=" << global_min_b2 << "/30\n";
    return 0;
}
