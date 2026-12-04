#include <bits/stdc++.h>
using namespace std;

using u32 = uint32_t;

struct Digraph {
    int n;
    u32 out[32]{}, in[32]{};
    int col[32]{};

    void clear(int n_) {
        n = n_;
        for (int i = 0; i < n; ++i) { out[i] = in[i] = 0; col[i] = 0; }
    }
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    bool weakly_connected() const {
        u32 vis = 1u;
        queue<int> q; q.push(0);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            u32 nb = (out[u] | in[u]) & ~vis;
            while (nb) { int v = __builtin_ctz(nb); nb &= nb - 1; vis |= (1u << v); q.push(v); }
        }
        return vis == ((1u << n) - 1u);
    }
    u32 Np(u32 S) const {
        u32 res = 0, x = S;
        while (x) { int v = __builtin_ctz(x); x &= x - 1; res |= out[v]; }
        return res;
    }
    u32 Nm(u32 S) const {
        u32 res = 0, x = S;
        while (x) { int v = __builtin_ctz(x); x &= x - 1; res |= in[v]; }
        return res;
    }
    u32 Np_closed(u32 S) const { return S | Np(S); }
    u32 Npp_closed(u32 S) const { return Np_closed(Np_closed(S)); }
    bool is_indep(u32 S) const {
        u32 x = S;
        while (x) { int v = __builtin_ctz(x); x &= x - 1; if (out[v] & S) return false; }
        return true;
    }
    bool is_qk(u32 S) const {
        u32 all = (1u << n) - 1u;
        return is_indep(S) && (Npp_closed(S) == all);
    }
};

u32 find_ok(const Digraph& D, u32 S) {
    if (S == 0) return 0;
    u32 adj[32];
    for (int i = 0; i < D.n; ++i) adj[i] = (D.out[i] | D.in[i]) & S;
    u32 ans = 0;
    bool found = false;
    function<void(int, u32, u32)> dfs = [&](int idx, u32 cur, u32 avail) {
        if (found) return;
        if ((D.Np_closed(cur) & S) == S) { ans = cur; found = true; return; }
        u32 rem = avail & (~((1u << idx) - 1u));
        while (rem && !found) {
            int v = __builtin_ctz(rem);
            rem &= rem - 1;
            dfs(v + 1, cur | (1u << v), avail & ~adj[v] & ~(1u << v));
        }
    };
    dfs(0, 0, S);
    assert(found);
    return ans;
}

pair<u32, u32> lane104_2okp(const Digraph& D, u32 A1, u32 A2) {
    u32 H = A1 | A2;
    if (H == 0) return {0, 0};
    u32 X = A2 & ~D.Np(A1);
    u32 tA1 = A1 | X, tA2 = A2 & ~X;
    u32 U = tA1 & ~D.Np(tA2);
    u32 KU = find_ok(D, U);
    u32 Wp = tA2 & ~D.Np(KU);
    u32 KW = find_ok(D, Wp);
    u32 Q1 = KU | KW;
    u32 B1 = tA1 & ~KU, Y = tA2 & ~KW;
    u32 Y0 = Y & ~D.Np(B1);
    u32 KY0 = find_ok(D, Y0);
    u32 B1p = B1 & ~D.Np(KY0);
    u32 KB1p = find_ok(D, B1p);
    return {Q1, KY0 | KB1p};
}

u32 lane109_Q1_sub(const Digraph& D, u32 A1, u32 A2, u32 I) {
    u32 X = A2 & ~D.Np(A1);
    u32 tA1 = A1 | X, tA2 = A2 & ~X;
    u32 U = tA1 & ~D.Np(tA2);
    u32 R1 = 0, x = I;
    while (x) {
        int r = __builtin_ctz(x); x &= x - 1;
        if ((D.in[r] & (U | tA2)) == 0) R1 |= (1u << r);
    }
    u32 KU = find_ok(D, U & ~D.Np(R1));
    u32 Wp = tA2 & ~(D.Np(R1) | D.Np(KU));
    u32 KW = find_ok(D, Wp);
    return R1 | KU | KW;
}

// Count how many of the 15 choices succeed for J1 (disjoint QKs, and N+-cover)
pair<int,int> count_J1_15(const Digraph& D) {
    u32 all = (1u << D.n) - 1u;
    u32 C[5]{};
    for (int i = 0; i < D.n; ++i) C[D.col[i]] |= (1u << i);
    const int pairs[3][4] = {{0,1,2,3}, {0,2,1,3}, {0,3,1,2}};
    int ok_d = 0, ok_c = 0;
    for (int c = 0; c < 5; ++c) {
        int o[4], idx = 0;
        for (int k = 0; k < 5; ++k) if (k != c) o[idx++] = k;
        u32 I = C[c];
        u32 Dp = all & ~D.Np_closed(I);
        u32 rem = Dp, K0 = 0;
        while (true) {
            u32 srcs = 0, y = rem;
            while (y) { int v = __builtin_ctz(y); y &= y - 1; if ((D.in[v] & rem) == 0) srcs |= (1u << v); }
            if (srcs == 0) break;
            K0 |= srcs;
            rem &= ~(srcs | (D.Np(srcs) & rem));
        }
        for (int p = 0; p < 3; ++p) {
            u32 A1 = C[o[pairs[p][0]]] | C[o[pairs[p][1]]];
            u32 A2 = C[o[pairs[p][2]]] | C[o[pairs[p][3]]];
            auto [P1, P2] = lane104_2okp(D, A1 & rem, A2 & rem);
            u32 Q1s[2] = { (I & ~D.Np(K0 | P1)) | K0 | P1, (I & ~D.Np(K0 | P2)) | K0 | P2 };
            bool d = false, cv = false;
            for (int i = 0; i < 2; ++i) {
                u32 Q1 = Q1s[i];
                u32 Q2a = lane109_Q1_sub(D, A1 & ~Q1, A2 & ~Q1, I & ~Q1);
                u32 Q2b = lane109_Q1_sub(D, A2 & ~Q1, A1 & ~Q1, I & ~Q1);
                for (u32 Q2 : {Q2a, Q2b}) {
                    if ((Q1 & Q2) == 0 && D.is_qk(Q2)) {
                        d = true;
                        if ((D.Np_closed(Q1) | D.Np_closed(Q2)) == all) cv = true;
                    }
                }
            }
            if (d) ok_d++;
            if (cv) ok_c++;
        }
    }
    return {ok_d, ok_c};
}

// Check if Iterated Shift + Two-Sided Absorption reduces (A1, A2, I) to Case 1 (or 2-OKP)
// One-sided OKP-to-OKP shift: move X_in = A2 \ N+(A1) into A1, OR X_out = A2 \ N-(A1) into A1,
// then absorb Z_j^in, Z_j^out from I into A_j, repeat until fixed point!
bool iter_shift_abs_closes(const Digraph& D, u32 A1, u32 A2, u32 I) {
    u32 all = (1u << D.n) - 1u;
    // Try both shift directions (in-shift and out-shift, A2->A1 and A1->A2)
    auto run_one = [&](u32 a1, u32 a2, u32 remI, int mode) -> bool {
        for (int it = 0; it < 10; ++it) {
            u32 oldI = remI;
            // Shift step
            if (mode == 0) { u32 X = a2 & ~D.Np(a1); a1 |= X; a2 &= ~X; }
            else if (mode == 1) { u32 X = a2 & ~D.Nm(a1); a1 |= X; a2 &= ~X; }
            else if (mode == 2) { u32 X = a1 & ~D.Np(a2); a2 |= X; a1 &= ~X; }
            else if (mode == 3) { u32 X = a1 & ~D.Nm(a2); a2 |= X; a1 &= ~X; }
            // Simultaneous two-sided IS absorption
            u32 z1 = 0, z2 = 0, nextI = 0, x = remI;
            while (x) {
                int r = __builtin_ctz(x); x &= x - 1;
                if ((D.in[r] & a1) == 0 || (D.out[r] & a1) == 0) z1 |= (1u << r);
                else if ((D.in[r] & a2) == 0 || (D.out[r] & a2) == 0) z2 |= (1u << r);
                else nextI |= (1u << r);
            }
            a1 |= z1; a2 |= z2; remI = nextI;
            if (remI == oldI) break;
        }
        u32 H = all & ~remI;
        u32 y = H;
        while (y) { int v = __builtin_ctz(y); y &= y - 1; if ((D.in[v] & H) == 0) return false; }
        return true;
    };
    for (int m = 0; m < 4; ++m) if (run_one(A1, A2, I, m)) return true;
    return false;
}

int count_thmA_case2(const Digraph& D) {
    u32 C[5]{};
    for (int i = 0; i < D.n; ++i) C[D.col[i]] |= (1u << i);
    u32 all = (1u << D.n) - 1u;
    const int pairs[3][4] = {{0,1,2,3}, {0,2,1,3}, {0,3,1,2}};
    int cnt = 0;
    for (int c = 0; c < 5; ++c) {
        int o[4], idx = 0;
        for (int k = 0; k < 5; ++k) if (k != c) o[idx++] = k;
        u32 I = C[c];
        for (int p = 0; p < 3; ++p) {
            u32 A1 = C[o[pairs[p][0]]] | C[o[pairs[p][1]]];
            u32 A2 = C[o[pairs[p][2]]] | C[o[pairs[p][3]]];
            u32 I_rem = 0, x = I;
            while (x) {
                int r = __builtin_ctz(x); x &= x - 1;
                if ((D.in[r] & A1) && (D.out[r] & A1) && (D.in[r] & A2) && (D.out[r] & A2))
                    I_rem |= (1u << r);
            }
            u32 H = all & ~I_rem;
            bool has_src = false;
            u32 y = H;
            while (y) { int v = __builtin_ctz(y); y &= y - 1; if ((D.in[v] & H) == 0) { has_src = true; break; } }
            if (has_src) cnt++;
        }
    }
    return cnt;
}

int main() {
    mt19937_64 rng(202612);
    cout << "=== 1. SA Attack on Algorithm J1 (best-of-15) on connected 5-col digraphs ===\n";
    for (int n : {8, 10, 12, 14}) {
        int min_d = 15, min_c = 15, evals = 0;
        for (int r = 0; r < 25; ++r) {
            Digraph D;
            while (true) {
                D.clear(n);
                for (int i = 0; i < n; ++i) D.col[i] = i % 5;
                for (int u = 0; u < n; ++u)
                    for (int v = u + 1; v < n; ++v) {
                        if (D.col[u] == D.col[v]) continue;
                        if (uniform_real_distribution<double>(0,1)(rng) < 0.45) {
                            if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                        }
                    }
                if (D.source_free() && D.weakly_connected()) break;
            }
            auto [cd, cc] = count_J1_15(D);
            evals++;
            min_d = min(min_d, cd); min_c = min(min_c, cc);
            double curE = cd * 10.0 + cc;
            for (int s = 0; s < 600; ++s) {
                int u = rng() % n, v = rng() % n;
                if (u == v || D.col[u] == D.col[v]) continue;
                Digraph N = D;
                int m = rng() % 3;
                if (m == 0) {
                    if (N.has_arc(u, v)) { N.del_arc(u, v); N.add_arc(v, u); }
                    else if (N.has_arc(v, u)) { N.del_arc(v, u); N.add_arc(u, v); }
                    else N.add_arc(u, v);
                } else if (m == 1) {
                    if (N.has_arc(u, v)) N.del_arc(u, v);
                    else if (!N.has_arc(v, u)) N.add_arc(u, v);
                } else { N.del_arc(u, v); N.del_arc(v, u); }
                if (!N.source_free() || !N.weakly_connected()) continue;
                auto [nd, nc] = count_J1_15(N);
                evals++;
                double nE = nd * 10.0 + nc;
                double T = max(0.1, 8.0 * (1.0 - (double)s / 600.0));
                if (nE <= curE || uniform_real_distribution<double>(0,1)(rng) < exp((curE - nE) / T)) {
                    D = N; curE = nE; cd = nd; cc = nc;
                    min_d = min(min_d, cd); min_c = min(min_c, cc);
                }
            }
        }
        cout << "n=" << n << " evals=" << evals << " min_J1_disj=" << min_d << "/15 min_J1_cov=" << min_c << "/15\n";
    }

    cout << "=== 2. Iterated Shift + Absorption on 15/15 ThmA-irreducible 5-col digraphs (n=12, 13) ===\n";
    for (int n : {12, 13}) {
        int found_irred = 0, closed_by_iter = 0, closed_by_j1 = 0;
        for (int r = 0; r < 60 && found_irred < 20; ++r) {
            Digraph D;
            while (true) {
                D.clear(n);
                for (int i = 0; i < n; ++i) D.col[i] = i % 5;
                for (int u = 0; u < n; ++u)
                    for (int v = u + 1; v < n; ++v) {
                        if (D.col[u] == D.col[v]) continue;
                        if (uniform_real_distribution<double>(0,1)(rng) < 0.4) {
                            if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                        }
                    }
                if (D.source_free()) break;
            }
            int cur = count_thmA_case2(D);
            for (int s = 0; s < 1500 && cur < 15; ++s) {
                int u = rng() % n, v = rng() % n;
                if (u == v || D.col[u] == D.col[v]) continue;
                Digraph N = D;
                int m = rng() % 3;
                if (m == 0) {
                    if (N.has_arc(u, v)) { N.del_arc(u, v); N.add_arc(v, u); }
                    else if (N.has_arc(v, u)) { N.del_arc(v, u); N.add_arc(u, v); }
                    else N.add_arc(u, v);
                } else if (m == 1) {
                    if (N.has_arc(u, v)) N.del_arc(u, v);
                    else if (!N.has_arc(v, u)) N.add_arc(u, v);
                } else { N.del_arc(u, v); N.del_arc(v, u); }
                if (!N.source_free()) continue;
                int nv = count_thmA_case2(N);
                double T = max(0.05, 2.0 * (1.0 - (double)s / 1500.0));
                if (nv >= cur || uniform_real_distribution<double>(0,1)(rng) < exp((nv - cur) / T)) {
                    D = N; cur = nv;
                }
            }
            if (cur == 15) {
                found_irred++;
                u32 C[5]{};
                for (int i = 0; i < n; ++i) C[D.col[i]] |= (1u << i);
                const int pairs[3][4] = {{0,1,2,3}, {0,2,1,3}, {0,3,1,2}};
                bool iter_ok = false;
                for (int c = 0; c < 5 && !iter_ok; ++c) {
                    int o[4], idx = 0;
                    for (int k = 0; k < 5; ++k) if (k != c) o[idx++] = k;
                    for (int p = 0; p < 3 && !iter_ok; ++p) {
                        u32 A1 = C[o[pairs[p][0]]] | C[o[pairs[p][1]]];
                        u32 A2 = C[o[pairs[p][2]]] | C[o[pairs[p][3]]];
                        if (iter_shift_abs_closes(D, A1, A2, C[c])) iter_ok = true;
                    }
                }
                if (iter_ok) closed_by_iter++;
                auto [jd, jc] = count_J1_15(D);
                if (jc > 0) closed_by_j1++;
            }
        }
        cout << "n=" << n << ": found " << found_irred << " 15/15 ThmA-irred; closed_by_IterShiftAbs="
             << closed_by_iter << "/" << found_irred << ", closed_by_J1_cov=" << closed_by_j1 << "/" << found_irred << "\n";
    }
    return 0;
}
