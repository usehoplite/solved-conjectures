#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
    int d_out(int u) const { return __builtin_popcountll(out[u]); }
    int d_in(int u) const { return __builtin_popcountll(in[u]); }
};

struct UInfo {
    uint64_t np, S, T, U;
    int a1, delta, t_sz, uplus_gap;
};

UInfo eval_v(const Digraph& D, int v) {
    uint64_t np = (1ULL << v) | D.out[v];
    uint64_t S = 0;
    for (int w = 0; w < D.n; w++) {
        if (!((np >> w) & 1ULL) && (D.in[w] & ~np) == 0) S |= (1ULL << w);
    }
    uint64_t nS = 0;
    for (uint64_t m = S; m; m &= m - 1) nS |= D.out[__builtin_ctzll(m)];
    uint64_t U = np | S | nS;
    uint64_t T = U & ~(np | S);
    int a1 = ((nS >> v) & 1ULL) ? 0 : 1;
    int s_cnt = __builtin_popcountll(S);
    int d_v = D.d_out(v);
    int t_cnt = __builtin_popcountll(T);
    return {np, S, T, U, a1, s_cnt - d_v, t_cnt, (s_cnt - d_v) - t_cnt};
}

bool verify_qk(const Digraph& D, uint64_t Q) {
    if (__builtin_popcountll(Q) > D.n / 2) return false;
    for (uint64_t m = Q; m; m &= m - 1) {
        int u = __builtin_ctzll(m);
        if (D.out[u] & Q) return false;
    }
    uint64_t dom1 = Q;
    for (uint64_t m = Q; m; m &= m - 1) dom1 |= D.out[__builtin_ctzll(m)];
    uint64_t dom2 = dom1;
    for (uint64_t m = dom1; m; m &= m - 1) dom2 |= D.out[__builtin_ctzll(m)];
    uint64_t all = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1ULL);
    return dom2 == all;
}

struct SolveStats {
    long long calls = 0, branchA = 0, branchB = 0, t_nonempty = 0, gap1_fires = 0, iso_pruned = 0;
};

bool solve_uplus(const Digraph& D, uint64_t& Q_out, SolveStats& st) {
    if (D.n == 0) { Q_out = 0; return true; }
    st.calls++;
    int best_v = -1;
    UInfo best_inf;
    for (int v = 0; v < D.n; v++) {
        if (!D.out[v]) continue;
        UInfo inf = eval_v(D, v);
        if (inf.uplus_gap <= 1) {
            if (best_v == -1 || inf.uplus_gap < best_inf.uplus_gap) {
                best_v = v;
                best_inf = inf;
            }
        }
    }
    if (best_v == -1) return false;
    if (best_inf.t_sz > 0) st.t_nonempty++;
    if (best_inf.uplus_gap == 1) st.gap1_fires++;

    uint64_t all = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1ULL);
    uint64_t H = all & ~best_inf.U;
    uint64_t Q_cur = 0;
    while (true) {
        int src = -1;
        for (uint64_t m = H; m; m &= m - 1) {
            int w = __builtin_ctzll(m);
            if ((D.in[w] & H) == 0) { src = w; break; }
        }
        if (src == -1) break;
        if ((D.out[src] & H) == 0) {
            H &= ~(1ULL << src);
            st.iso_pruned++;
        } else {
            Q_cur |= (1ULL << src);
            H &= ~((1ULL << src) | (D.out[src] & H));
        }
    }
    vector<int> verts;
    for (uint64_t m = H; m; m &= m - 1) verts.push_back(__builtin_ctzll(m));
    Digraph Hstar(verts.size());
    for (int i = 0; i < (int)verts.size(); i++)
        for (int j = 0; j < (int)verts.size(); j++)
            if (D.has_arc(verts[i], verts[j])) Hstar.add_arc(i, j);
    uint64_t Qstar_sub = 0;
    if (!solve_uplus(Hstar, Qstar_sub, st)) return false;
    uint64_t Qstar = 0;
    for (int i = 0; i < (int)verts.size(); i++)
        if ((Qstar_sub >> i) & 1ULL) Qstar |= (1ULL << verts[i]);
    uint64_t Qprime = Q_cur | Qstar;
    bool v_cov = (D.in[best_v] & Qprime) != 0;
    uint64_t Q0 = 0;
    if (best_inf.a1 == 0 || v_cov) {
        Q0 = best_inf.S;
        st.branchA++;
    } else {
        uint64_t S_dom = 0, remT = best_inf.T;
        while (remT) {
            int t = __builtin_ctzll(remT);
            int s = __builtin_ctzll(D.in[t] & best_inf.S);
            S_dom |= (1ULL << s);
            remT &= ~D.out[s];
        }
        Q0 = (1ULL << best_v) | S_dom;
        st.branchB++;
    }
    Q_out = Q0 | Qprime;
    return true;
}

Digraph build_sl_ck(int k, int r, int q, int s_sinks) {
    int hubs = k * r, parts = hubs * q, sinks = hubs * s_sinks;
    Digraph D(hubs + parts + sinks);
    for (int c = 0; c < k; c++) {
        int nc = (c + 1) % k;
        for (int i = 0; i < r; i++) {
            int u = c * r + i;
            for (int j = 0; j < r; j++) D.add_arc(u, nc * r + j);
            for (int p = 0; p < q; p++) {
                int pv = hubs + u * q + p;
                D.add_arc(u, pv);
                for (int i2 = 0; i2 < r; i2++) if (i2 != i) D.add_arc(pv, c * r + i2);
            }
            for (int s = 0; s < s_sinks; s++) D.add_arc(u, hubs + parts + u * s_sinks + s);
        }
    }
    return D;
}

int main() {
    mt19937_64 rng(20261204);
    SolveStats st;
    int total = 0, ok = 0;

    // 1. Structured tight Delta^+ <= 5 blowups
    vector<pair<string, Digraph>> structured = {
        {"SL-C3[I3]+2p", build_sl_ck(3, 3, 2, 0)},
        {"SL-C4[I3]+2p", build_sl_ck(4, 3, 2, 0)},
        {"SL-C5[I3]+2p", build_sl_ck(5, 3, 2, 0)},
        {"SL-C6[I3]+2p", build_sl_ck(6, 3, 2, 0)},
        {"SL-C3[I2]+3p", build_sl_ck(3, 2, 3, 0)},
        {"SL-C4[I2]+3p", build_sl_ck(4, 2, 3, 0)},
        {"SL-C5[I2]+3p", build_sl_ck(5, 2, 3, 0)},
        {"C3[I3]+2sinks", build_sl_ck(3, 3, 0, 2)},
        {"C3[I2]+3sinks", build_sl_ck(3, 2, 0, 3)},
        {"C3[I3]+1p+1sink", build_sl_ck(3, 3, 1, 1)},
    };
    for (auto& [name, D] : structured) {
        uint64_t Q = 0;
        total++;
        if (!solve_uplus(D, Q, st) || !verify_qk(D, Q)) {
            cout << "FAIL on " << name << "\n"; return 1;
        }
        ok++;
        cout << "OK " << name << " (n=" << D.n << "): |Q|=" << __builtin_popcountll(Q)
             << " <= " << (D.n / 2) << "\n";
    }

    // 2. 20,000 random Delta^+ <= 5 digraphs (digons & arbitrary sinks, even & odd n=2..50)
    for (int i = 0; i < 20000; i++) {
        int n = 2 + (rng() % 49);
        Digraph D(n);
        vector<int> perm(n);
        iota(perm.begin(), perm.end(), 0);
        shuffle(perm.begin(), perm.end(), rng);
        for (int j = 0; j < n; j++) D.add_arc(perm[j], perm[(j + 1) % n]);
        int extra = rng() % (5 * n);
        bool digons = (i % 2 == 0);
        for (int e = 0; e < extra; e++) {
            int u = rng() % n, v = rng() % n;
            if (u == v || D.has_arc(u, v) || D.d_out(u) >= 5) continue;
            if (!digons && D.has_arc(v, u)) continue;
            D.add_arc(u, v);
        }
        if (i % 3 == 0) {
            int ns = rng() % max(1, n / 3);
            for (int s = 0; s < ns; s++) {
                int z = rng() % n;
                bool can = true;
                for (uint64_t m = D.out[z]; m; m &= m - 1)
                    if (D.d_in(__builtin_ctzll(m)) <= 1) { can = false; break; }
                if (can) for (uint64_t m = D.out[z]; m; m &= m - 1) D.del_arc(z, __builtin_ctzll(m));
            }
        }
        uint64_t Q = 0;
        total++;
        if (!solve_uplus(D, Q, st) || !verify_qk(D, Q)) {
            cout << "FAIL on random graph " << i << " (n=" << n << ")\n"; return 1;
        }
        ok++;
    }
    cout << "\nTOTAL CONSTRUCTIVE STRESS-TEST: " << ok << "/" << total << " PASSED (0 failures!)\n";
    cout << "Stats: calls=" << st.calls << ", branchA=" << st.branchA
         << ", branchB=" << st.branchB << ", t_nonempty=" << st.t_nonempty
         << ", gap1_fires=" << st.gap1_fires << ", iso_pruned=" << st.iso_pruned << "\n";
    return 0;
}
