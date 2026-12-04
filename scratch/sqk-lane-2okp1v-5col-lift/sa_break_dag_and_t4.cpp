#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[32], in[32];
    Digraph(int n=0): n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    uint32_t Nplus(uint32_t S) const {
        uint32_t res = 0;
        for (uint32_t m = S; m; m &= m - 1) res |= out[__builtin_ctz(m)];
        return res;
    }
    bool is_source_free(uint32_t sub) const {
        for (uint32_t m = sub; m; m &= m - 1) if ((in[__builtin_ctz(m)] & sub) == 0) return false;
        return true;
    }
    bool is_indep(uint32_t Q) const { return (Nplus(Q) & Q) == 0; }
    bool is_qk(uint32_t Q) const {
        uint32_t all = (n == 32 ? ~0u : ((1u << n) - 1u));
        if (!is_indep(Q)) return false;
        uint32_t d1 = Q | Nplus(Q);
        uint32_t d2 = d1 | Nplus(d1);
        return (d2 & all) == all;
    }
};

bool find_ok_bt(const Digraph& D, uint32_t rem, uint32_t& K) {
    if (rem == 0) return true;
    while (true) {
        uint32_t forced = 0;
        for (uint32_t m = rem; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            if ((D.in[v] & rem) == 0) forced |= (1u << v);
        }
        if (!forced) break;
        if (!D.is_indep(K | forced)) return false;
        K |= forced;
        rem &= ~(forced | D.Nplus(forced));
        if (rem == 0) return true;
    }
    int best = -1, best_d = 100;
    for (uint32_t m = rem; m; m &= m - 1) {
        int v = __builtin_ctz(m);
        int d = __builtin_popcount(D.in[v] & rem);
        if (d < best_d) { best_d = d; best = v; }
    }
    if ((D.out[best] & K) == 0 && (D.in[best] & K) == 0) {
        uint32_t K2 = K | (1u << best);
        if (find_ok_bt(D, rem & ~((1u << best) | D.out[best]), K2)) { K = K2; return true; }
    }
    for (uint32_t m = D.in[best] & rem; m; m &= m - 1) {
        int u = __builtin_ctz(m);
        if ((D.out[u] & K) == 0 && (D.in[u] & K) == 0) {
            uint32_t K2 = K | (1u << u);
            if (find_ok_bt(D, rem & ~((1u << u) | D.out[u]), K2)) { K = K2; return true; }
        }
    }
    return false;
}
uint32_t get_ok(const Digraph& D, uint32_t sub) { uint32_t K=0; assert(find_ok_bt(D,sub,K)); return K; }

pair<uint32_t, uint32_t> construct_2okp_IS(const Digraph& D, uint32_t A1, uint32_t A2, uint32_t I) {
    uint32_t X = A2 & ~D.Nplus(A1);
    uint32_t tA1 = A1 | X, tA2 = A2 & ~X;
    uint32_t U = tA1 & ~D.Nplus(tA2);
    uint32_t R1 = 0;
    for (uint32_t m = I; m; m &= m - 1) {
        int r = __builtin_ctz(m);
        if ((D.in[r] & (U | tA2)) == 0) R1 |= (1u << r);
    }
    uint32_t KU = get_ok(D, U & ~D.Nplus(R1));
    uint32_t KW = get_ok(D, tA2 & ~(D.Nplus(R1) | D.Nplus(KU)));
    uint32_t Q1 = R1 | KU | KW;
    uint32_t B1ss = tA1 & ~KU;
    uint32_t Y0ss = tA2 & ~D.Nplus(B1ss);
    uint32_t R2 = 0;
    for (uint32_t m = I & ~R1; m; m &= m - 1) {
        int r = __builtin_ctz(m);
        if ((D.in[r] & (Y0ss | B1ss)) == 0) R2 |= (1u << r);
    }
    uint32_t KY0 = get_ok(D, Y0ss & ~D.Nplus(R2));
    uint32_t KB1 = get_ok(D, B1ss & ~(D.Nplus(R2) | D.Nplus(KY0)));
    uint32_t Q2 = R2 | KY0 | KB1;
    return {Q1, Q2};
}

int eval_t4(const Digraph& D, uint32_t A1, uint32_t A2, int r) {
    int best = 99;
    uint32_t all = (1u << D.n) - 1u;
    uint32_t H = all & ~((1u << r) | D.out[r]);
    uint32_t K = 0, I_src = 0;
    while (H) {
        uint32_t srcs = 0, iso = 0;
        for (uint32_t m = H; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            if ((D.in[v] & H) == 0) {
                srcs |= (1u << v);
                if ((D.out[v] & H) == 0) iso |= (1u << v);
            }
        }
        if (!srcs) break;
        if (iso) { I_src |= iso; H &= ~iso; }
        else { int s = __builtin_ctz(srcs); K |= (1u << s); H &= ~((1u << s) | D.out[s]); }
    }
    uint32_t P[4] = {0,0,0,0};
    if (H) {
        auto p1 = construct_2okp_IS(D, A1 & H, A2 & H, 0);
        auto p2 = construct_2okp_IS(D, A2 & H, A1 & H, 0);
        P[0] = p1.first; P[1] = p1.second; P[2] = p2.first; P[3] = p2.second;
    }
    for (int i = 0; i < 4; i++) {
        uint32_t c1 = (1u << r) | K | P[i];
        if (D.is_qk(c1)) best = min(best, __builtin_popcount(c1));
        uint32_t c2 = K | P[i] | I_src;
        if (D.is_qk(c2)) best = min(best, __builtin_popcount(c2));
    }
    return best;
}

int eval_dag(const Digraph& D, uint32_t A1, uint32_t A2, int r) {
    int best = 99;
    uint32_t I = 1u << r;
    for (int sw = 0; sw < 2; sw++) {
        auto [Q1, Q2] = construct_2okp_IS(D, sw?A2:A1, sw?A1:A2, I);
        if (D.is_qk(Q1)) best = min(best, __builtin_popcount(Q1));
        if (D.is_qk(Q2)) best = min(best, __builtin_popcount(Q2));
        uint32_t Qd = I | (Q2 & ~D.out[r]);
        if (D.is_qk(Qd)) best = min(best, __builtin_popcount(Qd));
    }
    return best;
}

int main() {
    mt19937 rng(314159);
    int evals = 0, both_fail = 0, max_min_val = 0;
    for (int restart = 0; restart < 600; restart++) {
        int n = 9 + (restart % 7); // 9..15
        int r = 0;
        bool acyc = (restart % 2 == 0);
        uint32_t A1 = 0, A2 = 0;
        int n1 = (n - 1) / 2;
        for (int v = 1; v < n; v++) {
            if (v <= n1) A1 |= (1u << v);
            else A2 |= (1u << v);
        }
        int c1a = 1 + n1 / 2, c2a = 1 + n1 + (n - 1 - n1) / 2;
        auto ok_arc = [&](int u, int v) {
            if (u == v) return false;
            if (((A1 >> u) & 1u) && ((A1 >> v) & 1u)) return acyc ? (u < v) : ((u < c1a) != (v < c1a));
            if (((A2 >> u) & 1u) && ((A2 >> v) & 1u)) return acyc ? (u < v) : ((u < c2a) != (v < c2a));
            return true;
        };
        vector<pair<int,int>> allowed;
        for (int u = 0; u < n; u++)
            for (int v = 0; v < n; v++)
                if (ok_arc(u, v)) allowed.push_back({u, v});
        // Initialize with sparse structure: r -> 1, 2; random sparse arcs
        Digraph D(n);
        D.add_arc(0, 1); D.add_arc(0, 2);
        for (auto [u, v] : allowed) if (rng() % 7 == 0) D.add_arc(u, v);
        uint32_t all = (1u << n) - 1u;
        for (int v = 0; v < n; v++) if ((D.in[v] & all) == 0) {
            vector<int> cs;
            for (int u = 0; u < n; u++) if (ok_arc(u, v)) cs.push_back(u);
            D.add_arc(cs[rng() % cs.size()], v);
        }
        int lim = n / 2;
        auto score = [&](const Digraph& G) {
            int a = eval_t4(G, A1, A2, r);
            int b = eval_dag(G, A1, A2, r);
            return min(a, b) * 100 + a + b;
        };
        int cur = score(D);
        for (int step = 0; step < 300; step++) {
            auto [u, v] = allowed[rng() % allowed.size()];
            bool had = D.has_arc(u, v);
            if (had) D.del_arc(u, v); else D.add_arc(u, v);
            if (!D.is_source_free(all)) {
                if (had) D.add_arc(u, v); else D.del_arc(u, v);
                continue;
            }
            evals++;
            int a = eval_t4(D, A1, A2, r);
            int b = eval_dag(D, A1, A2, r);
            int mn = min(a, b);
            if (mn > lim) {
                both_fail++;
                if (both_fail <= 3) {
                    cout << "FOUND CE TO DAG+T4! n=" << n << " lim=" << lim
                         << " t4=" << a << " dag=" << b << " acyc=" << acyc << "\n";
                    for (int x = 0; x < n; x++) {
                        cout << "  " << x << " -> ";
                        for (int y = 0; y < n; y++) if (D.has_arc(x, y)) cout << y << " ";
                        cout << "\n";
                    }
                }
                break;
            }
            int sc = mn * 100 + a + b;
            if (sc >= cur || rng() % 12 == 0) cur = sc;
            else { if (had) D.add_arc(u, v); else D.del_arc(u, v); }
        }
    }
    cout << "[SA break dag+t4] evals=" << evals << " both_fail=" << both_fail << "\n";
    return 0;
}
