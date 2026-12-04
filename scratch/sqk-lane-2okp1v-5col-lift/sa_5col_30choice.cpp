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

int main() {
    mt19937 rng(2026);
    int evals = 0, nodisj_hits = 0, nosmall_hits = 0;
    int min_disj_cnt = 30;
    for (int restart = 0; restart < 250; restart++) {
        int n = 10 + (restart % 6); // 10..15
        int col[32];
        for (int i = 0; i < n; i++) col[i] = i % 5;
        uint32_t C[5] = {0,0,0,0,0};
        for (int i = 0; i < n; i++) C[col[i]] |= (1u << i);
        vector<pair<int,int>> allowed;
        for (int u = 0; u < n; u++)
            for (int v = 0; v < n; v++)
                if (col[u] != col[v]) allowed.push_back({u, v});
        Digraph D(n);
        // Start with a 5-cycle 0->1->2->3->4->0 and 5 private sinks 0->5, 1->6, 2->7, 3->8, 4->9!
        // Wait: 5 has col 0, so 0->5 isn't allowed; do 0->6(c1), 1->7(c2), 2->8(c3), 3->9(c4), 4->5(c0)!
        for (int i = 0; i < 5; i++) {
            D.add_arc(i, (i + 1) % 5);
            D.add_arc(i, 5 + (i + 1) % 5);
        }
        for (int v = 10; v < n; v++) {
            D.add_arc((v + 4) % 5, v);
        }
        uint32_t all = (1u << n) - 1u;
        auto count_disj = [&](const Digraph& G) -> pair<int, int> {
            int dcnt = 0, best_sz = 99;
            for (int c = 0; c < 5; c++) {
                vector<int> rem;
                for (int j = 0; j < 5; j++) if (j != c) rem.push_back(j);
                int pairs[3][2] = {{0,1},{0,2},{0,3}};
                for (int pi = 0; pi < 3; pi++) {
                    uint32_t A1 = C[rem[pairs[pi][0]]] | C[rem[pairs[pi][1]]];
                    uint32_t A2 = (all & ~C[c]) & ~A1;
                    for (int sw = 0; sw < 2; sw++) {
                        auto [Q1, Q2] = construct_2okp_IS(G, sw?A2:A1, sw?A1:A2, C[c]);
                        if (G.is_qk(Q1)) best_sz = min(best_sz, __builtin_popcount(Q1));
                        if (G.is_qk(Q2)) best_sz = min(best_sz, __builtin_popcount(Q2));
                        if ((Q1 & Q2) == 0 && G.is_qk(Q1) && G.is_qk(Q2)) dcnt++;
                    }
                }
            }
            return {dcnt, best_sz};
        };
        auto [cur_d, cur_s] = count_disj(D);
        min_disj_cnt = min(min_disj_cnt, cur_d);
        int lim = n / 2;
        for (int step = 0; step < 250; step++) {
            auto [u, v] = allowed[rng() % allowed.size()];
            bool had = D.has_arc(u, v);
            if (had) D.del_arc(u, v); else D.add_arc(u, v);
            if (!D.is_source_free(all)) {
                if (had) D.add_arc(u, v); else D.del_arc(u, v);
                continue;
            }
            evals++;
            auto [d, s] = count_disj(D);
            min_disj_cnt = min(min_disj_cnt, d);
            if (d == 0) {
                nodisj_hits++;
                if (nodisj_hits <= 2) {
                    cout << "NODISJ HIT! n=" << n << " best_sz=" << s << " lim=" << lim << "\n";
                    for (int x = 0; x < n; x++) {
                        cout << "  " << x << "(c" << col[x] << ") -> ";
                        for (int y = 0; y < n; y++) if (D.has_arc(x, y)) cout << y << " ";
                        cout << "\n";
                    }
                }
                if (s > lim) nosmall_hits++;
                break;
            }
            if (s > lim) nosmall_hits++;
            if (d <= cur_d || rng() % 12 == 0) { cur_d = d; cur_s = s; }
            else { if (had) D.add_arc(u, v); else D.del_arc(u, v); }
        }
    }
    cout << "[SA 5-col 30-choice] evals=" << evals
         << " min_disj_cnt=" << min_disj_cnt
         << " nodisj_hits=" << nodisj_hits
         << " nosmall_hits=" << nosmall_hits << "\n";
    return 0;
}
