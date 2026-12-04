#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[32], in[32];
    Digraph(int n = 0) : n(n) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void rem_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    uint32_t n2(uint32_t S) const {
        uint32_t n1 = S;
        for (int u = 0; u < n; ++u) if ((S >> u) & 1u) n1 |= out[u];
        uint32_t r = n1;
        for (int u = 0; u < n; ++u) if ((n1 >> u) & 1u) r |= out[u];
        return r;
    }
    bool source_free() const {
        for (int u = 0; u < n; ++u) if (in[u] == 0) return false;
        return true;
    }
};

int max_indep_bounded(const Digraph &D, int limit) {
    uint32_t adj[32];
    for (int u = 0; u < D.n; ++u) adj[u] = D.out[u] | D.in[u] | (1u << u);
    int best = 0;
    function<void(uint32_t, int)> dfs = [&](uint32_t cand, int sz) {
        if (best > limit) return;
        if (sz + __builtin_popcount(cand) <= best) return;
        if (cand == 0) {
            best = max(best, sz);
            return;
        }
        int v = __builtin_ctz(cand);
        uint32_t c2 = cand & ~adj[v];
        dfs(c2, sz + 1);
        dfs(cand & ~(1u << v), sz);
    };
    dfs((1u << D.n) - 1, 0);
    return best;
}

struct QKStats {
    int total_qks = 0;
    int max_avoid_Q = 0;
    uint32_t best_qk = 0;
    int avoidable_kings = 0;
    vector<uint32_t> qks_av4;
    vector<uint32_t> qks_av5;
    vector<uint32_t> pure_R_qks_av4;
};

static uint32_t E_mask(int i) {
    uint32_t m = 0;
    int ds[4] = {0, 1, 2, 4};
    for (int d : ds) m |= (1u << (7 + (i + d) % 7));
    return m;
}

QKStats analyze_qks(const Digraph &D) {
    QKStats st;
    uint32_t all_mask = (1u << D.n) - 1;
    uint32_t Q_mask = ((1u << 7) - 1) << 7;
    uint32_t U_mask = (1u << 7) - 1;
    uint32_t adj[32];
    for (int u = 0; u < D.n; ++u) adj[u] = D.out[u] | D.in[u] | (1u << u);
    uint32_t king_avoid_mask = 0;

    uint32_t in2[32];
    for (int v = 0; v < D.n; ++v) {
        uint32_t r = (1u << v) | D.in[v];
        uint32_t r2 = r;
        for (int u = 0; u < D.n; ++u) if ((r >> u) & 1u) r2 |= D.in[u];
        in2[v] = r2;
    }

    function<void(uint32_t, uint32_t, uint32_t)> dfs = [&](uint32_t S, uint32_t C, uint32_t cov) {
        uint32_t uncov = all_mask & ~cov;
        if (uncov == 0) {
            st.total_qks++;
            int av = 7 - __builtin_popcount(S & Q_mask);
            if (av > st.max_avoid_Q) {
                st.max_avoid_Q = av;
                st.best_qk = S;
            }
            if (av >= 4) {
                st.qks_av4.push_back(S);
                if ((S & U_mask) == 0) st.pure_R_qks_av4.push_back(S);
            }
            if (av >= 5) st.qks_av5.push_back(S);
            for (int i = 0; i < 7; ++i) {
                if ((S & E_mask(i)) == 0) king_avoid_mask |= (1u << i);
            }
            return;
        }
        int best_v = -1, best_cnt = 100;
        for (uint32_t m = uncov; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            int cnt = __builtin_popcount(C & in2[v]);
            if (cnt == 0) return;
            if (cnt < best_cnt) {
                best_cnt = cnt;
                best_v = v;
                if (cnt == 1) break;
            }
        }
        uint32_t opts = C & in2[best_v];
        uint32_t curC = C;
        for (uint32_t m = opts; m; m &= m - 1) {
            int u = __builtin_ctz(m);
            uint32_t newS = S | (1u << u);
            uint32_t newC = curC & ~adj[u];
            uint32_t newCov = cov | D.n2(1u << u);
            dfs(newS, newC, newCov);
            curC &= ~(1u << u);
        }
    };

    dfs(0, all_mask, 0);
    st.avoidable_kings = __builtin_popcount(king_avoid_mask);
    return st;
}

Digraph base_paley7(int r_cnt) {
    Digraph D(14 + r_cnt);
    int qr[3] = {1, 2, 4};
    for (int i = 0; i < 7; ++i) {
        for (int d : qr) D.add_arc(i, (i + d) % 7);
        D.add_arc(i, 7 + i);
    }
    return D;
}

uint32_t get_B_star2(const Digraph &D, int i) {
    uint32_t all_mask = (1u << D.n) - 1;
    uint32_t Q_mask = ((1u << 7) - 1) << 7;
    uint32_t Xi = all_mask & ~D.n2(1u << i);
    uint32_t Q_minus_Ei = Q_mask & ~E_mask(i);
    uint32_t n2_QmEi = D.n2(Q_minus_Ei);
    return (Xi & D.in[i]) & ~n2_QmEi;
}

int main() {
    {
        Digraph D = base_paley7(1);
        int r = 14;
        D.add_arc(7 + 6, 1);
        D.add_arc(7 + 5, 2);
        D.add_arc(7 + 3, 4);
        D.add_arc(7 + 0, r);
        D.add_arc(r, 3);
        D.add_arc(r, 5);
        D.add_arc(r, 6);
        D.add_arc(r, 0);
        int alpha = max_indep_bounded(D, 7);
        cout << "=== Test 1: 15v (1,3,3) with |R_in|=1 ===" << endl;
        cout << "alpha=" << alpha << " source_free=" << D.source_free() << endl;
        for (int i = 0; i < 7; ++i) {
            uint32_t Bi = get_B_star2(D, i);
            uint32_t QmEi = (((1u << 7) - 1) << 7) & ~E_mask(i);
            bool inKQ = (D.in[i] & QmEi) != 0;
            cout << "u_" << i << ": inKQ=" << inKQ << " |B_i**|=" << __builtin_popcount(Bi) << endl;
        }
        auto st = analyze_qks(D);
        cout << "total_qks=" << st.total_qks << " max_avoid_Q=" << st.max_avoid_Q
             << " avoidable_kings=" << st.avoidable_kings << " |av5|=" << st.qks_av5.size() << endl;
        cout << "QKs avoiding >=4 of Q:" << endl;
        for (uint32_t F : st.qks_av4) {
            cout << "  F={";
            bool first = true;
            for (int v = 0; v < D.n; ++v) if ((F >> v) & 1u) {
                if (!first) cout << ",";
                first = false;
                if (v < 7) cout << "u" << v;
                else if (v < 14) cout << "q" << (v - 7);
                else cout << "r" << (v - 14);
            }
            cout << "} avQ=" << (7 - __builtin_popcount(F & (((1u<<7)-1)<<7))) << endl;
        }
    }

    {
        Digraph D = base_paley7(3);
        int cs[3] = {0, 1, 3};
        for (int t = 0; t < 3; ++t) {
            int r = 14 + t;
            int c = cs[t];
            D.add_arc(7 + c, r);
            D.add_arc(r, c);
            D.add_arc(r, (c + 3) % 7);
            D.add_arc(r, (c + 5) % 7);
            D.add_arc(r, (c + 6) % 7);
        }
        int alpha = max_indep_bounded(D, 7);
        cout << "\n=== Test 2: 17v (0,0,7) with |R_in|=3 (overlapping B_i**) ===" << endl;
        cout << "alpha=" << alpha << " source_free=" << D.source_free() << endl;
        for (int i = 0; i < 7; ++i) {
            uint32_t Bi = get_B_star2(D, i);
            cout << "u_" << i << ": |B_i**|=" << __builtin_popcount(Bi) << endl;
        }
        auto st = analyze_qks(D);
        cout << "total_qks=" << st.total_qks << " max_avoid_Q=" << st.max_avoid_Q
             << " avoidable_kings=" << st.avoidable_kings << " |av5|=" << st.qks_av5.size() << endl;
    }

    mt19937 rng(42);
    auto test_random_007 = [&](int r_cnt, int trials) {
        int min_avQ = 7, min_kings = 7, valid = 0;
        for (int tr = 0; tr < trials; ++tr) {
            Digraph D = base_paley7(r_cnt);
            for (int t = 0; t < r_cnt; ++t) {
                int r = 14 + t;
                int mode = rng() % 3;
                if (mode == 0) {
                    int c = t % 7;
                    D.add_arc(7 + c, r);
                    D.add_arc(r, c);
                    for (int d : {3, 5, 6}) if (rng() % 2) D.add_arc(r, (c + d) % 7);
                    D.add_arc(r, (c + 3) % 7);
                } else if (mode == 1) {
                    int a = t % 7;
                    int ds[3] = {1, 2, 4};
                    int skip = rng() % 3;
                    for (int k = 0; k < 3; ++k) if (k != skip) D.add_arc(7 + (a + ds[k]) % 7, r);
                    D.add_arc(r, a);
                } else {
                    int a = t % 7;
                    for (int d : {1, 2, 4}) D.add_arc(7 + (a + d) % 7, r);
                    D.add_arc(r, a);
                }
            }
            for (int a = 0; a < r_cnt; ++a)
                for (int b = 0; b < r_cnt; ++b)
                    if (a != b && (rng() % 3 == 0)) D.add_arc(14 + a, 14 + b);
            for (int a = 0; a < r_cnt; ++a)
                for (int u = 0; u < 7; ++u)
                    if (rng() % 4 == 0) D.add_arc(14 + a, u);

            if (max_indep_bounded(D, 7) > 7) continue;
            bool all7 = true;
            for (int i = 0; i < 7; ++i) if (get_B_star2(D, i) == 0) { all7 = false; break; }
            if (!all7) continue;
            valid++;
            auto st = analyze_qks(D);
            min_avQ = min(min_avQ, st.max_avoid_Q);
            min_kings = min(min_kings, st.avoidable_kings);
        }
        cout << "\nRandom (0,0,7) r_cnt=" << r_cnt << ": valid=" << valid << "/" << trials
             << " min_max_avoid_Q=" << min_avQ << " min_avoidable_kings=" << min_kings << endl;
    };
    test_random_007(3, 500);
    test_random_007(5, 500);
    test_random_007(7, 500);
    return 0;
}
