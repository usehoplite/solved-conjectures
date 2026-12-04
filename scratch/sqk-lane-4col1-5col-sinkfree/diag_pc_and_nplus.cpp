#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;

struct Digraph {
    int n;
    u64 out[64], in[64];
    int col[64];
    Digraph(int n_ = 0) : n(n_) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
        memset(col, 0, sizeof(col));
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
    u64 nplus_open(u64 S) const {
        u64 res = 0, t = S;
        while (t) { int u = __builtin_ctzll(t); t &= t - 1; res |= out[u]; }
        return res;
    }
    u64 nplus_closed(u64 S) const { return S | nplus_open(S); }
    u64 nplus2_closed(u64 S) const { return nplus_closed(nplus_closed(S)); }
};

// Direct Disjoint PC finder:
// Enumerate Q1, and for each Q1 check if there exists Q2 <= V\Q1 that is a QK of D and covers V \ N+[Q1] in 1 step!
pair<bool, pair<u64,u64>> find_disj_pc_direct(const Digraph &D, int max_q1 = 50000) {
    u64 all = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1);
    u64 n1[64], n2[64], adj[64];
    for (int u = 0; u < D.n; u++) {
        n1[u] = D.out[u] | (1ULL << u);
        n2[u] = D.nplus2_closed(1ULL << u);
        adj[u] = D.out[u] | D.in[u] | (1ULL << u);
    }
    auto find_q2 = [&](u64 Q1, u64 cov1) -> u64 {
        u64 must1 = all & ~cov1; // Q2 must 1-dominate must1!
        u64 avail0 = all & ~Q1;
        u64 found_q2 = 0;
        bool ok = false;
        function<void(u64, u64, u64, u64)> dfs2 = [&](u64 Q2, u64 d1, u64 d2, u64 av) {
            if (ok) return;
            u64 rem1 = must1 & ~d1;
            u64 rem2 = all & ~d2;
            if (rem1 == 0 && rem2 == 0) { ok = true; found_q2 = Q2; return; }
            int best_cnt = 1000; u64 best_cand = 0;
            u64 t = rem1;
            while (t) {
                int v = __builtin_ctzll(t); t &= t - 1;
                u64 cand = (D.in[v] | (1ULL << v)) & av;
                int c = __builtin_popcountll(cand);
                if (c == 0) return;
                if (c < best_cnt) { best_cnt = c; best_cand = cand; if (c == 1) break; }
            }
            if (best_cnt > 1) {
                u64 t2 = rem2;
                while (t2) {
                    int v = __builtin_ctzll(t2); t2 &= t2 - 1;
                    u64 cand = 0, ta = av;
                    while (ta) { int u = __builtin_ctzll(ta); ta &= ta - 1; if ((n2[u] >> v) & 1ULL) cand |= (1ULL << u); }
                    int c = __builtin_popcountll(cand);
                    if (c == 0) return;
                    if (c < best_cnt) { best_cnt = c; best_cand = cand; if (c == 1) break; }
                }
            }
            while (best_cand) {
                int u = __builtin_ctzll(best_cand); best_cand &= best_cand - 1;
                dfs2(Q2 | (1ULL << u), d1 | n1[u], d2 | n2[u], av & ~adj[u]);
                if (ok) return;
                av &= ~(1ULL << u);
            }
        };
        dfs2(0, 0, 0, avail0);
        return ok ? found_q2 : 0;
    };

    bool found = false;
    u64 ans1 = 0, ans2 = 0;
    int tried = 0;
    function<void(u64, u64, u64, u64)> dfs1 = [&](u64 Q1, u64 d1, u64 d2, u64 av) {
        if (found || tried >= max_q1) return;
        u64 rem = all & ~d2;
        if (rem == 0) {
            tried++;
            u64 q2 = find_q2(Q1, d1);
            if (q2 != 0) { found = true; ans1 = Q1; ans2 = q2; }
            return;
        }
        int best_cnt = 1000; u64 best_cand = 0;
        u64 t = rem;
        while (t) {
            int v = __builtin_ctzll(t); t &= t - 1;
            u64 cand = 0, ta = av;
            while (ta) { int u = __builtin_ctzll(ta); ta &= ta - 1; if ((n2[u] >> v) & 1ULL) cand |= (1ULL << u); }
            int c = __builtin_popcountll(cand);
            if (c == 0) return;
            if (c < best_cnt) { best_cnt = c; best_cand = cand; if (c == 1) break; }
        }
        while (best_cand) {
            int u = __builtin_ctzll(best_cand); best_cand &= best_cand - 1;
            dfs1(Q1 | (1ULL << u), d1 | n1[u], d2 | n2[u], av & ~adj[u]);
            if (found || tried >= max_q1) return;
            av &= ~(1ULL << u);
        }
    };
    dfs1(0, 0, 0, all);
    return {found, {ans1, ans2}};
}

void print_mask(u64 m) {
    cout << "{";
    bool f = true;
    while (m) { int u = __builtin_ctzll(m); m &= m - 1; if (!f) cout << ","; cout << u; f = false; }
    cout << "}";
}

int main() {
    // 1. CE25_3col_Nminus_SC_ori_0of36
    {
        Digraph D(25);
        vector<pair<int,int>> a = {
            {0,6},{0,9},{0,14},{1,4},{1,8},{1,15},{2,0},{2,1},{2,3},{2,8},{2,9},{2,16},
            {3,1},{3,4},{3,9},{3,17},{4,2},{4,5},{4,6},{4,18},{5,6},{5,19},{6,9},{6,10},{6,20},
            {7,0},{7,1},{7,5},{7,6},{7,8},{7,21},{8,3},{8,5},{8,6},{8,9},{8,10},{8,22},
            {9,4},{9,7},{9,10},{9,23},{10,0},{10,2},{10,3},{10,4},{10,5},{10,7},{10,24},
            {11,2},{11,12},{12,13},{13,11},{14,11},{15,11},{16,11},{17,12},{18,11},{19,11},
            {20,11},{21,12},{22,11},{23,11},{24,12}
        };
        for (auto [u,v] : a) D.add_arc(u,v);
        auto [ok, qp] = find_disj_pc_direct(D);
        cout << "CE25_3col_Nminus_SC_ori_0of36 Disj_PC = " << ok << " ";
        if (ok) { print_mask(qp.first); cout << " & "; print_mask(qp.second); }
        cout << endl;
    }
    // 2. CE27_BipAcycIS_SC_ori_0of6
    {
        Digraph D(27);
        vector<pair<int,int>> a = {
            {0,3},{0,4},{0,8},{0,9},{0,10},{0,15},{1,9},{1,10},{1,11},{1,16},{2,5},{2,17},
            {3,2},{3,10},{3,18},{4,2},{4,7},{4,11},{4,19},{5,1},{5,6},{5,10},{5,20},
            {6,0},{6,2},{6,3},{6,7},{6,8},{6,10},{6,11},{6,21},{7,0},{7,1},{7,3},{7,9},{7,11},{7,22},
            {8,2},{8,3},{8,5},{8,9},{8,10},{8,23},{9,2},{9,4},{9,5},{9,6},{9,24},
            {10,2},{10,4},{10,25},{11,8},{11,26},{12,3},{12,13},{13,14},{14,12},
            {15,14},{16,14},{17,14},{18,14},{19,14},{20,14},{21,13},{22,13},{23,13},{24,13},{25,13},{26,13}
        };
        for (auto [u,v] : a) D.add_arc(u,v);
        auto [ok, qp] = find_disj_pc_direct(D);
        cout << "CE27_BipAcycIS_SC_ori_0of6 Disj_PC = " << ok << " ";
        if (ok) { print_mask(qp.first); cout << " & "; print_mask(qp.second); }
        cout << endl;
    }
    return 0;
}
