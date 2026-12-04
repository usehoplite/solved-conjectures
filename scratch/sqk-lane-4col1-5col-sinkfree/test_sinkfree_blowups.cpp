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
    bool source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    bool sink_free() const {
        for (int i = 0; i < n; i++) if (out[i] == 0) return false;
        return true;
    }
    bool is_oriented() const {
        for (int i = 0; i < n; i++) if (out[i] & in[i]) return false;
        return true;
    }
    bool proper_coloring() const {
        for (int u = 0; u < n; u++)
            for (int v = 0; v < n; v++)
                if (has_arc(u, v) && col[u] == col[v]) return false;
        return true;
    }
    bool is_strongly_connected() const {
        if (n == 0) return true;
        auto bfs = [&](bool rev) {
            u64 vis = 1ULL;
            queue<int> q; q.push(0);
            while (!q.empty()) {
                int u = q.front(); q.pop();
                u64 nxt = (rev ? in[u] : out[u]) & ~vis;
                while (nxt) {
                    int v = __builtin_ctzll(nxt); nxt &= nxt - 1;
                    vis |= (1ULL << v); q.push(v);
                }
            }
            return vis == ((n == 64) ? ~0ULL : ((1ULL << n) - 1));
        };
        return bfs(false) && bfs(true);
    }
    u64 nplus_open(u64 S) const {
        u64 res = 0, t = S;
        while (t) { int u = __builtin_ctzll(t); t &= t - 1; res |= out[u]; }
        return res;
    }
    u64 nplus_closed(u64 S) const { return S | nplus_open(S); }
    u64 nplus2_closed(u64 S) const { return nplus_closed(nplus_closed(S)); }
};

void enum_out_kernels(const Digraph &D, u64 mask, vector<u64> &res, int limit = 256) {
    res.clear();
    function<void(u64, u64, u64)> dfs = [&](u64 K, u64 dom, u64 avail) {
        if ((int)res.size() >= limit) return;
        u64 rem = mask & ~dom;
        if (rem == 0) { res.push_back(K); return; }
        int best_cnt = 1000; u64 best_cand = 0;
        u64 t = rem;
        while (t) {
            int v = __builtin_ctzll(t); t &= t - 1;
            u64 cand = ((D.in[v] | (1ULL << v)) & avail);
            int c = __builtin_popcountll(cand);
            if (c == 0) return;
            if (c < best_cnt) { best_cnt = c; best_cand = cand; if (c == 1) break; }
        }
        while (best_cand) {
            int u = __builtin_ctzll(best_cand); best_cand &= best_cand - 1;
            dfs(K | (1ULL << u), dom | ((D.out[u] | (1ULL << u)) & mask),
                avail & ~(D.out[u] | D.in[u] | (1ULL << u)));
            if ((int)res.size() >= limit) return;
            avail &= ~(1ULL << u);
        }
    };
    dfs(0, 0, mask);
}

int check_Wprime_upgA(const Digraph &D, u64 Wprime, u64 R) {
    vector<u64> oks;
    enum_out_kernels(D, Wprime, oks, 1);
    if (!oks.empty()) return 2;

    u64 w_n2[64], d_n2[64], adj_w[64];
    u64 t = Wprime;
    while (t) {
        int u = __builtin_ctzll(t); t &= t - 1;
        u64 n1_w = (D.out[u] | (1ULL << u)) & Wprime;
        w_n2[u] = n1_w | (D.nplus_open(n1_w) & Wprime);
        d_n2[u] = D.nplus2_closed(1ULL << u) & R;
        adj_w[u] = (D.out[u] | D.in[u] | (1ULL << u)) & Wprime;
    }
    bool found = false;
    function<void(u64, u64, u64, u64)> dfs = [&](u64 Q, u64 domW, u64 domR, u64 avail) {
        if (found) return;
        u64 remW = Wprime & ~domW;
        u64 remR = R & ~domR;
        if (remW == 0 && remR == 0) { found = true; return; }
        u64 best_cand = 0; int best_cnt = 1000;
        u64 tr = remR;
        while (tr) {
            int v = __builtin_ctzll(tr); tr &= tr - 1;
            u64 cand = 0, ta = avail;
            while (ta) { int u = __builtin_ctzll(ta); ta &= ta - 1; if ((d_n2[u] >> v) & 1ULL) cand |= (1ULL << u); }
            int c = __builtin_popcountll(cand);
            if (c == 0) return;
            if (c < best_cnt) { best_cnt = c; best_cand = cand; if (c == 1) break; }
        }
        if (best_cnt > 1) {
            u64 tw = remW;
            while (tw) {
                int v = __builtin_ctzll(tw); tw &= tw - 1;
                u64 cand = 0, ta = avail;
                while (ta) { int u = __builtin_ctzll(ta); ta &= ta - 1; if ((w_n2[u] >> v) & 1ULL) cand |= (1ULL << u); }
                int c = __builtin_popcountll(cand);
                if (c == 0) return;
                if (c < best_cnt) { best_cnt = c; best_cand = cand; if (c == 1) break; }
            }
        }
        while (best_cand) {
            int u = __builtin_ctzll(best_cand); best_cand &= best_cand - 1;
            dfs(Q | (1ULL << u), domW | w_n2[u], domR | d_n2[u], avail & ~adj_w[u]);
            if (found) return;
            avail &= ~(1ULL << u);
        }
    };
    dfs(0, 0, 0, Wprime);
    return found ? 1 : 0;
}

pair<bool, bool> test_split_upgAB(const Digraph &D, u64 A1, u64 A2, u64 A3) {
    u64 tA1 = A1 | (A2 & ~D.nplus_open(A1));
    u64 tA2 = A2 & D.nplus_open(A1);
    u64 tA1p = tA1 | (A3 & ~D.nplus_open(tA1));
    u64 A3p = A3 & D.nplus_open(tA1);
    u64 W = tA2 | A3p;
    u64 U = tA1p & ~D.nplus_open(W);

    vector<u64> KUs;
    enum_out_kernels(D, U, KUs, 256);
    bool ok32 = false, okA = false;
    for (u64 KU : KUs) {
        u64 Wprime = W & ~D.nplus_open(KU);
        u64 R = tA1p & ~D.nplus2_closed(KU);
        int res = check_Wprime_upgA(D, Wprime, R);
        if (res == 2) { ok32 = true; okA = true; break; }
        if (res == 1) okA = true;
    }
    return {ok32, okA};
}

void eval_4col1_print(const Digraph &D, const string &name) {
    u64 C[5] = {0,0,0,0,0};
    for (int i = 0; i < D.n; i++) C[D.col[i]] |= (1ULL << i);
    int pairs[6][4] = {{0,1,2,3},{0,2,1,3},{0,3,1,2},{2,3,0,1},{1,3,0,2},{1,2,0,3}};
    int sA=0, mA=0, fA=0;
    for (int i = 0; i < 6; i++) {
        u64 P = C[pairs[i][0]] | C[pairs[i][1]], Q = C[pairs[i][2]] | C[pairs[i][3]];
        sA += test_split_upgAB(D, P, Q, C[4]).second;
        mA += test_split_upgAB(D, P, C[4], Q).second;
        fA += test_split_upgAB(D, C[4], P, Q).second;
    }
    cout << name << " (n=" << D.n << ", sf=" << D.source_free() << ", sinkfree=" << D.sink_free()
         << ", SC=" << D.is_strongly_connected() << ", ori=" << D.is_oriented()
         << ", colOK=" << D.proper_coloring() << "): std(A3=r)=" << sA << "/6, mid(A2=r)=" << mA
         << "/6, first(A1=r)=" << fA << "/6, TOTAL=" << (sA+mA+fA) << "/18" << endl;
}

void eval_5col_print(const Digraph &D, const string &name) {
    u64 C[5] = {0,0,0,0,0};
    for (int i = 0; i < D.n; i++) C[D.col[i]] |= (1ULL << i);
    int pairs[6][4] = {{0,1,2,3},{0,2,1,3},{0,3,1,2},{2,3,0,1},{1,3,0,2},{1,2,0,3}};
    int s30=0, s90=0;
    for (int s = 0; s < 5; s++) {
        vector<int> rem; for (int c = 0; c < 5; c++) if (c != s) rem.push_back(c);
        for (int i = 0; i < 6; i++) {
            u64 P = C[rem[pairs[i][0]]] | C[rem[pairs[i][1]]];
            u64 Q = C[rem[pairs[i][2]]] | C[rem[pairs[i][3]]];
            int b1 = test_split_upgAB(D, P, Q, C[s]).second;
            int b2 = test_split_upgAB(D, P, C[s], Q).second;
            int b3 = test_split_upgAB(D, C[s], P, Q).second;
            s30 += b1;
            s90 += b1 + b2 + b3;
        }
    }
    cout << name << " (n=" << D.n << ", sf=" << D.source_free() << ", sinkfree=" << D.sink_free()
         << ", SC=" << D.is_strongly_connected() << ", ori=" << D.is_oriented()
         << ", colOK=" << D.proper_coloring() << "): std30=" << s30 << "/30, all90=" << s90 << "/90" << endl;
}

// Oriented private-out-clone blowup:
// For each u in D0, add k clones p_{u,j} in colors != col[u] with:
//   u -> p_{u,j}, and p_{u,j} -> v for all v in N+_{D0}(u) with col[v] != col[p_{u,j}] (or just one such v)
Digraph ori_clone_blowup(const Digraph &D0, bool keep_singleton_4, int copies, bool all_out_arcs) {
    int n0 = D0.n;
    Digraph D(n0 * (1 + copies));
    for (int i = 0; i < n0; i++) D.col[i] = D0.col[i];
    for (int u = 0; u < n0; u++)
        for (int v = 0; v < n0; v++)
            if (D0.has_arc(u, v)) D.add_arc(u, v);
    int idx = n0;
    for (int u = 0; u < n0; u++) {
        int added = 0;
        int maxc = keep_singleton_4 ? 4 : 5;
        for (int c = 0; c < maxc && added < copies; c++) {
            if (c == D0.col[u]) continue;
            // Check if u has at least one out-neighbor v with col[v] != c
            vector<int> outs;
            for (int v = 0; v < n0; v++)
                if (D0.has_arc(u, v) && D0.col[v] != c) outs.push_back(v);
            if (outs.empty()) continue;
            int p = idx++;
            D.col[p] = c;
            D.add_arc(u, p);
            if (all_out_arcs) {
                for (int v : outs) D.add_arc(p, v);
            } else {
                D.add_arc(p, outs[0]);
            }
            added++;
        }
    }
    D.n = idx;
    return D;
}

// Multi-digon blowup: for each u in D0, add `copies` private digons in distinct colors != col[u]
Digraph multi_digon_blowup(const Digraph &D0, bool keep_singleton_4, int copies) {
    int n0 = D0.n;
    Digraph D(n0 * (1 + copies));
    for (int i = 0; i < n0; i++) D.col[i] = D0.col[i];
    for (int u = 0; u < n0; u++)
        for (int v = 0; v < n0; v++)
            if (D0.has_arc(u, v)) D.add_arc(u, v);
    int idx = n0;
    int maxc = keep_singleton_4 ? 4 : 5;
    for (int u = 0; u < n0; u++) {
        int added = 0;
        for (int c = 0; c < maxc && added < copies; c++) {
            if (c == D0.col[u]) continue;
            int p = idx++;
            D.col[p] = c;
            D.add_arc(u, p);
            D.add_arc(p, u);
            added++;
        }
    }
    D.n = idx;
    return D;
}

int main() {
    // Base10_4col1_ori
    Digraph B4(10);
    int c4[10] = {0,1,2,3,0,1,2,3,0,4};
    for (int i = 0; i < 10; i++) B4.col[i] = c4[i];
    vector<pair<int,int>> a4 = {
        {0,1},{0,7},{1,3},{1,6},{1,7},{2,0},{2,4},{2,5},{3,4},{3,6},{3,8},
        {4,1},{4,9},{5,0},{5,3},{5,4},{5,8},{6,4},{6,5},{6,9},{7,2},{7,4},
        {7,6},{7,9},{8,1},{8,6},{9,1},{9,2},{9,3},{9,5},{9,8}
    };
    for (auto [u,v] : a4) B4.add_arc(u,v);

    // Base10_5col_ori
    Digraph B5(10);
    int c5[10] = {0,1,2,3,4,0,1,2,3,4};
    for (int i = 0; i < 10; i++) B5.col[i] = c5[i];
    vector<pair<int,int>> a5 = {
        {0,2},{0,3},{1,0},{1,2},{2,3},{2,4},{2,5},{2,9},{3,1},{3,7},{3,9},
        {4,1},{4,3},{4,6},{4,7},{5,4},{5,7},{6,5},{6,8},{7,6},{7,8},{7,9},
        {8,1},{8,2},{8,4},{8,5},{9,0},{9,1}
    };
    for (auto [u,v] : a5) B5.add_arc(u,v);

    cout << "=== 4-COL+1V BLOWUPS ON Base10_4col1_ori ===" << endl;
    eval_4col1_print(multi_digon_blowup(B4, true, 1), "4col1_1digon");
    eval_4col1_print(multi_digon_blowup(B4, true, 2), "4col1_2digon");
    eval_4col1_print(multi_digon_blowup(B4, true, 3), "4col1_3digon");
    eval_4col1_print(ori_clone_blowup(B4, true, 1, false), "4col1_1ori_1out");
    eval_4col1_print(ori_clone_blowup(B4, true, 2, false), "4col1_2ori_1out");
    eval_4col1_print(ori_clone_blowup(B4, true, 3, false), "4col1_3ori_1out");
    eval_4col1_print(ori_clone_blowup(B4, true, 1, true), "4col1_1ori_allout");
    eval_4col1_print(ori_clone_blowup(B4, true, 2, true), "4col1_2ori_allout");
    eval_4col1_print(ori_clone_blowup(B4, true, 3, true), "4col1_3ori_allout");

    cout << "\n=== 5-COL BLOWUPS ON Base10_5col_ori ===" << endl;
    eval_5col_print(multi_digon_blowup(B5, false, 1), "5col_1digon");
    eval_5col_print(multi_digon_blowup(B5, false, 2), "5col_2digon");
    eval_5col_print(multi_digon_blowup(B5, false, 3), "5col_3digon");
    eval_5col_print(ori_clone_blowup(B5, false, 1, false), "5col_1ori_1out");
    eval_5col_print(ori_clone_blowup(B5, false, 2, false), "5col_2ori_1out");
    eval_5col_print(ori_clone_blowup(B5, false, 3, false), "5col_3ori_1out");
    eval_5col_print(ori_clone_blowup(B5, false, 1, true), "5col_1ori_allout");
    eval_5col_print(ori_clone_blowup(B5, false, 2, true), "5col_2ori_allout");
    eval_5col_print(ori_clone_blowup(B5, false, 3, true), "5col_3ori_allout");
    return 0;
}
