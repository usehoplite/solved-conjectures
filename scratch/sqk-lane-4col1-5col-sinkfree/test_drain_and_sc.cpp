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
    void del_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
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

bool test_split_upgAB(const Digraph &D, u64 A1, u64 A2, u64 A3) {
    u64 tA1 = A1 | (A2 & ~D.nplus_open(A1));
    u64 tA2 = A2 & D.nplus_open(A1);
    u64 tA1p = tA1 | (A3 & ~D.nplus_open(tA1));
    u64 A3p = A3 & D.nplus_open(tA1);
    u64 W = tA2 | A3p;
    u64 U = tA1p & ~D.nplus_open(W);

    vector<u64> KUs;
    enum_out_kernels(D, U, KUs, 256);
    for (u64 KU : KUs) {
        u64 Wprime = W & ~D.nplus_open(KU);
        u64 R = tA1p & ~D.nplus2_closed(KU);
        if (check_Wprime_upgA(D, Wprime, R) > 0) return true;
    }
    return false;
}

pair<int,int> eval_4col1(const Digraph &D) {
    u64 C[5] = {0,0,0,0,0};
    for (int i = 0; i < D.n; i++) C[D.col[i]] |= (1ULL << i);
    int pairs[6][4] = {{0,1,2,3},{0,2,1,3},{0,3,1,2},{2,3,0,1},{1,3,0,2},{1,2,0,3}};
    int sA=0, tot=0;
    for (int i = 0; i < 6; i++) {
        u64 P = C[pairs[i][0]] | C[pairs[i][1]], Q = C[pairs[i][2]] | C[pairs[i][3]];
        int b1 = test_split_upgAB(D, P, Q, C[4]);
        int b2 = test_split_upgAB(D, P, C[4], Q);
        int b3 = test_split_upgAB(D, C[4], P, Q);
        sA += b1; tot += b1 + b2 + b3;
    }
    return {sA, tot};
}

pair<int,int> eval_5col(const Digraph &D) {
    u64 C[5] = {0,0,0,0,0};
    for (int i = 0; i < D.n; i++) C[D.col[i]] |= (1ULL << i);
    int pairs[6][4] = {{0,1,2,3},{0,2,1,3},{0,3,1,2},{2,3,0,1},{1,3,0,2},{1,2,0,3}};
    int s30=0, s90=0;
    for (int s = 0; s < 5; s++) {
        vector<int> rem; for (int c = 0; c < 5; c++) if (c != s) rem.push_back(c);
        for (int i = 0; i < 6; i++) {
            u64 P = C[rem[pairs[i][0]]] | C[rem[pairs[i][1]]];
            u64 Q = C[rem[pairs[i][2]]] | C[rem[pairs[i][3]]];
            int b1 = test_split_upgAB(D, P, Q, C[s]);
            int b2 = test_split_upgAB(D, P, C[s], Q);
            int b3 = test_split_upgAB(D, C[s], P, Q);
            s30 += b1; s90 += b1 + b2 + b3;
        }
    }
    return {s30, s90};
}

// Oriented sink-free C3-drain blowup:
// Add 1 (or 2) private vertex p_u for each u in D0, plus a 3-cycle z0->z1->z2->z0 (colors 0,1,2)
// Each p_u has u -> p_u and p_u -> z_c (where c != col[p_u]).
Digraph c3_drain_blowup(const Digraph &D0, bool keep_singleton_4, int copies, bool add_return_arc = false) {
    int n0 = D0.n;
    Digraph D(64);
    for (int i = 0; i < n0; i++) D.col[i] = D0.col[i];
    for (int u = 0; u < n0; u++)
        for (int v = 0; v < n0; v++)
            if (D0.has_arc(u, v)) D.add_arc(u, v);
    int z0 = n0, z1 = n0 + 1, z2 = n0 + 2;
    D.col[z0] = 0; D.col[z1] = 1; D.col[z2] = 2;
    D.add_arc(z0, z1); D.add_arc(z1, z2); D.add_arc(z2, z0);
    int idx = n0 + 3;
    int maxc = keep_singleton_4 ? 4 : 5;
    for (int u = 0; u < n0; u++) {
        int added = 0;
        for (int c = 0; c < maxc && added < copies; c++) {
            if (c == D0.col[u]) continue;
            int p = idx++;
            D.col[p] = c;
            D.add_arc(u, p);
            int zt = (c == 0) ? z1 : z0;
            D.add_arc(p, zt);
            added++;
        }
    }
    D.n = idx;
    if (add_return_arc) {
        // Add z0 -> some vertex in D0 of color != 0
        for (int v = 0; v < n0; v++) if (D.col[v] != 0) { D.add_arc(z0, v); break; }
    }
    return D;
}

void print_graph(const Digraph &D, const string &name) {
    cout << "=== " << name << " (n=" << D.n << ", sf=" << D.source_free()
         << ", sinkfree=" << D.sink_free() << ", SC=" << D.is_strongly_connected()
         << ", ori=" << D.is_oriented() << ", colOK=" << D.proper_coloring() << ") ===" << endl;
    cout << "cols: ";
    for (int i = 0; i < D.n; i++) cout << D.col[i] << (i+1<D.n?",":"");
    cout << endl << "arcs: ";
    bool first = true;
    for (int u = 0; u < D.n; u++)
        for (int v = 0; v < D.n; v++)
            if (D.has_arc(u, v)) {
                if (!first) cout << ",";
                cout << "(" << u << "," << v << ")";
                first = false;
            }
    cout << endl;
}

int main() {
    Digraph B4(10);
    int c4[10] = {0,1,2,3,0,1,2,3,0,4};
    for (int i = 0; i < 10; i++) B4.col[i] = c4[i];
    vector<pair<int,int>> a4 = {
        {0,1},{0,7},{1,3},{1,6},{1,7},{2,0},{2,4},{2,5},{3,4},{3,6},{3,8},
        {4,1},{4,9},{5,0},{5,3},{5,4},{5,8},{6,4},{6,5},{6,9},{7,2},{7,4},
        {7,6},{7,9},{8,1},{8,6},{9,1},{9,2},{9,3},{9,5},{9,8}
    };
    for (auto [u,v] : a4) B4.add_arc(u,v);

    Digraph B5(10);
    int c5[10] = {0,1,2,3,4,0,1,2,3,4};
    for (int i = 0; i < 10; i++) B5.col[i] = c5[i];
    vector<pair<int,int>> a5 = {
        {0,2},{0,3},{1,0},{1,2},{2,3},{2,4},{2,5},{2,9},{3,1},{3,7},{3,9},
        {4,1},{4,3},{4,6},{4,7},{5,4},{5,7},{6,5},{6,8},{7,6},{7,8},{7,9},
        {8,1},{8,2},{8,4},{8,5},{9,0},{9,1}
    };
    for (auto [u,v] : a5) B5.add_arc(u,v);

    cout << "=== C3-DRAIN BLOWUPS (ORIENTED, SINK-FREE!) ===" << endl;
    for (int cp : {1, 2}) {
        for (bool ret : {false, true}) {
            auto D = c3_drain_blowup(B4, true, cp, ret);
            auto [s, t] = eval_4col1(D);
            cout << "4col1_drain(cp=" << cp << ",ret=" << ret << ",n=" << D.n
                 << ",ori=" << D.is_oriented() << ",sf=" << D.source_free()
                 << ",sinkf=" << D.sink_free() << ",SC=" << D.is_strongly_connected()
                 << "): std=" << s << "/6, ALL=" << t << "/18" << endl;
            if (t == 0) print_graph(D, "CE_4col1_ori_drain");
        }
    }
    for (int cp : {1, 2}) {
        for (bool ret : {false, true}) {
            auto D = c3_drain_blowup(B5, false, cp, ret);
            auto [s30, s90] = eval_5col(D);
            cout << "5col_drain(cp=" << cp << ",ret=" << ret << ",n=" << D.n
                 << ",ori=" << D.is_oriented() << ",sf=" << D.source_free()
                 << ",sinkf=" << D.sink_free() << ",SC=" << D.is_strongly_connected()
                 << "): std30=" << s30 << "/30, ALL90=" << s90 << "/90" << endl;
            if (s30 == 0 || s90 == 0) print_graph(D, "CE_5col_ori_drain");
        }
    }

    // Try all return arcs z_k -> v for 4col1_drain(cp=1) and 5col_drain(cp=1) to see if SC + ori hits 0/18 or 0/30!
    cout << "\n=== TRY ALL RETURN ARCS FOR SC ORIENTED ===" << endl;
    {
        auto Dbase = c3_drain_blowup(B4, true, 1, false);
        int best_t = 100; Digraph bestD;
        for (int z = 10; z <= 12; z++) {
            for (int v = 0; v < 10; v++) {
                if (Dbase.col[z] == Dbase.col[v]) continue;
                Digraph D = Dbase;
                D.add_arc(z, v);
                auto [s, t] = eval_4col1(D);
                if (t < best_t) { best_t = t; bestD = D; }
            }
        }
        cout << "4col1 SC ori best over 1 return arc: ALL=" << best_t << "/18 (SC=" << bestD.is_strongly_connected() << ")" << endl;
        if (best_t == 0) print_graph(bestD, "CE23_4col1_SC_ori_0of18");
    }
    {
        auto Dbase = c3_drain_blowup(B5, false, 1, false);
        int best_30 = 100, best_90 = 100; Digraph bestD;
        for (int z = 10; z <= 12; z++) {
            for (int v = 0; v < 10; v++) {
                if (Dbase.col[z] == Dbase.col[v]) continue;
                Digraph D = Dbase;
                D.add_arc(z, v);
                auto [s30, s90] = eval_5col(D);
                if (s90 < best_90) { best_90 = s90; best_30 = s30; bestD = D; }
            }
        }
        cout << "5col SC ori best over 1 return arc: std30=" << best_30 << "/30, ALL90=" << best_90 << "/90 (SC=" << bestD.is_strongly_connected() << ")" << endl;
    }

    // Now test SA on digon_blowup(Base10) to see if we get 0/18 (4-col+1v, n=20, SC, digons)
    // and 0/90 (5-col, n=20, SC, digons)!
    cout << "\n=== SA ON 10v BASE FOR DIGON BLOWUP (n=20, SC) ===" << endl;
    mt19937 rng(123);
    auto run_digon_sa = [&](Digraph B, bool is4) {
        auto make_dig = [&](const Digraph &D0) {
            int n0 = D0.n;
            Digraph D(2 * n0);
            for (int i = 0; i < n0; i++) {
                D.col[i] = D0.col[i];
                D.col[n0 + i] = is4 ? ((D0.col[i] == 4) ? 0 : (D0.col[i] + 1) % 4) : ((D0.col[i] + 1) % 5);
            }
            for (int u = 0; u < n0; u++)
                for (int v = 0; v < n0; v++)
                    if (D0.has_arc(u, v)) D.add_arc(u, v);
            for (int u = 0; u < n0; u++) { D.add_arc(u, n0+u); D.add_arc(n0+u, u); }
            return D;
        };
        auto score = [&](const Digraph &D0) {
            if (!D0.is_strongly_connected()) return 1000;
            auto D = make_dig(D0);
            return is4 ? eval_4col1(D).second : eval_5col(D).second;
        };
        int cur = score(B), best = cur;
        Digraph bestB = B;
        for (int st = 0; st < 1500 && best > 0; st++) {
            int u = rng() % 10, v = rng() % 10;
            if (u == v || B.col[u] == B.col[v]) continue;
            bool uv = B.has_arc(u,v), vu = B.has_arc(v,u);
            int m = rng() % 3;
            B.del_arc(u,v); B.del_arc(v,u);
            if (m == 1) B.add_arc(u,v);
            else if (m == 2) B.add_arc(v,u);
            int nxt = score(B);
            if (nxt <= cur || uniform_real_distribution<double>(0,1)(rng) < exp((cur - nxt) / 0.8)) {
                cur = nxt;
                if (cur < best) { best = cur; bestB = B; }
            } else {
                B.del_arc(u,v); B.del_arc(v,u);
                if (uv) B.add_arc(u,v);
                if (vu) B.add_arc(v,u);
            }
        }
        auto Dfin = make_dig(bestB);
        if (is4) {
            auto [s,t] = eval_4col1(Dfin);
            cout << "4col1 digon SA best (n=20, SC=" << Dfin.is_strongly_connected() << "): std=" << s << "/6, ALL=" << t << "/18" << endl;
            if (t == 0) print_graph(Dfin, "CE20_4col1_SC_digon_0of18");
        } else {
            auto [s,t] = eval_5col(Dfin);
            cout << "5col digon SA best (n=20, SC=" << Dfin.is_strongly_connected() << "): std30=" << s << "/30, ALL90=" << t << "/90" << endl;
            if (t == 0 || s == 0) print_graph(Dfin, "CE20_5col_SC_digon");
        }
    };
    run_digon_sa(B4, true);
    run_digon_sa(B5, false);
    return 0;
}
