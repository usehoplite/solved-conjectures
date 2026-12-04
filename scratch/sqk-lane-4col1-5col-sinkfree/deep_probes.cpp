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

pair<bool,bool> test_split_upgAB(const Digraph &D, u64 A1, u64 A2, u64 A3) {
    u64 tA1 = A1 | (A2 & ~D.nplus_open(A1));
    u64 tA2 = A2 & D.nplus_open(A1);
    u64 tA1p = tA1 | (A3 & ~D.nplus_open(tA1));
    u64 A3p = A3 & D.nplus_open(tA1);
    u64 W = tA2 | A3p;
    u64 U = tA1p & ~D.nplus_open(W);

    vector<u64> KUs;
    enum_out_kernels(D, U, KUs, 256);
    bool b32 = false, bA = false;
    for (u64 KU : KUs) {
        u64 Wprime = W & ~D.nplus_open(KU);
        u64 R = tA1p & ~D.nplus2_closed(KU);
        int res = check_Wprime_upgA(D, Wprime, R);
        if (res == 2) { b32 = true; bA = true; break; }
        if (res == 1) bA = true;
    }
    return {b32, bA};
}

void print_graph(const Digraph &D, const string &name) {
    cout << "=== " << name << " (n=" << D.n << ", sf=" << D.source_free()
         << ", sinkfree=" << D.sink_free() << ", SC=" << D.is_strongly_connected()
         << ", ori=" << D.is_oriented() << ", colOK=" << D.proper_coloring() << ") ===" << endl;
    cout << "cols: ";
    for (int i = 0; i < D.n; i++) cout << D.col[i] << (i+1<D.n?",":"");
    cout << "\narcs: ";
    bool first = true;
    for (int u = 0; u < D.n; u++)
        for (int v = 0; v < D.n; v++)
            if (D.has_arc(u, v)) { if (!first) cout << ","; cout << "(" << u << "," << v << ")"; first = false; }
    cout << endl;
}

// Check if D has Disjoint Pair-Covering (fast search over QKs)
pair<bool, pair<u64,u64>> find_disj_pc(const Digraph &D, int max_qks = 2000) {
    u64 all = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1);
    u64 n2[64], adj[64];
    for (int u = 0; u < D.n; u++) {
        n2[u] = D.nplus2_closed(1ULL << u);
        adj[u] = D.out[u] | D.in[u] | (1ULL << u);
    }
    vector<pair<u64,u64>> qks; // (Q, N+[Q])
    function<void(u64, u64, u64)> dfs = [&](u64 Q, u64 dom, u64 avail) {
        if ((int)qks.size() >= max_qks) return;
        u64 rem = all & ~dom;
        if (rem == 0) { qks.push_back({Q, D.nplus_closed(Q)}); return; }
        int best_cnt = 1000; u64 best_cand = 0;
        u64 t = rem;
        while (t) {
            int v = __builtin_ctzll(t); t &= t - 1;
            u64 cand = 0, ta = avail;
            while (ta) { int u = __builtin_ctzll(ta); ta &= ta - 1; if ((n2[u] >> v) & 1ULL) cand |= (1ULL << u); }
            int c = __builtin_popcountll(cand);
            if (c == 0) return;
            if (c < best_cnt) { best_cnt = c; best_cand = cand; if (c == 1) break; }
        }
        while (best_cand) {
            int u = __builtin_ctzll(best_cand); best_cand &= best_cand - 1;
            dfs(Q | (1ULL << u), dom | n2[u], avail & ~adj[u]);
            if ((int)qks.size() >= max_qks) return;
            avail &= ~(1ULL << u);
        }
    };
    dfs(0, 0, all);
    for (size_t i = 0; i < qks.size(); i++)
        for (size_t j = i + 1; j < qks.size(); j++)
            if ((qks[i].first & qks[j].first) == 0 && (qks[i].second | qks[j].second) == all)
                return {true, {qks[i].first, qks[j].first}};
    return {false, {0, 0}};
}

int eval_4col1_18(const Digraph &D) {
    u64 C[5] = {0,0,0,0,0};
    for (int i = 0; i < D.n; i++) C[D.col[i]] |= (1ULL << i);
    int pairs[6][4] = {{0,1,2,3},{0,2,1,3},{0,3,1,2},{2,3,0,1},{1,3,0,2},{1,2,0,3}};
    int tot = 0;
    for (int i = 0; i < 6; i++) {
        u64 P = C[pairs[i][0]] | C[pairs[i][1]], Q = C[pairs[i][2]] | C[pairs[i][3]];
        tot += test_split_upgAB(D, P, Q, C[4]).second;
        tot += test_split_upgAB(D, P, C[4], Q).second;
        tot += test_split_upgAB(D, C[4], P, Q).second;
    }
    return tot;
}

int eval_5col_90(const Digraph &D, bool upgA = true) {
    u64 C[5] = {0,0,0,0,0};
    for (int i = 0; i < D.n; i++) C[D.col[i]] |= (1ULL << i);
    int pairs[6][4] = {{0,1,2,3},{0,2,1,3},{0,3,1,2},{2,3,0,1},{1,3,0,2},{1,2,0,3}};
    int tot = 0;
    for (int s = 0; s < 5; s++) {
        vector<int> rem; for (int c = 0; c < 5; c++) if (c != s) rem.push_back(c);
        for (int i = 0; i < 6; i++) {
            u64 P = C[rem[pairs[i][0]]] | C[rem[pairs[i][1]]];
            u64 Q = C[rem[pairs[i][2]]] | C[rem[pairs[i][3]]];
            auto r1 = test_split_upgAB(D, P, Q, C[s]);
            auto r2 = test_split_upgAB(D, P, C[s], Q);
            auto r3 = test_split_upgAB(D, C[s], P, Q);
            tot += upgA ? (r1.second + r2.second + r3.second) : (r1.first + r2.first + r3.first);
        }
    }
    return tot;
}

Digraph delete_vertex(const Digraph &D, int rem_v) {
    Digraph G(D.n - 1);
    for (int i = 0, ni = 0; i < D.n; i++) {
        if (i == rem_v) continue;
        G.col[ni++] = D.col[i];
    }
    for (int u = 0, nu = 0; u < D.n; u++) {
        if (u == rem_v) continue;
        for (int v = 0, nv = 0; v < D.n; v++) {
            if (v == rem_v) continue;
            if (D.has_arc(u, v)) G.add_arc(nu, nv);
            nv++;
        }
        nu++;
    }
    return G;
}

int main() {
    mt19937 rng(314159);

    // 1. Minimize CE23_4col1_SC_ori_0of18
    cout << "=== 1. MINIMIZE CE23_4col1_SC_ori_0of18 ===" << endl;
    {
        Digraph D(23);
        int cols[23] = {0,1,2,3,0,1,2,3,0,4,0,1,2,1,0,0,0,1,0,0,0,1,0};
        for (int i = 0; i < 23; i++) D.col[i] = cols[i];
        vector<pair<int,int>> arcs = {
            {0,1},{0,7},{0,13},{1,3},{1,6},{1,7},{1,14},{2,0},{2,4},{2,5},{2,15},
            {3,4},{3,6},{3,8},{3,16},{4,1},{4,9},{4,17},{5,0},{5,3},{5,4},{5,8},{5,18},
            {6,4},{6,5},{6,9},{6,19},{7,2},{7,4},{7,6},{7,9},{7,20},{8,1},{8,6},{8,21},
            {9,1},{9,2},{9,3},{9,5},{9,8},{9,22},{10,1},{10,11},{11,12},{12,10},
            {13,10},{14,11},{15,11},{16,11},{17,10},{18,11},{19,11},{20,11},{21,10},{22,11}
        };
        for (auto [u,v] : arcs) D.add_arc(u, v);
        // Greedily delete vertices >= 13 (private vertices) while preserving SC, ori, and 0/18!
        bool changed = true;
        while (changed) {
            changed = false;
            for (int v = D.n - 1; v >= 0; v--) {
                if (D.col[v] == 4) continue;
                Digraph G = delete_vertex(D, v);
                if (G.source_free() && G.sink_free() && G.is_strongly_connected() && eval_4col1_18(G) == 0) {
                    D = G;
                    changed = true;
                    break;
                }
            }
        }
        auto [has_pc, qpair] = find_disj_pc(D);
        cout << "Minimized SC oriented 4-col+1v 0/18: n=" << D.n << ", has_Disj_PC=" << has_pc << endl;
        print_graph(D, "Min_4col1_SC_ori_0of18");
    }

    // 2. Find 5-col 0/90 Thm3.2 base at n=11 -> SC oriented 5-col 0/90 Upgrade A+B!
    cout << "\n=== 2. FIND 5-COL 0/90 SC ORIENTED OBSTRUCTION ===" << endl;
    {
        int n = 11, best90 = 100;
        Digraph bestB;
        for (int r = 0; r < 120 && best90 > 0; r++) {
            Digraph D(n);
            for (int i = 0; i < n; i++) D.col[i] = i % 5;
            for (int u = 0; u < n; u++)
                for (int v = u + 1; v < n; v++) {
                    if (D.col[u] == D.col[v]) continue;
                    int m = rng() % 3;
                    if (m == 1) D.add_arc(u, v);
                    else if (m == 2) D.add_arc(v, u);
                }
            for (int u = 0; u < n; u++) {
                if (D.in[u] == 0) for (int v = 0; v < n; v++) if (D.col[v] != D.col[u]) { D.add_arc(v, u); break; }
                if (D.out[u] == 0) for (int v = 0; v < n; v++) if (D.col[v] != D.col[u]) { D.add_arc(u, v); break; }
            }
            int cur = (D.source_free() && D.sink_free()) ? eval_5col_90(D, false) : 1000;
            if (cur < best90) { best90 = cur; bestB = D; }
            for (int st = 0; st < 1500 && best90 > 0; st++) {
                int u = rng() % n, v = rng() % n;
                if (u == v || D.col[u] == D.col[v]) continue;
                bool uv = D.has_arc(u,v), vu = D.has_arc(v,u);
                int m = rng() % 3;
                D.del_arc(u,v); D.del_arc(v,u);
                if (m == 1) D.add_arc(u,v);
                else if (m == 2) D.add_arc(v,u);
                int nxt = (D.source_free() && D.sink_free()) ? eval_5col_90(D, false) : 1000;
                double T = 1.2 * pow(0.05, (double)st / 1500);
                if (nxt <= cur || uniform_real_distribution<double>(0,1)(rng) < exp((cur - nxt) / T)) {
                    cur = nxt;
                    if (cur < best90) { best90 = cur; bestB = D; }
                } else {
                    D.del_arc(u,v); D.del_arc(v,u);
                    if (uv) D.add_arc(u,v);
                    if (vu) D.add_arc(v,u);
                }
            }
        }
        cout << "Best 5-col n=11 base thm32_90 = " << best90 << "/90 (SC=" << bestB.is_strongly_connected() << ")" << endl;
        if (best90 == 0) {
            int n0 = bestB.n;
            Digraph D(n0 + 3 + n0);
            for (int i = 0; i < n0; i++) D.col[i] = bestB.col[i];
            for (int u = 0; u < n0; u++)
                for (int v = 0; v < n0; v++)
                    if (bestB.has_arc(u, v)) D.add_arc(u, v);
            int z0 = n0, z1 = n0+1, z2 = n0+2;
            D.col[z0]=0; D.col[z1]=1; D.col[z2]=2;
            D.add_arc(z0,z1); D.add_arc(z1,z2); D.add_arc(z2,z0);
            for (int u = 0; u < n0; u++) {
                int p = n0 + 3 + u;
                D.col[p] = (bestB.col[u] + 1) % 5;
                D.add_arc(u, p);
                D.add_arc(p, D.col[p] == 0 ? z1 : z0);
            }
            int best_d90 = 100; Digraph bestDrain;
            for (int z = z0; z <= z2; z++) {
                for (int v = 0; v < n0; v++) {
                    if (D.col[z] == D.col[v]) continue;
                    Digraph G = D; G.add_arc(z, v);
                    int sc = eval_5col_90(G, true);
                    if (sc < best_d90) { best_d90 = sc; bestDrain = G; }
                }
            }
            cout << "5-col C3-drain SC ori upgA_90 = " << best_d90 << "/90 (n=" << bestDrain.n << ", SC=" << bestDrain.is_strongly_connected() << ")" << endl;
            if (best_d90 == 0) {
                // Minimize!
                bool changed = true;
                while (changed) {
                    changed = false;
                    for (int v = bestDrain.n - 1; v >= n0 + 3; v--) {
                        Digraph G = delete_vertex(bestDrain, v);
                        if (G.source_free() && G.sink_free() && G.is_strongly_connected() && eval_5col_90(G, true) == 0) {
                            bestDrain = G;
                            changed = true;
                            break;
                        }
                    }
                }
                auto [has_pc, qpair] = find_disj_pc(bestDrain);
                cout << "Minimized SC oriented 5-col 0/90: n=" << bestDrain.n << ", has_Disj_PC=" << has_pc << endl;
                print_graph(bestDrain, "Min_5col_SC_ori_0of90");
            }
        }
    }

    // 3. Deep test of 3-color-neighborhood (N+(r) or N-(r) misses C3) on ALL 36 splits
    cout << "\n=== 3. DEEP SA ON 3-COLOR-NEIGHBORHOOD (ALL 36 SPLITS) ===" << endl;
    for (int mode = 0; mode < 2; mode++) {
        int best36 = 100; Digraph bestD;
        for (int n : {10, 11}) {
            for (int r = 0; r < 60 && best36 > 0; r++) {
                Digraph D(n);
                for (int i = 0; i < n - 1; i++) D.col[i] = i % 4;
                D.col[n - 1] = 4;
                int rv = n - 1;
                auto allowed = [&](int u, int v) {
                    if (u == v || D.col[u] == D.col[v]) return false;
                    if (mode == 0 && u == rv && D.col[v] == 3) return false;
                    if (mode == 1 && v == rv && D.col[u] == 3) return false;
                    return true;
                };
                for (int u = 0; u < n; u++)
                    for (int v = u + 1; v < n; v++) {
                        if (D.col[u] == D.col[v]) continue;
                        bool uv = allowed(u,v), vu = allowed(v,u);
                        if (uv && vu) { int m = rng()%3; if (m==1) D.add_arc(u,v); else if (m==2) D.add_arc(v,u); }
                        else if (uv && rng()%2) D.add_arc(u,v);
                        else if (vu && rng()%2) D.add_arc(v,u);
                    }
                for (int u = 0; u < n; u++) {
                    if (D.in[u] == 0) for (int v = 0; v < n; v++) if (allowed(v, u)) { D.add_arc(v, u); break; }
                    if (D.out[u] == 0) for (int v = 0; v < n; v++) if (allowed(u, v)) { D.add_arc(u, v); break; }
                }
                auto eval36_thm32 = [&](const Digraph &G) {
                    if (!G.source_free() || !G.sink_free()) return 1000;
                    u64 C[5] = {0,0,0,0,0};
                    for (int i = 0; i < G.n; i++) C[G.col[i]] |= (1ULL << i);
                    int pairs[6][4] = {{0,1,2,3},{0,2,1,3},{0,3,1,2},{2,3,0,1},{1,3,0,2},{1,2,0,3}};
                    int tot = 0;
                    for (int i = 0; i < 6; i++) {
                        u64 P = C[pairs[i][0]] | C[pairs[i][1]], Q = C[pairs[i][2]] | C[pairs[i][3]];
                        tot += test_split_upgAB(G, P, Q, C[4]).first;
                        tot += test_split_upgAB(G, P, C[4], Q).first;
                        tot += test_split_upgAB(G, C[4], P, Q).first;
                    }
                    u64 C3r = C[3] | C[4];
                    int tri[3][3] = {{0,1,2}, {0,2,1}, {1,2,0}};
                    int perm[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
                    for (int i = 0; i < 3; i++) {
                        array<u64,3> parts = {C[tri[i][0]] | C[tri[i][1]], C[tri[i][2]], C3r};
                        for (int p = 0; p < 6; p++)
                            tot += test_split_upgAB(G, parts[perm[p][0]], parts[perm[p][1]], parts[perm[p][2]]).first;
                    }
                    return tot;
                };
                int cur = eval36_thm32(D);
                if (cur < best36) { best36 = cur; bestD = D; }
                for (int st = 0; st < 1200 && best36 > 0; st++) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v || D.col[u] == D.col[v]) continue;
                    bool uv_ok = allowed(u,v), vu_ok = allowed(v,u);
                    bool huv = D.has_arc(u,v), hvu = D.has_arc(v,u);
                    D.del_arc(u,v); D.del_arc(v,u);
                    if (uv_ok && vu_ok) { int m = rng()%3; if (m==1) D.add_arc(u,v); else if (m==2) D.add_arc(v,u); }
                    else if (uv_ok && rng()%2) D.add_arc(u,v);
                    else if (vu_ok && rng()%2) D.add_arc(v,u);
                    int nxt = eval36_thm32(D);
                    double T = 1.0 * pow(0.05, (double)st / 1200);
                    if (nxt <= cur || uniform_real_distribution<double>(0,1)(rng) < exp((cur - nxt) / T)) {
                        cur = nxt;
                        if (cur < best36) { best36 = cur; bestD = D; }
                    } else {
                        D.del_arc(u,v); D.del_arc(v,u);
                        if (huv) D.add_arc(u,v);
                        if (hvu) D.add_arc(v,u);
                    }
                }
            }
        }
        cout << "  mode=" << (mode==0?"N+(r) misses C3":"N-(r) misses C3")
             << ": best thm32_36 = " << best36 << "/36 (n=" << bestD.n << ", SC=" << bestD.is_strongly_connected() << ")" << endl;
        if (best36 == 0) {
            print_graph(bestD, mode==0 ? "Base_3col_Nplus_0of36" : "Base_3col_Nminus_0of36");
        }
    }

    // 4. Bipartite + Acyclic + IS: search for 0/6 Thm3.2 base!
    cout << "\n=== 4. BIPARTITE + ACYCLIC + IS: SEARCH FOR 0/6 Thm3.2 BASE ===" << endl;
    {
        int n = 12, best6 = 100;
        Digraph bestD;
        int nB0 = 3, nB1 = 3, nAc = 3, nI = 3;
        u64 mB = ((1ULL << 6) - 1), mAc = ((1ULL << 3) - 1) << 6, mI = ((1ULL << 3) - 1) << 9;
        auto can_arc = [&](int u, int v) {
            if (u == v) return false;
            if (u < 3 && v < 3) return false;
            if (u >= 3 && u < 6 && v >= 3 && v < 6) return false;
            if (u >= 9 && v >= 9) return false;
            if (u >= 6 && u < 9 && v >= 6 && v < 9 && u > v) return false;
            return true;
        };
        for (int r = 0; r < 60 && best6 > 0; r++) {
            Digraph D(n);
            for (int u = 0; u < n; u++)
                for (int v = u + 1; v < n; v++) {
                    bool uv = can_arc(u,v), vu = can_arc(v,u);
                    if (uv && vu) { int m = rng()%3; if (m==1) D.add_arc(u,v); else if (m==2) D.add_arc(v,u); }
                    else if (uv && rng()%2) D.add_arc(u,v);
                    else if (vu && rng()%2) D.add_arc(v,u);
                }
            for (int u = 0; u < n; u++) {
                if (D.in[u] == 0) for (int v = 0; v < n; v++) if (can_arc(v,u)) { D.add_arc(v,u); break; }
                if (D.out[u] == 0) for (int v = 0; v < n; v++) if (can_arc(u,v)) { D.add_arc(u,v); break; }
            }
            auto eval6 = [&](const Digraph &G) {
                if (!G.source_free() || !G.sink_free()) return 100;
                array<u64,3> sp[6] = {{mB,mAc,mI},{mAc,mB,mI},{mB,mI,mAc},{mAc,mI,mB},{mI,mB,mAc},{mI,mAc,mB}};
                int cnt = 0;
                for (int i = 0; i < 6; i++) cnt += test_split_upgAB(G, sp[i][0], sp[i][1], sp[i][2]).first;
                return cnt;
            };
            int cur = eval6(D);
            if (cur < best6) { best6 = cur; bestD = D; }
            for (int st = 0; st < 1200 && best6 > 0; st++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                bool uv = can_arc(u,v), vu = can_arc(v,u);
                if (!uv && !vu) continue;
                bool huv = D.has_arc(u,v), hvu = D.has_arc(v,u);
                D.del_arc(u,v); D.del_arc(v,u);
                if (uv && vu) { int m = rng()%3; if (m==1) D.add_arc(u,v); else if (m==2) D.add_arc(v,u); }
                else if (uv && rng()%2) D.add_arc(u,v);
                else if (vu && rng()%2) D.add_arc(v,u);
                int nxt = eval6(D);
                double T = 1.0 * pow(0.05, (double)st / 1200);
                if (nxt <= cur || uniform_real_distribution<double>(0,1)(rng) < exp((cur - nxt) / T)) {
                    cur = nxt;
                    if (cur < best6) { best6 = cur; bestD = D; }
                } else {
                    D.del_arc(u,v); D.del_arc(v,u);
                    if (huv) D.add_arc(u,v);
                    if (hvu) D.add_arc(v,u);
                }
            }
        }
        cout << "  Bip+Acyc+IS n=12 best thm32_6 = " << best6 << "/6 (SC=" << bestD.is_strongly_connected() << ")" << endl;
        if (best6 == 0) {
            array<u64,3> sp[6] = {{mB,mAc,mI},{mAc,mB,mI},{mB,mI,mAc},{mAc,mI,mB},{mI,mB,mAc},{mI,mAc,mB}};
            int cntA = 0;
            for (int i = 0; i < 6; i++) cntA += test_split_upgAB(bestD, sp[i][0], sp[i][1], sp[i][2]).second;
            cout << "  -> on this 0/6 Thm3.2 base, upgA_6 = " << cntA << "/6" << endl;
            print_graph(bestD, "Base12_BipAcycIS_0of6_Thm32");
        }
    }
    return 0;
}
