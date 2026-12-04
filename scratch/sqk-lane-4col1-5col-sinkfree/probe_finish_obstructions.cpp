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

bool has_disj_pc(const Digraph &D, int max_qks = 3000) {
    u64 all = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1);
    u64 n2[64], adj[64];
    for (int u = 0; u < D.n; u++) {
        n2[u] = D.nplus2_closed(1ULL << u);
        adj[u] = D.out[u] | D.in[u] | (1ULL << u);
    }
    vector<pair<u64,u64>> qks;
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
                return true;
    return false;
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

int eval_36_4col1(const Digraph &G, bool upgA) {
    u64 C[5] = {0,0,0,0,0};
    for (int i = 0; i < G.n; i++) C[G.col[i]] |= (1ULL << i);
    int pairs[6][4] = {{0,1,2,3},{0,2,1,3},{0,3,1,2},{2,3,0,1},{1,3,0,2},{1,2,0,3}};
    int tot = 0;
    for (int i = 0; i < 6; i++) {
        u64 P = C[pairs[i][0]] | C[pairs[i][1]], Q = C[pairs[i][2]] | C[pairs[i][3]];
        auto r1 = test_split_upgAB(G, P, Q, C[4]);
        auto r2 = test_split_upgAB(G, P, C[4], Q);
        auto r3 = test_split_upgAB(G, C[4], P, Q);
        tot += upgA ? (r1.second + r2.second + r3.second) : (r1.first + r2.first + r3.first);
    }
    u64 C3r = C[3] | C[4];
    int tri[3][3] = {{0,1,2}, {0,2,1}, {1,2,0}};
    int perm[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
    for (int i = 0; i < 3; i++) {
        array<u64,3> parts = {C[tri[i][0]] | C[tri[i][1]], C[tri[i][2]], C3r};
        for (int p = 0; p < 6; p++) {
            auto r = test_split_upgAB(G, parts[perm[p][0]], parts[perm[p][1]], parts[perm[p][2]]);
            tot += upgA ? r.second : r.first;
        }
    }
    return tot;
}

int main() {
    // 1. C3-drain on Base_3col_Nminus_0of36 -> SC oriented 4-col+1v with N-(r) hitting <= 3 colors, 0/36 Upgrade A+B!
    cout << "=== 1. SC ORIENTED 3-COLOR-NEIGHBORHOOD (N-(r) misses C3) 0/36 UPGRADE A+B ===" << endl;
    {
        Digraph B(11);
        int c[11] = {0,1,2,3,0,1,2,3,0,1,4};
        for (int i = 0; i < 11; i++) B.col[i] = c[i];
        vector<pair<int,int>> a = {
            {0,6},{0,9},{1,4},{1,8},{2,0},{2,1},{2,3},{2,8},{2,9},{3,1},{3,4},{3,9},
            {4,2},{4,5},{4,6},{5,6},{6,9},{6,10},{7,0},{7,1},{7,5},{7,6},{7,8},
            {8,3},{8,5},{8,6},{8,9},{8,10},{9,4},{9,7},{9,10},{10,0},{10,2},{10,3},{10,4},{10,5},{10,7}
        };
        for (auto [u,v] : a) B.add_arc(u,v);
        int n0 = 11;
        Digraph D(n0 + 3 + n0);
        for (int i = 0; i < n0; i++) D.col[i] = B.col[i];
        for (auto [u,v] : a) D.add_arc(u,v);
        int z0=11, z1=12, z2=13;
        D.col[z0]=0; D.col[z1]=1; D.col[z2]=2;
        D.add_arc(z0,z1); D.add_arc(z1,z2); D.add_arc(z2,z0);
        for (int u = 0; u < n0; u++) {
            int p = 14 + u;
            D.col[p] = (B.col[u] == 4) ? 0 : ((B.col[u] + 1) % 4);
            D.add_arc(u, p);
            D.add_arc(p, D.col[p] == 0 ? z1 : z0);
        }
        // Check no return arc AND best return arc (preserving N-(10) misses color 3!)
        cout << "  Without return arc: upgA_36 = " << eval_36_4col1(D, true) << "/36" << endl;
        int best36 = 100; Digraph bestD;
        for (int z = z0; z <= z2; z++) {
            for (int v = 0; v < n0; v++) {
                if (D.col[z] == D.col[v] || v == 10) continue; // don't add in-arc to r=10
                Digraph G = D; G.add_arc(z, v);
                int sc = eval_36_4col1(G, true);
                if (sc < best36) { best36 = sc; bestD = G; }
            }
        }
        cout << "  With 1 return arc (SC=" << bestD.is_strongly_connected()
             << ", ori=" << bestD.is_oriented() << "): upgA_36 = " << best36
             << "/36, has_Disj_PC=" << has_disj_pc(bestD) << endl;
        if (best36 == 0) print_graph(bestD, "CE25_3col_Nminus_SC_ori_0of36");
    }

    // 2. C3-drain on Base12_BipAcycIS_0of6_Thm32 -> SC oriented Bip+Acyc+IS 0/6 Upgrade A+B!
    cout << "\n=== 2. SC ORIENTED BIPARTITE + ACYCLIC + IS 0/6 UPGRADE A+B ===" << endl;
    {
        // Base12: B0={0,1,2}, B1={3,4,5}, Ac={6,7,8} (arcs only i<j), I={9,10,11}
        Digraph B(12);
        vector<pair<int,int>> a = {
            {0,3},{0,4},{0,8},{0,9},{0,10},{1,9},{1,10},{1,11},{2,5},{3,2},{3,10},
            {4,2},{4,7},{4,11},{5,1},{5,6},{5,10},{6,0},{6,2},{6,3},{6,7},{6,8},{6,10},{6,11},
            {7,0},{7,1},{7,3},{7,9},{7,11},{8,2},{8,3},{8,5},{8,9},{8,10},{9,2},{9,4},{9,5},{9,6},{10,2},{10,4},{11,8}
        };
        for (auto [u,v] : a) B.add_arc(u,v);
        // Add C3 drain: z0=12 in B0, z1=13 in B1, z2=14 in Ac (after 6,7,8, so Ac is still acyclic!)
        // Add private vertex p_u for each u in 0..11:
        //   if u in B0 (0..2): put p_u in B1, p_u -> z0 (B0) -> wait, B1->B0 is bipartite OK!
        //   if u in B1 (3..5): put p_u in B0, p_u -> z1 (B1) -> B0->B1 is bipartite OK!
        //   if u in Ac (6..8): put p_u in B0, p_u -> z1 (B1) -> OK!
        //   if u in I (9..11): put p_u in B0, p_u -> z1 (B1) -> OK!
        // Check: ALL p_u are in B = B0 U B1 (and z0 in B0, z1 in B1, z2 in Ac), so B stays bipartite, Ac={6,7,8,14} stays acyclic (no arcs out of 14 to 6,7,8!), I={9,10,11} stays IS!
        // Wait: for split where A1 = Ac or A1 = I, we also want private vertices in Ac and I!
        // Let's put 1 private vertex per u: for u in B, put p_u in Ac (at the bottom of Ac, before z2, so p_u -> z2 is valid in Ac!) or in I!
        // Specifically: Ac order = {6, 7, 8, p_0..p_5, z2} (all p_u -> z2, no arcs among p_u, no arcs from p_u to 6,7,8 -> ACYCLIC!).
        // And for u in Ac U I (6..11), put p_u in B0, with p_u -> z1 (B1)!
        Digraph D(27);
        for (auto [u,v] : a) D.add_arc(u,v);
        int z0 = 12, z1 = 13, z2 = 14; // z0 in B0, z1 in B1, z2 in Ac
        D.add_arc(z0, z1); D.add_arc(z1, z2); D.add_arc(z2, z0);
        u64 mB = ((1ULL << 6) - 1) | (1ULL << z0) | (1ULL << z1);
        u64 mAc = (((1ULL << 3) - 1) << 6) | (1ULL << z2);
        u64 mI = ((1ULL << 3) - 1) << 9;
        for (int u = 0; u < 12; u++) {
            int p = 15 + u;
            D.add_arc(u, p);
            if (u < 6) {
                // Put p in Ac (before z2)
                mAc |= (1ULL << p);
                D.add_arc(p, z2);
            } else {
                // Put p in B0
                mB |= (1ULL << p);
                D.add_arc(p, z1);
            }
        }
        auto eval6 = [&](const Digraph &G) {
            array<u64,3> sp[6] = {{mB,mAc,mI},{mAc,mB,mI},{mB,mI,mAc},{mAc,mI,mB},{mI,mB,mAc},{mI,mAc,mB}};
            int cA = 0;
            for (int i = 0; i < 6; i++) cA += test_split_upgAB(G, sp[i][0], sp[i][1], sp[i][2]).second;
            return cA;
        };
        cout << "  Without return arc: upgA_6 = " << eval6(D) << "/6" << endl;
        // Try adding return arc z0 -> v (v in B1 U Ac U I) or z1 -> v (v in B0 U Ac U I) or z2 -> v (v in B U I)
        int best6 = 100; Digraph bestD;
        for (int z : {z0, z1, z2}) {
            for (int v = 0; v < 12; v++) {
                if (z == z0 && v < 3) continue; // B0->B0 forbidden
                if (z == z1 && v >= 3 && v < 6) continue; // B1->B1 forbidden
                if (z == z2 && v >= 6 && v < 9) continue; // z2 is last in Ac, so z2->Ac forbidden
                Digraph G = D; G.add_arc(z, v);
                int sc = eval6(G);
                if (sc < best6) { best6 = sc; bestD = G; }
            }
        }
        cout << "  With 1 return arc (n=" << bestD.n << ", SC=" << bestD.is_strongly_connected()
             << ", ori=" << bestD.is_oriented() << "): upgA_6 = " << best6
             << "/6, has_Disj_PC=" << has_disj_pc(bestD) << endl;
        if (best6 == 0) {
            cout << "  mB=" << mB << " mAc=" << mAc << " mI=" << mI << endl;
            print_graph(bestD, "CE27_BipAcycIS_SC_ori_0of6");
        }
    }

    // 3. Check N+(r) missing C3 at n=11, 12 for 0/36!
    cout << "\n=== 3. CHECK N+(r) MISSES C3 AT n=11, 12 FOR 0/36 ===" << endl;
    mt19937 rng(4242);
    {
        int best36 = 100; Digraph bestD;
        for (int n : {11, 12}) {
            for (int r = 0; r < 60 && best36 > 0; r++) {
                Digraph D(n);
                for (int i = 0; i < n - 1; i++) D.col[i] = i % 4;
                D.col[n - 1] = 4;
                int rv = n - 1;
                auto allowed = [&](int u, int v) {
                    if (u == v || D.col[u] == D.col[v]) return false;
                    if (u == rv && D.col[v] == 3) return false;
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
                int cur = (D.source_free() && D.sink_free()) ? eval_36_4col1(D, false) : 1000;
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
                    int nxt = (D.source_free() && D.sink_free()) ? eval_36_4col1(D, false) : 1000;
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
        cout << "  N+(r) misses C3: best thm32_36 = " << best36 << "/36 (n=" << bestD.n << ", SC=" << bestD.is_strongly_connected() << ")" << endl;
        if (best36 == 0) print_graph(bestD, "Base_3col_Nplus_0of36");
    }
    return 0;
}
