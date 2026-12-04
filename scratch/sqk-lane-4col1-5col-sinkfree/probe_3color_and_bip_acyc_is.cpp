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

// Check Corollary 1.1: does {N^-(v) & W' : v in R} admit an OKP transversal T <= W'?
// Specifically check the two canonical OKP subsets of W': T1 = W' & tA2, T2 = W' & A3'
bool check_cor11_canonical(const Digraph &D, u64 Wprime, u64 tA2, u64 A3p, u64 R) {
    u64 T1 = Wprime & tA2;
    u64 T2 = Wprime & A3p;
    bool ok1 = true, ok2 = true;
    u64 tr = R;
    while (tr) {
        int v = __builtin_ctzll(tr); tr &= tr - 1;
        if ((D.in[v] & T1) == 0) ok1 = false;
        if ((D.in[v] & T2) == 0) ok2 = false;
        if (!ok1 && !ok2) return false;
    }
    return ok1 || ok2;
}

// Returns (thm32, cor11, upgA)
tuple<bool,bool,bool> test_split_full(const Digraph &D, u64 A1, u64 A2, u64 A3) {
    u64 tA1 = A1 | (A2 & ~D.nplus_open(A1));
    u64 tA2 = A2 & D.nplus_open(A1);
    u64 tA1p = tA1 | (A3 & ~D.nplus_open(tA1));
    u64 A3p = A3 & D.nplus_open(tA1);
    u64 W = tA2 | A3p;
    u64 U = tA1p & ~D.nplus_open(W);

    vector<u64> KUs;
    enum_out_kernels(D, U, KUs, 128);
    bool b32 = false, bCor = false, bA = false;
    for (u64 KU : KUs) {
        u64 Wprime = W & ~D.nplus_open(KU);
        u64 R = tA1p & ~D.nplus2_closed(KU);
        if (check_cor11_canonical(D, Wprime, tA2, A3p, R)) { bCor = true; bA = true; }
        int res = check_Wprime_upgA(D, Wprime, R);
        if (res == 2) { b32 = true; bCor = true; bA = true; break; }
        if (res == 1) bA = true;
    }
    return {b32, bCor, bA};
}

// Test 1: 4-col+1v with N+(r) missing C3 (color 3) OR N-(r) missing C3 (color 3)
// Check ALL 18 standard/nonstandard splits PLUS the 18 splits using (C3 U {r}) as an acyclic OKP part!
void test_3color_neighborhood() {
    cout << "=== TEST 1: 4-Col+1v with N+(r) or N-(r) missing C_3 (<= 3 color classes) ===" << endl;
    mt19937 rng(777);
    for (int mode = 0; mode < 2; mode++) { // 0: N+(r) misses C3; 1: N-(r) misses C3
        for (int allow_dig : {0, 1}) {
            int best_thm32_18 = 100, best_thm32_36 = 100, best_upgA_18 = 100, best_upgA_36 = 100;
            Digraph bestD;
            for (int n : {9, 10, 11, 13}) {
                for (int r = 0; r < 25; r++) {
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
                            bool uv = allowed(u, v), vu = allowed(v, u);
                            if (uv && vu) {
                                int m = rng() % (allow_dig ? 4 : 3);
                                if (m == 1) D.add_arc(u, v);
                                else if (m == 2) D.add_arc(v, u);
                                else if (m == 3) { D.add_arc(u, v); D.add_arc(v, u); }
                            } else if (uv) {
                                if (rng() % 2) D.add_arc(u, v);
                            } else if (vu) {
                                if (rng() % 2) D.add_arc(v, u);
                            }
                        }
                    // Ensure source-free and sink-free
                    for (int u = 0; u < n; u++) {
                        if (D.in[u] == 0) {
                            for (int v = 0; v < n; v++) if (allowed(v, u)) { D.add_arc(v, u); break; }
                        }
                        if (D.out[u] == 0) {
                            for (int v = 0; v < n; v++) if (allowed(u, v)) { D.add_arc(u, v); break; }
                        }
                    }
                    auto eval36 = [&](const Digraph &G) {
                        if (!G.source_free() || !G.sink_free()) return make_tuple(100,100,100,100);
                        u64 C[5] = {0,0,0,0,0};
                        for (int i = 0; i < G.n; i++) C[G.col[i]] |= (1ULL << i);
                        int pairs[6][4] = {{0,1,2,3},{0,2,1,3},{0,3,1,2},{2,3,0,1},{1,3,0,2},{1,2,0,3}};
                        int t18=0, a18=0, t36=0, a36=0;
                        for (int i = 0; i < 6; i++) {
                            u64 P = C[pairs[i][0]] | C[pairs[i][1]], Q = C[pairs[i][2]] | C[pairs[i][3]];
                            for (auto sp : vector<array<u64,3>>{{P,Q,C[4]}, {P,C[4],Q}, {C[4],P,Q}}) {
                                auto [b32, bCor, bA] = test_split_full(G, sp[0], sp[1], sp[2]);
                                t18 += b32; a18 += bA; t36 += b32; a36 += bA;
                            }
                        }
                        // Extra 18 splits using C3 U {r} as an OKP part (3 choices for singleton among {0,1,2} x 6 permutations)
                        u64 C3r = C[3] | C[4];
                        int tri[3][3] = {{0,1,2}, {0,2,1}, {1,2,0}};
                        for (int i = 0; i < 3; i++) {
                            u64 P = C[tri[i][0]] | C[tri[i][1]];
                            u64 S = C[tri[i][2]];
                            array<u64,3> parts = {P, S, C3r};
                            int perm[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
                            for (int p = 0; p < 6; p++) {
                                auto [b32, bCor, bA] = test_split_full(G, parts[perm[p][0]], parts[perm[p][1]], parts[perm[p][2]]);
                                t36 += b32; a36 += bA;
                            }
                        }
                        return make_tuple(t18, t36, a18, a36);
                    };

                    auto [t18, t36, a18, a36] = eval36(D);
                    int cur = t36; // minimize thm32_36 first!
                    for (int st = 0; st < 800; st++) {
                        int u = rng() % n, v = rng() % n;
                        if (u == v || D.col[u] == D.col[v]) continue;
                        bool uv_ok = allowed(u, v), vu_ok = allowed(v, u);
                        bool had_uv = D.has_arc(u, v), had_vu = D.has_arc(v, u);
                        D.del_arc(u, v); D.del_arc(v, u);
                        if (uv_ok && vu_ok) {
                            int m = rng() % (allow_dig ? 4 : 3);
                            if (m == 1) D.add_arc(u, v);
                            else if (m == 2) D.add_arc(v, u);
                            else if (m == 3) { D.add_arc(u, v); D.add_arc(v, u); }
                        } else if (uv_ok) {
                            if (rng() % 2) D.add_arc(u, v);
                        } else if (vu_ok) {
                            if (rng() % 2) D.add_arc(v, u);
                        }
                        auto [nt18, nt36, na18, na36] = eval36(D);
                        int nxt = nt36;
                        if (nxt <= cur || uniform_real_distribution<double>(0,1)(rng) < exp((cur - nxt) / 1.0)) {
                            cur = nxt;
                            if (nt18 < best_thm32_18) best_thm32_18 = nt18;
                            if (nt36 < best_thm32_36) { best_thm32_36 = nt36; bestD = D; }
                            if (na18 < best_upgA_18) best_upgA_18 = na18;
                            if (na36 < best_upgA_36) best_upgA_36 = na36;
                        } else {
                            D.del_arc(u, v); D.del_arc(v, u);
                            if (had_uv) D.add_arc(u, v);
                            if (had_vu) D.add_arc(v, u);
                        }
                    }
                }
            }
            cout << "  mode=" << (mode==0?"N+(r) misses C3":"N-(r) misses C3")
                 << " dig=" << allow_dig
                 << ": min thm32_18=" << best_thm32_18 << "/18, min thm32_36=" << best_thm32_36
                 << "/36, min upgA_18=" << best_upgA_18 << "/18, min upgA_36=" << best_upgA_36 << "/36" << endl;
        }
    }
}

// Test 2: Find 0/90 5-col Thm3.2 base (n=11 or 12) -> C3-drain gives SC oriented 5-col 0/90 Upgrade A+B!
void test_5col_0of90() {
    cout << "\n=== TEST 2: Search for 5-Col 0/90 Thm3.2 base (n=10,11,12) -> SC Oriented 0/90 Upgrade A+B ===" << endl;
    mt19937 rng(999);
    for (int n : {10, 11, 12}) {
        int best90 = 100;
        Digraph bestD;
        for (int r = 0; r < 25 && best90 > 0; r++) {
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
            auto eval90_thm32 = [&](const Digraph &G) {
                if (!G.source_free() || !G.sink_free()) return 1000;
                u64 C[5] = {0,0,0,0,0};
                for (int i = 0; i < G.n; i++) C[G.col[i]] |= (1ULL << i);
                int pairs[6][4] = {{0,1,2,3},{0,2,1,3},{0,3,1,2},{2,3,0,1},{1,3,0,2},{1,2,0,3}};
                int cnt = 0;
                for (int s = 0; s < 5; s++) {
                    vector<int> rem; for (int c = 0; c < 5; c++) if (c != s) rem.push_back(c);
                    for (int i = 0; i < 6; i++) {
                        u64 P = C[rem[pairs[i][0]]] | C[rem[pairs[i][1]]];
                        u64 Q = C[rem[pairs[i][2]]] | C[rem[pairs[i][3]]];
                        cnt += get<0>(test_split_full(G, P, Q, C[s]));
                        cnt += get<0>(test_split_full(G, P, C[s], Q));
                        cnt += get<0>(test_split_full(G, C[s], P, Q));
                    }
                }
                return cnt;
            };
            int cur = eval90_thm32(D);
            if (cur < best90) { best90 = cur; bestD = D; }
            for (int st = 0; st < 1500 && best90 > 0; st++) {
                int u = rng() % n, v = rng() % n;
                if (u == v || D.col[u] == D.col[v]) continue;
                bool uv = D.has_arc(u,v), vu = D.has_arc(v,u);
                int m = rng() % 3;
                D.del_arc(u,v); D.del_arc(v,u);
                if (m == 1) D.add_arc(u,v);
                else if (m == 2) D.add_arc(v,u);
                int nxt = eval90_thm32(D);
                double T = 1.5 * pow(0.05, (double)st / 1500);
                if (nxt <= cur || uniform_real_distribution<double>(0,1)(rng) < exp((cur - nxt) / T)) {
                    cur = nxt;
                    if (cur < best90) { best90 = cur; bestD = D; }
                } else {
                    D.del_arc(u,v); D.del_arc(v,u);
                    if (uv) D.add_arc(u,v);
                    if (vu) D.add_arc(v,u);
                }
            }
        }
        cout << "  n=" << n << " best 5-col thm32_90 = " << best90 << "/90 (SC=" << bestD.is_strongly_connected() << ")" << endl;
        if (best90 == 0) {
            // Apply C3-drain blowup + return arc!
            int n0 = bestD.n;
            Digraph D(n0 + 3 + n0);
            for (int i = 0; i < n0; i++) D.col[i] = bestD.col[i];
            for (int u = 0; u < n0; u++)
                for (int v = 0; v < n0; v++)
                    if (bestD.has_arc(u, v)) D.add_arc(u, v);
            int z0 = n0, z1 = n0+1, z2 = n0+2;
            D.col[z0]=0; D.col[z1]=1; D.col[z2]=2;
            D.add_arc(z0,z1); D.add_arc(z1,z2); D.add_arc(z2,z0);
            for (int u = 0; u < n0; u++) {
                int p = n0 + 3 + u;
                D.col[p] = (bestD.col[u] + 1) % 5;
                D.add_arc(u, p);
                D.add_arc(p, D.col[p] == 0 ? z1 : z0);
            }
            // Test all return arcs
            int best_drain_90 = 100; Digraph bestDrain;
            for (int z = z0; z <= z2; z++) {
                for (int v = 0; v < n0; v++) {
                    if (D.col[z] == D.col[v]) continue;
                    Digraph G = D; G.add_arc(z, v);
                    u64 C[5] = {0,0,0,0,0};
                    for (int i = 0; i < G.n; i++) C[G.col[i]] |= (1ULL << i);
                    int pairs[6][4] = {{0,1,2,3},{0,2,1,3},{0,3,1,2},{2,3,0,1},{1,3,0,2},{1,2,0,3}};
                    int cntA = 0;
                    for (int s = 0; s < 5; s++) {
                        vector<int> rem; for (int c = 0; c < 5; c++) if (c != s) rem.push_back(c);
                        for (int i = 0; i < 6; i++) {
                            u64 P = C[rem[pairs[i][0]]] | C[rem[pairs[i][1]]];
                            u64 Q = C[rem[pairs[i][2]]] | C[rem[pairs[i][3]]];
                            cntA += get<2>(test_split_full(G, P, Q, C[s]));
                            cntA += get<2>(test_split_full(G, P, C[s], Q));
                            cntA += get<2>(test_split_full(G, C[s], P, Q));
                        }
                    }
                    if (cntA < best_drain_90) { best_drain_90 = cntA; bestDrain = G; }
                }
            }
            cout << "  -> SC oriented C3-drain (n=" << bestDrain.n << ", SC=" << bestDrain.is_strongly_connected()
                 << ", ori=" << bestDrain.is_oriented() << "): upgA_90 = " << best_drain_90 << "/90" << endl;
            if (best_drain_90 == 0) {
                cout << "  CE_5COL_SC_ORI_0OF90 cols: ";
                for (int i = 0; i < bestDrain.n; i++) cout << bestDrain.col[i] << (i+1<bestDrain.n?",":"");
                cout << "\n  arcs: ";
                bool first = true;
                for (int u = 0; u < bestDrain.n; u++)
                    for (int v = 0; v < bestDrain.n; v++)
                        if (bestDrain.has_arc(u, v)) { if (!first) cout << ","; cout << "(" << u << "," << v << ")"; first=false; }
                cout << endl;
            }
            break;
        }
    }
}

// Test 3: Adversarial SA on Sink-Free Bipartite + Acyclic + IS (n=10..18, oriented & digons)
// Partition: B (bipartite, colors 0,1), Ac (acyclic, vertices ordered so arcs only i<j), I (independent set)
// 6 ordered splits of (B, Ac, I)
void test_bip_acyc_is_sa() {
    cout << "\n=== TEST 3: Adversarial SA on Sink-Free Bipartite + Acyclic + IS (6 ordered splits) ===" << endl;
    mt19937 rng(2026);
    for (int allow_dig : {0, 1}) {
        int min_cor_2 = 100, min_cor_6 = 100, min_upgA_2 = 100, min_upgA_6 = 100;
        Digraph bestD;
        for (int n : {10, 12, 15, 18}) {
            int nB0 = n / 4, nB1 = n / 4, nAc = n / 4, nI = n - nB0 - nB1 - nAc;
            u64 mB = ((1ULL << (nB0 + nB1)) - 1);
            u64 mAc = ((1ULL << nAc) - 1) << (nB0 + nB1);
            u64 mI = ((1ULL << nI) - 1) << (nB0 + nB1 + nAc);
            auto can_arc = [&](int u, int v) {
                if (u == v) return false;
                // B0: 0..nB0-1, B1: nB0..nB0+nB1-1, Ac: nB0+nB1..nB0+nB1+nAc-1, I: rest
                bool uB0 = u < nB0, uB1 = u >= nB0 && u < nB0+nB1;
                bool vB0 = v < nB0, vB1 = v >= nB0 && v < nB0+nB1;
                bool uAc = u >= nB0+nB1 && u < nB0+nB1+nAc;
                bool vAc = v >= nB0+nB1 && v < nB0+nB1+nAc;
                bool uI = u >= nB0+nB1+nAc, vI = v >= nB0+nB1+nAc;
                if (uB0 && vB0) return false;
                if (uB1 && vB1) return false;
                if (uI && vI) return false;
                if (uAc && vAc && u > v) return false; // Acyclic: only u < v
                return true;
            };
            for (int r = 0; r < 20; r++) {
                Digraph D(n);
                for (int u = 0; u < n; u++)
                    for (int v = u + 1; v < n; v++) {
                        bool uv = can_arc(u, v), vu = can_arc(v, u);
                        if (uv && vu) {
                            int m = rng() % (allow_dig ? 4 : 3);
                            if (m == 1) D.add_arc(u, v);
                            else if (m == 2) D.add_arc(v, u);
                            else if (m == 3) { D.add_arc(u, v); D.add_arc(v, u); }
                        } else if (uv) {
                            if (rng() % 2) D.add_arc(u, v);
                        } else if (vu) {
                            if (rng() % 2) D.add_arc(v, u);
                        }
                    }
                for (int u = 0; u < n; u++) {
                    if (D.in[u] == 0) for (int v = 0; v < n; v++) if (can_arc(v, u)) { D.add_arc(v, u); break; }
                    if (D.out[u] == 0) for (int v = 0; v < n; v++) if (can_arc(u, v)) { D.add_arc(u, v); break; }
                }
                auto eval6 = [&](const Digraph &G) {
                    if (!G.source_free() || !G.sink_free()) return make_tuple(100,100,100,100);
                    array<u64,3> sp[6] = {
                        {mB, mAc, mI}, {mAc, mB, mI},
                        {mB, mI, mAc}, {mAc, mI, mB},
                        {mI, mB, mAc}, {mI, mAc, mB}
                    };
                    int c2=0, c6=0, a2=0, a6=0;
                    for (int i = 0; i < 6; i++) {
                        auto [b32, bCor, bA] = test_split_full(G, sp[i][0], sp[i][1], sp[i][2]);
                        if (i < 2) { c2 += bCor; a2 += bA; }
                        c6 += bCor; a6 += bA;
                    }
                    return make_tuple(c2, c6, a2, a6);
                };
                auto [c2, c6, a2, a6] = eval6(D);
                int cur = a6 * 10 + c6;
                for (int st = 0; st < 800; st++) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    bool uv = can_arc(u, v), vu = can_arc(v, u);
                    if (!uv && !vu) continue;
                    bool huv = D.has_arc(u,v), hvu = D.has_arc(v,u);
                    D.del_arc(u,v); D.del_arc(v,u);
                    if (uv && vu) {
                        int m = rng() % (allow_dig ? 4 : 3);
                        if (m == 1) D.add_arc(u,v);
                        else if (m == 2) D.add_arc(v,u);
                        else if (m == 3) { D.add_arc(u,v); D.add_arc(v,u); }
                    } else if (uv) {
                        if (rng() % 2) D.add_arc(u,v);
                    } else if (vu) {
                        if (rng() % 2) D.add_arc(v,u);
                    }
                    auto [nc2, nc6, na2, na6] = eval6(D);
                    int nxt = na6 * 10 + nc6;
                    if (nxt <= cur || uniform_real_distribution<double>(0,1)(rng) < exp((cur - nxt) / 3.0)) {
                        cur = nxt;
                        if (nc2 < min_cor_2) min_cor_2 = nc2;
                        if (nc6 < min_cor_6) min_cor_6 = nc6;
                        if (na2 < min_upgA_2) min_upgA_2 = na2;
                        if (na6 < min_upgA_6) { min_upgA_6 = na6; bestD = D; }
                    } else {
                        D.del_arc(u,v); D.del_arc(v,u);
                        if (huv) D.add_arc(u,v);
                        if (hvu) D.add_arc(v,u);
                    }
                }
            }
        }
        cout << "  dig=" << allow_dig << ": min cor11_2=" << min_cor_2 << "/2, cor11_6=" << min_cor_6
             << "/6, upgA_2=" << min_upgA_2 << "/2, upgA_6=" << min_upgA_6 << "/6" << endl;
    }
}

int main() {
    test_3color_neighborhood();
    test_5col_0of90();
    test_bip_acyc_is_sa();
    return 0;
}
