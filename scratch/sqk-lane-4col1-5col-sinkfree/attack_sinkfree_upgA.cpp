#include <bits/stdc++.h>
using namespace std;

using u64 = uint64_t;

struct Digraph {
    int n;
    u64 out[64];
    u64 in[64];
    int col[64]; // 0..3 for C1..C4, 4 for r (or C5)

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
        for (int i = 0; i < n; i++)
            if (out[i] & in[i]) return false;
        return true;
    }
    bool is_strongly_connected() const {
        if (n == 0) return true;
        auto bfs = [&](bool rev) {
            u64 vis = 1ULL;
            queue<int> q;
            q.push(0);
            while (!q.empty()) {
                int u = q.front(); q.pop();
                u64 nxt = (rev ? in[u] : out[u]) & ~vis;
                while (nxt) {
                    int v = __builtin_ctzll(nxt);
                    nxt &= nxt - 1;
                    vis |= (1ULL << v);
                    q.push(v);
                }
            }
            return vis == ((n == 64) ? ~0ULL : ((1ULL << n) - 1));
        };
        return bfs(false) && bfs(true);
    }
    u64 nplus_open(u64 S) const {
        u64 res = 0;
        u64 t = S;
        while (t) {
            int u = __builtin_ctzll(t);
            t &= t - 1;
            res |= out[u];
        }
        return res;
    }
    u64 nplus_closed(u64 S) const { return S | nplus_open(S); }
    u64 nplus2_closed(u64 S) const { return nplus_closed(nplus_closed(S)); }
};

// Enumerate all out-kernels of D[mask]
void enum_out_kernels(const Digraph &D, u64 mask, vector<u64> &res, int limit = 256) {
    res.clear();
    // Backtracking: choose a vertex not yet dominated, branch on its in-neighborhood (closed) in mask
    function<void(u64, u64, u64)> dfs = [&](u64 K, u64 dom, u64 avail) {
        if ((int)res.size() >= limit) return;
        u64 rem = mask & ~dom;
        if (rem == 0) {
            res.push_back(K);
            return;
        }
        // Pick vertex in rem with fewest valid choices in avail
        int best_v = -1, best_cnt = 1000;
        u64 best_cand = 0;
        u64 t = rem;
        while (t) {
            int v = __builtin_ctzll(t);
            t &= t - 1;
            u64 cand = ((D.in[v] | (1ULL << v)) & avail);
            int c = __builtin_popcountll(cand);
            if (c == 0) return; // dead end
            if (c < best_cnt) {
                best_cnt = c;
                best_v = v;
                best_cand = cand;
                if (c == 1) break;
            }
        }
        while (best_cand) {
            int u = __builtin_ctzll(best_cand);
            best_cand &= best_cand - 1;
            // Pick u into K: cannot pick any in-neighbor or out-neighbor of u, nor u itself
            u64 new_avail = avail & ~(D.out[u] | D.in[u] | (1ULL << u));
            u64 new_dom = dom | ((D.out[u] | (1ULL << u)) & mask);
            dfs(K | (1ULL << u), new_dom, new_avail);
            if ((int)res.size() >= limit) return;
            // For subsequent branches, u is excluded from avail to avoid duplicates
            avail &= ~(1ULL << u);
        }
    };
    dfs(0, 0, mask);
}

// Check if D[W'] has a QK Q_{W'} that 2-dominates R = tA1' \ N+2_D[K_U] in D.
// Also checks if D[W'] has an out-kernel.
// Returns: 0 = fail Upgrade A, 1 = Upgrade A succeeds (Two Disj QKs), 2 = Upgrade A succeeds AND Thm 3.2 (out-kernel on W') succeeds
int check_Wprime_upgA(const Digraph &D, u64 Wprime, u64 R, bool &has_ok) {
    vector<u64> oks;
    enum_out_kernels(D, Wprime, oks, 1);
    has_ok = !oks.empty();
    if (has_ok) return 2;

    // Need independent set Q <= Wprime such that:
    // 1. Q 2-dominates Wprime within D[Wprime]
    // 2. Q 2-dominates R within D
    // Precompute for each u in Wprime:
    //   w_n1[u] = ({u} | out[u]) & Wprime
    //   w_n2[u] = N+2_{D[W']}[u]
    //   d_n2[u] = N+2_D[u] & R
    u64 w_n2[64], d_n2[64], adj_w[64];
    u64 t = Wprime;
    while (t) {
        int u = __builtin_ctzll(t);
        t &= t - 1;
        u64 n1_w = (D.out[u] | (1ULL << u)) & Wprime;
        w_n2[u] = n1_w | (D.nplus_open(n1_w) & Wprime);
        d_n2[u] = D.nplus2_closed(1ULL << u) & R;
        adj_w[u] = (D.out[u] | D.in[u] | (1ULL << u)) & Wprime;
    }

    // Backtracking to find independent set Q <= Wprime covering Wprime (via w_n2) and R (via d_n2)
    bool found = false;
    function<void(u64, u64, u64, u64)> dfs = [&](u64 Q, u64 domW, u64 domR, u64 avail) {
        if (found) return;
        u64 remW = Wprime & ~domW;
        u64 remR = R & ~domR;
        if (remW == 0 && remR == 0) {
            found = true;
            return;
        }
        // Pick most constrained uncovered vertex in remW or remR
        u64 best_cand = 0;
        int best_cnt = 1000;
        // Check remR first (often tighter!)
        u64 tr = remR;
        while (tr) {
            int v = __builtin_ctzll(tr);
            tr &= tr - 1;
            u64 cand = 0;
            u64 ta = avail;
            while (ta) {
                int u = __builtin_ctzll(ta);
                ta &= ta - 1;
                if ((d_n2[u] >> v) & 1ULL) cand |= (1ULL << u);
            }
            int c = __builtin_popcountll(cand);
            if (c == 0) return;
            if (c < best_cnt) {
                best_cnt = c;
                best_cand = cand;
                if (c == 1) break;
            }
        }
        if (best_cnt > 1) {
            u64 tw = remW;
            while (tw) {
                int v = __builtin_ctzll(tw);
                tw &= tw - 1;
                u64 cand = 0;
                u64 ta = avail;
                while (ta) {
                    int u = __builtin_ctzll(ta);
                    ta &= ta - 1;
                    if ((w_n2[u] >> v) & 1ULL) cand |= (1ULL << u);
                }
                int c = __builtin_popcountll(cand);
                if (c == 0) return;
                if (c < best_cnt) {
                    best_cnt = c;
                    best_cand = cand;
                    if (c == 1) break;
                }
            }
        }
        while (best_cand) {
            int u = __builtin_ctzll(best_cand);
            best_cand &= best_cand - 1;
            dfs(Q | (1ULL << u), domW | w_n2[u], domR | d_n2[u], avail & ~adj_w[u]);
            if (found) return;
            avail &= ~(1ULL << u);
        }
    };
    dfs(0, 0, 0, Wprime);
    return found ? 1 : 0;
}

// Test one 3-OKP split (A1, A2, A3) under Upgrade A+B (trying all K_U in D[U])
// Returns: pair(thm32_anyKU, upgA_anyKU)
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
        bool has_ok = false;
        int res = check_Wprime_upgA(D, Wprime, R, has_ok);
        if (res == 2) { ok32 = true; okA = true; break; }
        if (res == 1) { okA = true; }
    }
    return {ok32, okA};
}

// Generate all 18 splits for 4-col+1v (colors 0,1,2,3 and singleton 4)
// 6 standard splits: A1 = C_a U C_b, A2 = C_c U C_d, A3 = {r}
// 6 A2={r} splits: A1 = C_a U C_b, A2 = {r}, A3 = C_c U C_d
// 6 A1={r} splits: A1 = {r}, A2 = C_a U C_b, A3 = C_c U C_d
vector<array<u64, 3>> get_18_splits_4col1(const Digraph &D) {
    u64 C[5] = {0,0,0,0,0};
    for (int i = 0; i < D.n; i++) C[D.col[i]] |= (1ULL << i);
    vector<array<u64, 3>> splits;
    int pairs[6][4] = {
        {0,1,2,3}, {0,2,1,3}, {0,3,1,2},
        {2,3,0,1}, {1,3,0,2}, {1,2,0,3}
    };
    // 6 standard (A3 = {r})
    for (int i = 0; i < 6; i++) {
        u64 P = C[pairs[i][0]] | C[pairs[i][1]];
        u64 Q = C[pairs[i][2]] | C[pairs[i][3]];
        splits.push_back({P, Q, C[4]});
    }
    // 6 with A2 = {r}
    for (int i = 0; i < 6; i++) {
        u64 P = C[pairs[i][0]] | C[pairs[i][1]];
        u64 Q = C[pairs[i][2]] | C[pairs[i][3]];
        splits.push_back({P, C[4], Q});
    }
    // 6 with A1 = {r}
    for (int i = 0; i < 6; i++) {
        u64 P = C[pairs[i][0]] | C[pairs[i][1]];
        u64 Q = C[pairs[i][2]] | C[pairs[i][3]];
        splits.push_back({C[4], P, Q});
    }
    return splits;
}

// Generate all 30 splits for 5-col: choose 1 singleton color (5 ways) x 6 ordered partitions of remaining 4 into (2,2), wait:
// In 5-col, a 3-OKP partition into (2,2,1) has 5 choices for the singleton, 3 unordered ways to pair the other 4 = 15 unordered partitions,
// and 3! = 6 orderings of each = 90 ordered splits!
// Wait: in Lane 78/81, "30 splits" means 5 choices of singleton A3, and 6 ordered pairs (A1, A2) of the remaining 4!
// Let's also check ALL 90 ordered splits!
vector<array<u64, 3>> get_splits_5col(const Digraph &D, bool all90 = false) {
    u64 C[5] = {0,0,0,0,0};
    for (int i = 0; i < D.n; i++) C[D.col[i]] |= (1ULL << i);
    vector<array<u64, 3>> splits;
    for (int s = 0; s < 5; s++) {
        vector<int> rem;
        for (int c = 0; c < 5; c++) if (c != s) rem.push_back(c);
        int pairs[6][4] = {
            {0,1,2,3}, {0,2,1,3}, {0,3,1,2},
            {2,3,0,1}, {1,3,0,2}, {1,2,0,3}
        };
        for (int i = 0; i < 6; i++) {
            u64 P = C[rem[pairs[i][0]]] | C[rem[pairs[i][1]]];
            u64 Q = C[rem[pairs[i][2]]] | C[rem[pairs[i][3]]];
            splits.push_back({P, Q, C[s]});
            if (all90) {
                splits.push_back({P, C[s], Q});
                splits.push_back({C[s], P, Q});
            }
        }
    }
    return splits;
}

struct Score {
    int thm32_std, upgA_std;
    int thm32_all, upgA_all;
};

Score eval_4col1(const Digraph &D) {
    auto splits = get_18_splits_4col1(D);
    Score s{0,0,0,0};
    for (int i = 0; i < 18; i++) {
        auto [b32, bA] = test_split_upgAB(D, splits[i][0], splits[i][1], splits[i][2]);
        if (i < 6) { s.thm32_std += b32; s.upgA_std += bA; }
        s.thm32_all += b32; s.upgA_all += bA;
    }
    return s;
}

Score eval_5col(const Digraph &D) {
    auto splits30 = get_splits_5col(D, false);
    auto splits90 = get_splits_5col(D, true);
    Score s{0,0,0,0};
    for (auto &sp : splits30) {
        auto [b32, bA] = test_split_upgAB(D, sp[0], sp[1], sp[2]);
        s.thm32_std += b32; s.upgA_std += bA;
    }
    for (auto &sp : splits90) {
        auto [b32, bA] = test_split_upgAB(D, sp[0], sp[1], sp[2]);
        s.thm32_all += b32; s.upgA_all += bA;
    }
    return s;
}

// Digon blowup: for each v in 0..D0.n-1, add p_v with v <-> p_v, color(p_v) != color(v)
// For 4-col+1v, p_v must get a color in 0..3 different from col[v]! (So r=4 stays unique singleton!)
Digraph digon_blowup(const Digraph &D0, bool keep_singleton_4, int shift = 1) {
    int n0 = D0.n;
    Digraph D(2 * n0);
    for (int i = 0; i < n0; i++) {
        D.col[i] = D0.col[i];
        if (keep_singleton_4) {
            D.col[n0 + i] = (D0.col[i] == 4) ? (shift % 4) : ((D0.col[i] + shift) % 4);
        } else {
            D.col[n0 + i] = (D0.col[i] + shift) % 5;
        }
    }
    for (int u = 0; u < n0; u++)
        for (int v = 0; v < n0; v++)
            if (D0.has_arc(u, v)) D.add_arc(u, v);
    for (int u = 0; u < n0; u++) {
        D.add_arc(u, n0 + u);
        D.add_arc(n0 + u, u);
    }
    return D;
}

// Oriented 3-cycle blowup: for each v in 0..D0.n-1, add p_v, q_v with v -> p_v -> q_v -> v
// Colors: p_v and q_v get two distinct colors in 0..3 different from col[v]
Digraph c3_blowup(const Digraph &D0, bool keep_singleton_4) {
    int n0 = D0.n;
    Digraph D(3 * n0);
    for (int i = 0; i < n0; i++) {
        D.col[i] = D0.col[i];
        int c = D0.col[i];
        if (keep_singleton_4) {
            if (c == 4) { D.col[n0 + i] = 0; D.col[2*n0 + i] = 1; }
            else { D.col[n0 + i] = (c + 1) % 4; D.col[2*n0 + i] = (c + 2) % 4; }
        } else {
            D.col[n0 + i] = (c + 1) % 5;
            D.col[2*n0 + i] = (c + 2) % 5;
        }
    }
    for (int u = 0; u < n0; u++)
        for (int v = 0; v < n0; v++)
            if (D0.has_arc(u, v)) D.add_arc(u, v);
    for (int u = 0; u < n0; u++) {
        D.add_arc(u, n0 + u);
        D.add_arc(n0 + u, 2 * n0 + u);
        D.add_arc(2 * n0 + u, u);
    }
    return D;
}

// SA to find a 0/18 (4-col+1v) or 0/30 (5-col) Thm3.2/UpgB base graph D0
Digraph find_base_thm32_ce(int n, bool is_4col1, bool allow_digons, int restarts, int steps, mt19937 &rng) {
    Digraph bestD(n);
    int bestScore = 1000;
    for (int r = 0; r < restarts; r++) {
        Digraph D(n);
        if (is_4col1) {
            for (int i = 0; i < n - 1; i++) D.col[i] = i % 4;
            D.col[n - 1] = 4;
        } else {
            for (int i = 0; i < n; i++) D.col[i] = i % 5;
        }
        // Random initial edges respecting coloring
        for (int u = 0; u < n; u++) {
            for (int v = u + 1; v < n; v++) {
                if (D.col[u] == D.col[v]) continue;
                int mode = rng() % (allow_digons ? 4 : 3);
                if (mode == 1) D.add_arc(u, v);
                else if (mode == 2) D.add_arc(v, u);
                else if (mode == 3) { D.add_arc(u, v); D.add_arc(v, u); }
            }
        }
        // Make source-free and sink-free
        for (int u = 0; u < n; u++) {
            if (D.in[u] == 0) {
                int v = (u + 1) % n;
                while (D.col[v] == D.col[u]) v = (v + 1) % n;
                D.add_arc(v, u);
            }
            if (D.out[u] == 0) {
                int v = (u + 2) % n;
                while (D.col[v] == D.col[u]) v = (v + 1) % n;
                D.add_arc(u, v);
            }
        }
        auto get_sc = [&](const Digraph &G) {
            if (!G.source_free() || !G.sink_free()) return 1000;
            if (is_4col1) return eval_4col1(G).thm32_all;
            else return eval_5col(G).thm32_all; // all 90!
        };
        int cur = get_sc(D);
        if (cur < bestScore) { bestScore = cur; bestD = D; }
        if (bestScore == 0) return bestD;

        for (int st = 0; st < steps; st++) {
            int u = rng() % n, v = rng() % n;
            if (u == v || D.col[u] == D.col[v]) continue;
            bool had_uv = D.has_arc(u, v), had_vu = D.has_arc(v, u);
            // Mutate pair (u,v)
            int choice = rng() % (allow_digons ? 4 : 3);
            D.del_arc(u, v); D.del_arc(v, u);
            if (choice == 1) D.add_arc(u, v);
            else if (choice == 2) D.add_arc(v, u);
            else if (choice == 3) { D.add_arc(u, v); D.add_arc(v, u); }
            int nxt = get_sc(D);
            double T = 1.5 * pow(0.05, (double)st / steps);
            if (nxt <= cur || uniform_real_distribution<double>(0,1)(rng) < exp((cur - nxt) / T)) {
                cur = nxt;
                if (cur < bestScore) {
                    bestScore = cur;
                    bestD = D;
                    if (bestScore == 0) return bestD;
                }
            } else {
                D.del_arc(u, v); D.del_arc(v, u);
                if (had_uv) D.add_arc(u, v);
                if (had_vu) D.add_arc(v, u);
            }
        }
    }
    return bestD;
}

void print_graph(const Digraph &D, const string &name) {
    cout << "=== " << name << " (n=" << D.n << ", sf=" << D.source_free()
         << ", sinkfree=" << D.sink_free() << ", SC=" << D.is_strongly_connected()
         << ", ori=" << D.is_oriented() << ") ===" << endl;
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
    mt19937 rng(42);
    cout << "=== PHASE 1: Find 0/18 (4-col+1v, n=10) & 0/90 (5-col, n=10) Thm3.2/UpgB base graphs ===" << endl;
    for (bool allow_dig : {false, true}) {
        auto D0 = find_base_thm32_ce(10, true, allow_dig, 40, 2000, rng);
        auto sc0 = eval_4col1(D0);
        cout << "4-col+1v base (dig=" << allow_dig << "): thm32_std=" << sc0.thm32_std
             << "/6, thm32_all=" << sc0.thm32_all << "/18, upgA_all=" << sc0.upgA_all << "/18" << endl;
        if (sc0.thm32_all == 0) {
            print_graph(D0, allow_dig ? "Base10_4col1_dig" : "Base10_4col1_ori");
            auto Ddig = digon_blowup(D0, true, 1);
            auto scD = eval_4col1(Ddig);
            cout << "  -> Digon blowup (n=20, SC=" << Ddig.is_strongly_connected()
                 << "): thm32_all=" << scD.thm32_all << "/18, upgA_std=" << scD.upgA_std
                 << "/6, upgA_all=" << scD.upgA_all << "/18" << endl;
            if (scD.upgA_all == 0) print_graph(Ddig, "CE20_4col1_digon_0of18");

            auto Dc3 = c3_blowup(D0, true);
            auto sc3 = eval_4col1(Dc3);
            cout << "  -> C3 blowup (n=30, ori=" << Dc3.is_oriented() << ", SC=" << Dc3.is_strongly_connected()
                 << "): thm32_all=" << sc3.thm32_all << "/18, upgA_std=" << sc3.upgA_std
                 << "/6, upgA_all=" << sc3.upgA_all << "/18" << endl;
            if (sc3.upgA_all == 0) print_graph(Dc3, "CE30_4col1_ori_0of18");
        }
    }

    for (bool allow_dig : {false, true}) {
        auto D0 = find_base_thm32_ce(10, false, allow_dig, 40, 2000, rng);
        auto sc0 = eval_5col(D0);
        cout << "5-col base (dig=" << allow_dig << "): thm32_30=" << sc0.thm32_std
             << "/30, thm32_90=" << sc0.thm32_all << "/90, upgA_30=" << sc0.upgA_std
             << "/30, upgA_90=" << sc0.upgA_all << "/90" << endl;
        if (sc0.thm32_std == 0) {
            print_graph(D0, allow_dig ? "Base10_5col_dig" : "Base10_5col_ori");
            auto Ddig = digon_blowup(D0, false, 1);
            auto scD = eval_5col(Ddig);
            cout << "  -> Digon blowup (n=20, SC=" << Ddig.is_strongly_connected()
                 << "): thm32_30=" << scD.thm32_std << "/30, upgA_30=" << scD.upgA_std
                 << "/30, upgA_90=" << scD.upgA_all << "/90" << endl;
            if (scD.upgA_all == 0) print_graph(Ddig, "CE20_5col_digon_0of90");

            auto Dc3 = c3_blowup(D0, false);
            auto sc3 = eval_5col(Dc3);
            cout << "  -> C3 blowup (n=30, ori=" << Dc3.is_oriented() << ", SC=" << Dc3.is_strongly_connected()
                 << "): thm32_30=" << sc3.thm32_std << "/30, upgA_30=" << sc3.upgA_std
                 << "/30, upgA_90=" << sc3.upgA_all << "/90" << endl;
            if (sc3.upgA_all == 0) print_graph(Dc3, "CE30_5col_ori_0of90");
        }
    }
    return 0;
}
