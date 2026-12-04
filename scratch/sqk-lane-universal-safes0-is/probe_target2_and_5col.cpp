#include <bits/stdc++.h>
using namespace std;

using u128 = unsigned __int128;
inline int popcnt128(u128 x) { return __builtin_popcountll((uint64_t)x) + __builtin_popcountll((uint64_t)(x >> 64)); }
inline int ctz128(u128 x) { uint64_t lo = (uint64_t)x; return lo ? __builtin_ctzll(lo) : 64 + __builtin_ctzll((uint64_t)(x >> 64)); }
inline u128 bit128(int i) { return ((u128)1) << i; }
inline u128 all128(int n) { return (n == 128) ? ~((u128)0) : ((((u128)1) << n) - 1); }

struct Digraph {
    int n;
    vector<u128> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= bit128(v); in[v] |= bit128(u); } }
    void rem_arc(int u, int v) { out[u] &= ~bit128(v); in[v] &= ~bit128(u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1; }
    bool source_free() const { for (int i = 0; i < n; i++) if (!in[i]) return false; return true; }
    bool sink_free() const { for (int i = 0; i < n; i++) if (!out[i]) return false; return true; }
    bool is_oriented() const { for (int i = 0; i < n; i++) if (out[i] & in[i]) return false; return true; }
};

int eval_delta(const Digraph& D, u128 I) {
    int n = D.n;
    u128 all = all128(n);
    u128 Np = 0;
    for (u128 m = I; m; m &= m - 1) Np |= D.out[ctz128(m)];
    u128 R = all & ~(I | Np);
    u128 S = 0;
    for (u128 m = R; m; m &= m - 1) {
        int v = ctz128(m);
        if ((D.in[v] & R) == 0) S |= bit128(v);
    }
    u128 S0 = 0, Sp = 0, T = 0;
    for (u128 m = S; m; m &= m - 1) {
        int s = ctz128(m);
        u128 outR = D.out[s] & R;
        if (outR == 0) S0 |= bit128(s);
        else { Sp |= bit128(s); T |= outR; }
    }
    u128 Yp = R & ~(S | T);
    u128 fixed_ev = Sp | Yp;
    u128 A = S0;
    while (true) {
        u128 S0rem = S0 & ~A;
        u128 ev = fixed_ev | S0rem;
        u128 Np_Isafe = 0;
        for (u128 m = I; m; m &= m - 1) {
            int x = ctz128(m);
            if ((D.in[x] & ev) == 0) Np_Isafe |= D.out[x];
        }
        u128 newA = 0;
        for (u128 m = A; m; m &= m - 1) {
            int s = ctz128(m);
            if (D.in[s] & Np_Isafe) newA |= bit128(s);
        }
        if (newA == A) break;
        A = newA;
    }
    u128 S0rem = S0 & ~A;
    u128 gQ = Sp | S0rem;
    int szIev = 0;
    for (u128 m = I; m; m &= m - 1) if (D.in[ctz128(m)] & gQ) szIev++;
    return popcnt128(I) - 2 * szIev - popcnt128(Np) + popcnt128(Sp) + popcnt128(S0rem) - popcnt128(A) - popcnt128(T);
}

pair<int, u128> best_all_is(const Digraph& D) {
    int n = D.n;
    vector<u128> adj(n, 0);
    for (int i = 0; i < n; i++) adj[i] = D.out[i] | D.in[i] | bit128(i);
    int best_d = 1000000; u128 best_I = 0;
    function<void(int, u128, u128)> dfs = [&](int start, u128 I, u128 avail) {
        if (I) {
            int d = eval_delta(D, I);
            if (d < best_d) { best_d = d; best_I = I; }
        }
        for (u128 m = avail; m; m &= m - 1) {
            int v = ctz128(m);
            if (v < start) continue;
            dfs(v + 1, I | bit128(v), avail & ~adj[v]);
        }
    };
    dfs(0, 0, all128(n));
    return {best_d, best_I};
}

// 1. Test C_5[K_2<->] + m sinks/v (5-colorable!)
void test_C5_K2_sinks() {
    cout << "=== 1. 5-COLORABLE C_5[K_2<->] + m SINKS/V ===\n";
    // 5 blocks of K_2<->: vertices 0..9. 5-coloring:
    // block 0: {0:c0, 1:c1}, block 1: {2:c2, 3:c3}, block 2: {4:c4, 5:c0}, block 3: {6:c1, 7:c2}, block 4: {8:c3, 9:c4}
    int hcol[10] = {0,1, 2,3, 4,0, 1,2, 3,4};
    for (int m : {1, 2, 3}) {
        int n = 10 * (m + 1);
        Digraph D(n);
        for (int b = 0; b < 5; b++) {
            D.add_arc(2*b, 2*b+1); D.add_arc(2*b+1, 2*b);
            int nb = (b + 1) % 5;
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < 2; j++)
                    D.add_arc(2*b+i, 2*nb+j);
        }
        u128 C[5] = {0,0,0,0,0};
        for (int i = 0; i < 10; i++) C[hcol[i]] |= bit128(i);
        for (int i = 0; i < 10; i++) {
            for (int t = 0; t < m; t++) {
                int v = 10 + i * m + t;
                D.add_arc(i, v);
                // assign sink v a color != hcol[i]
                C[(hcol[i] + 1) % 5] |= bit128(v);
            }
        }
        int thr = (n % 2 == 0) ? 1 : 0;
        cout << "C5[K2<->] + " << m << " sinks/v (n=" << n << ", thr=" << thr << "): C_i deltas =";
        int mn = 999;
        for (int c = 0; c < 5; c++) {
            int d = eval_delta(D, C[c]);
            cout << " " << d;
            mn = min(mn, d);
        }
        // Also check singletons!
        int d1 = 999;
        for (int i = 0; i < n; i++) d1 = min(d1, eval_delta(D, bit128(i)));
        cout << " | min_C=" << mn << " d1=" << d1 << (mn > thr ? " *** 5-COL COLOR-CLASS CE!! ***" : "") << "\n";
    }
}

// 2. Test smaller C_3[K_2<->] + sinks counts!
void test_smaller_sink_ce() {
    cout << "\n=== 2. SMALLER DIGON SINK-BEARING ALL-IS CEs (C_3[K_2<->] + sinks) ===\n";
    vector<vector<int>> configs = {
        {2,2,2,2,2,2}, {2,2,2,2,2,1}, {2,2,2,2,1,1}, {2,2,2,1,2,1},
        {2,1,2,1,2,1}, {2,2,1,2,1,1}, {2,1,2,1,1,1}
    };
    for (auto& cnt : configs) {
        int n = 6; for (int c : cnt) n += c;
        Digraph D(n);
        for (int b = 0; b < 3; b++) {
            D.add_arc(2*b, 2*b+1); D.add_arc(2*b+1, 2*b);
            int nb = (b + 1) % 3;
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < 2; j++)
                    D.add_arc(2*b+i, 2*nb+j);
        }
        int cur = 6;
        for (int i = 0; i < 6; i++) for (int t = 0; t < cnt[i]; t++) D.add_arc(i, cur++);
        int thr = (n % 2 == 0) ? 1 : 0;
        auto [bd, bI] = best_all_is(D);
        cout << "C3[K2<->]+(";
        for (int i = 0; i < 6; i++) cout << cnt[i] << (i<5?",":"");
        cout << ") n=" << n << " thr=" << thr << " best_ALL_IS=" << bd
             << " (|I|=" << popcnt128(bI) << ")" << (bd > thr ? " *** REFUTED ALL IS!! ***" : "") << "\n";
    }
}

// 3. Test Target 2: Pair-Averaging & Greedy Augmentation on benchmarks + random digraphs
void test_averaging_and_greedy() {
    cout << "\n=== 3. TARGET 2: PAIR-AVERAGING & GREEDY AUGMENTATION ===\n";
    auto analyze = [&](const string& name, const Digraph& D) {
        int n = D.n;
        int thr = (n % 2 == 0) ? 1 : 0;
        // Singletons
        int sum1 = 0, min1 = 999, pass1 = 0;
        for (int i = 0; i < n; i++) {
            int d = eval_delta(D, bit128(i));
            sum1 += d; min1 = min(min1, d);
            if (d <= thr) pass1++;
        }
        // Pairs I_2
        long long sum2 = 0, cnt2 = 0;
        int min2 = 999, pass2 = 0;
        for (int i = 0; i < n; i++) {
            for (int j = i + 1; j < n; j++) {
                if (D.has_arc(i, j) || D.has_arc(j, i)) continue;
                int d = eval_delta(D, bit128(i) | bit128(j));
                sum2 += d; cnt2++; min2 = min(min2, d);
                if (d <= thr) pass2++;
            }
        }
        // Greedy augmentation from best singleton r (or every failing r):
        // add x in S(r) \ N^-(r)
        int best_greedy_Sr = 999, best_greedy_all = 999;
        for (int r = 0; r < n; r++) {
            u128 all = all128(n);
            u128 R = all & ~(bit128(r) | D.out[r]);
            u128 Sr = 0;
            for (u128 m = R; m; m &= m - 1) {
                int v = ctz128(m);
                if ((D.in[v] & R) == 0) Sr |= bit128(v);
            }
            u128 cand = Sr & ~D.in[r];
            for (u128 m = cand; m; m &= m - 1) {
                int x = ctz128(m);
                best_greedy_Sr = min(best_greedy_Sr, eval_delta(D, bit128(r) | bit128(x)));
            }
            u128 nonadj = all & ~(bit128(r) | D.out[r] | D.in[r]);
            for (u128 m = nonadj; m; m &= m - 1) {
                int x = ctz128(m);
                best_greedy_all = min(best_greedy_all, eval_delta(D, bit128(r) | bit128(x)));
            }
        }
        cout << left << setw(22) << name << " n=" << setw(2) << n << " thr=" << thr
             << " | avg1=" << fixed << setprecision(2) << (double)sum1 / n
             << " min1=" << setw(3) << min1
             << " | |I2|=" << setw(4) << cnt2
             << " avg2=" << (cnt2 ? (double)sum2 / cnt2 : 99.0)
             << " min2=" << setw(3) << min2
             << " | greedy(Sr\\N-)=" << setw(3) << best_greedy_Sr << "\n";
    };

    // D_15
    {
        Digraph D(15);
        for (int x = 0; x < 5; x++) {
            D.add_arc(x, (x+1)%5); D.add_arc(x, (x+2)%5);
            for (int j = 0; j < 2; j++) {
                int v = 5 + 2*x + j; D.add_arc(x, v); D.add_arc(v, (x+3)%5);
            }
        }
        analyze("D_15", D);
    }
    // O(T_5, m)
    for (int m : {4, 5, 7}) {
        int H = 5; Digraph D(H * (m + 1));
        for (int i = 0; i < H; i++) {
            D.add_arc(i, (i+1)%H); D.add_arc(i, (i+2)%H);
            for (int j = 0; j < m; j++) {
                int v = H + i*m + j; D.add_arc(i, v);
                for (int t = 0; t < H; t++) if (t != i) D.add_arc(v, t);
            }
        }
        analyze("O(T_5," + to_string(m) + ")", D);
    }
    // P_11 + m leaves
    for (int m : {2, 4, 5}) {
        int p = 11; Digraph D(p * (m + 1));
        int qr[5] = {1,3,4,5,9};
        for (int i = 0; i < p; i++) {
            for (int d : qr) D.add_arc(i, (i+d)%p);
            for (int j = 0; j < m; j++) {
                int v = p + i*m + j; D.add_arc(i, v); D.add_arc(v, (i+2)%p);
            }
        }
        analyze("P_11+" + to_string(m) + "leaves", D);
    }
    // P_7^+
    {
        Digraph D(14); int qr[3] = {1,2,4};
        for (int i = 0; i < 7; i++) { for (int d : qr) D.add_arc(i, (i+d)%7); D.add_arc(i, 7+i); }
        analyze("P_7^+", D);
    }
}

// 4. Dense-seeded SA for sink-free ALL-IS (trying to push best_min_ALL_IS as high as possible!)
void test_dense_sinkfree_sa() {
    cout << "\n=== 4. DENSE-SEEDED SINK-FREE ALL-IS SA (n=9..15) ===\n";
    mt19937 rng(777);
    for (bool ori : {true, false}) {
        cout << "-- ori=" << ori << " --\n";
        for (int n : {9, 10, 11, 12, 13, 14, 15}) {
            int thr = (n % 2 == 0) ? 1 : 0;
            int best_n = -999;
            for (int r = 0; r < 12; r++) {
                Digraph D(n);
                // Start from a tournament (or dense graph) so alpha is small!
                for (int i = 0; i < n; i++) {
                    for (int j = i + 1; j < n; j++) {
                        if (ori) {
                            int roll = rng() % 5;
                            if (roll < 2) D.add_arc(i, j);
                            else if (roll < 4) D.add_arc(j, i);
                        } else {
                            if (rng() % 2) D.add_arc(i, j);
                            if (rng() % 2) D.add_arc(j, i);
                        }
                    }
                }
                for (int i = 0; i < n; i++) {
                    if (!D.in[i]) { int j = (i+1)%n; if (ori) D.rem_arc(i,j); D.add_arc(j,i); }
                    if (!D.out[i]) { int j = (i+2)%n; if (ori) D.rem_arc(j,i); D.add_arc(i,j); }
                }
                if (!D.source_free() || !D.sink_free()) continue;
                int cur = best_all_is(D).first;
                if (cur > best_n) best_n = cur;
                int steps = (n <= 13) ? 2000 : 800;
                for (int step = 0; step < steps; step++) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    Digraph G = D;
                    if (ori) {
                        if (G.has_arc(u, v)) { G.rem_arc(u, v); if (rng() % 2) G.add_arc(v, u); }
                        else if (G.has_arc(v, u)) { G.rem_arc(v, u); if (rng() % 2) G.add_arc(u, v); }
                        else G.add_arc(u, v);
                    } else {
                        if (G.has_arc(u, v)) G.rem_arc(u, v);
                        else G.add_arc(u, v);
                    }
                    if (!G.source_free() || !G.sink_free()) continue;
                    int sc = best_all_is(G).first;
                    double T = 1.0 * pow(0.05, (double)step / steps);
                    if (sc >= cur || uniform_real_distribution<>(0,1)(rng) < exp((sc - cur) / T)) {
                        D = move(G); cur = sc;
                        if (cur > best_n) best_n = cur;
                    }
                }
            }
            cout << "  n=" << setw(2) << n << " thr=" << thr << " best_min_ALL_IS=" << best_n
                 << (best_n > thr ? " *** REFUTED ***" : "") << "\n";
        }
    }
}

int main() {
    test_C5_K2_sinks();
    test_smaller_sink_ce();
    test_averaging_and_greedy();
    test_dense_sinkfree_sa();
    return 0;
}
