#include <bits/stdc++.h>
using namespace std;

using u128 = unsigned __int128;

inline int popcnt128(u128 x) {
    return __builtin_popcountll((uint64_t)x) + __builtin_popcountll((uint64_t)(x >> 64));
}
inline int ctz128(u128 x) {
    uint64_t lo = (uint64_t)x;
    if (lo) return __builtin_ctzll(lo);
    return 64 + __builtin_ctzll((uint64_t)(x >> 64));
}
inline u128 bit128(int i) { return ((u128)1) << i; }
inline u128 all128(int n) { return (n == 128) ? ~((u128)0) : ((((u128)1) << n) - 1); }

struct Digraph {
    int n;
    vector<u128> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= bit128(v);
        in[v] |= bit128(u);
    }
    void rem_arc(int u, int v) {
        out[u] &= ~bit128(v);
        in[v] &= ~bit128(u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1; }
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
    bool is_strong() const {
        if (n <= 1) return true;
        auto reach = [&](const vector<u128>& adj) {
            u128 vis = bit128(0), q = bit128(0);
            while (q) {
                int u = ctz128(q); q &= q - 1;
                u128 nxt = adj[u] & ~vis;
                vis |= nxt; q |= nxt;
            }
            return popcnt128(vis) == n;
        };
        return reach(out) && reach(in);
    }
};

struct Eval {
    int delta;
    int delta_plus;
    int szI, szIev, szNp, szSp, szS0rem, szS0safe, szT;
};

Eval eval_safes0(const Digraph& D, u128 I) {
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
    for (u128 m = I; m; m &= m - 1) {
        if (D.in[ctz128(m)] & gQ) szIev++;
    }
    int szI = popcnt128(I), szNp = popcnt128(Np), szSp = popcnt128(Sp);
    int szS0rem = popcnt128(S0rem), szS0safe = popcnt128(A), szT = popcnt128(T);
    int delta = szI - 2 * szIev - szNp + szSp + szS0rem - szS0safe - szT;

    u128 Np_Sp = 0;
    for (u128 m = Sp; m; m &= m - 1) Np_Sp |= (D.out[ctz128(m)] & Np);
    u128 A2 = S0;
    while (true) {
        u128 S0rem2 = S0 & ~A2;
        u128 ev = fixed_ev | S0rem2;
        u128 Np_Isafe = Np_Sp;
        for (u128 m = I; m; m &= m - 1) {
            int x = ctz128(m);
            if ((D.in[x] & ev) == 0) Np_Isafe |= D.out[x];
        }
        u128 newA = 0;
        for (u128 m = A2; m; m &= m - 1) {
            int s = ctz128(m);
            if (D.in[s] & Np_Isafe) newA |= bit128(s);
        }
        if (newA == A2) break;
        A2 = newA;
    }
    u128 S0rem2 = S0 & ~A2;
    u128 gQ2 = Sp | S0rem2;
    int szIev2 = 0;
    for (u128 m = I; m; m &= m - 1) {
        if (D.in[ctz128(m)] & gQ2) szIev2++;
    }
    int delta_plus = szI - 2 * szIev2 - szNp + szSp + popcnt128(S0rem2) - popcnt128(A2) - szT;
    return {delta, delta_plus, szI, szIev, szNp, szSp, szS0rem, szS0safe, szT};
}

pair<int, u128> best_upto(const Digraph& D, int max_k) {
    int n = D.n;
    vector<u128> adj(n, 0);
    for (int i = 0; i < n; i++) adj[i] = D.out[i] | D.in[i] | bit128(i);
    int best_d = 1000000;
    u128 best_I = 0;
    if (max_k == 1) {
        for (int i = 0; i < n; i++) {
            int d = eval_safes0(D, bit128(i)).delta;
            if (d < best_d) { best_d = d; best_I = bit128(i); }
        }
        return {best_d, best_I};
    }
    if (max_k == 2) {
        for (int i = 0; i < n; i++) {
            int d = eval_safes0(D, bit128(i)).delta;
            if (d < best_d) { best_d = d; best_I = bit128(i); }
            for (int j = i + 1; j < n; j++) {
                if (!((adj[i] >> j) & 1)) {
                    int d2 = eval_safes0(D, bit128(i) | bit128(j)).delta;
                    if (d2 < best_d) { best_d = d2; best_I = bit128(i) | bit128(j); }
                }
            }
        }
        return {best_d, best_I};
    }
    function<void(int, int, u128, u128)> dfs = [&](int start, int depth, u128 I, u128 avail) {
        if (I) {
            int d = eval_safes0(D, I).delta;
            if (d < best_d) { best_d = d; best_I = I; }
        }
        if (max_k > 0 && depth == max_k) return;
        for (u128 m = avail; m; m &= m - 1) {
            int v = ctz128(m);
            if (v < start) continue;
            dfs(v + 1, depth + 1, I | bit128(v), avail & ~adj[v]);
        }
    };
    dfs(0, 0, 0, all128(n));
    return {best_d, best_I};
}

Digraph make_Paley_leaves(int p, int m, int shift) {
    int n = p * (m + 1);
    Digraph D(n);
    set<int> qr;
    for (int x = 1; x < p; x++) qr.insert((x * x) % p);
    for (int i = 0; i < p; i++) {
        for (int d : qr) D.add_arc(i, (i + d) % p);
        for (int j = 0; j < m; j++) {
            int v = p + i * m + j;
            D.add_arc(i, v);
            D.add_arc(v, (i + shift) % p);
        }
    }
    return D;
}

Digraph make_P7_leaf_drain(int m, int mode) {
    int n = 7 * (m + 1);
    Digraph D(n);
    int qr[3] = {1, 2, 4};
    for (int i = 0; i < 7; i++) {
        for (int d : qr) D.add_arc(i, (i + d) % 7);
        for (int j = 0; j < m; j++) {
            int v = 7 + i * m + j;
            D.add_arc(i, v);
        }
    }
    if (mode == 1) {
        for (int j = 0; j < m; j++) {
            for (int i = 0; i < 7; i++)
                for (int d : qr)
                    D.add_arc(7 + i * m + j, 7 + ((i + d) % 7) * m + j);
        }
    } else if (mode == 2) {
        for (int j = 0; j < m; j++)
            for (int i = 0; i < 7; i++)
                D.add_arc(7 + i * m + j, 7 + ((i + 1) % 7) * m + j);
    } else if (mode == 3) {
        int L = 7 * m;
        int half = L / 2;
        for (int a = 0; a < L; a++)
            for (int d = 1; d <= half; d++)
                D.add_arc(7 + a, 7 + (a + d) % L);
    }
    return D;
}

void test_5col_color_classes() {
    cout << "\n=== 3. 5-COLORABLE COLOR-CLASS SAFE-S0-DROP ===\n";
    for (bool sf : {true, false}) {
        Digraph D(16);
        for (int i = 0; i < 4; i++) {
            for (int j = 0; j < 4; j++) if (i != j) D.add_arc(i, j);
            for (int t = 0; t < 3; t++) {
                int v = 4 + i * 3 + t;
                D.add_arc(i, v);
                if (sf) for (int u = 0; u < 4; u++) if (u != i) D.add_arc(v, u);
            }
        }
        u128 C[5] = {bit128(0), bit128(1), bit128(2), bit128(3), 0};
        for (int v = 4; v < 16; v++) C[4] |= bit128(v);
        cout << "K4<->+12 leaves (sf=" << sf << "): color-class deltas =";
        for (int c = 0; c < 5; c++) cout << " " << eval_safes0(D, C[c]).delta;
        cout << " (thr=1)\n";
    }

    mt19937 rng(42);
    for (bool sf : {true, false}) {
        for (bool ori : {true, false}) {
            vector<vector<int>> shapes = {{1,1,1,1,8}, {1,1,1,1,12}, {2,2,2,2,8}, {1,2,2,3,7}, {3,3,3,3,3}};
            int ce_cnt = 0, best_overall = -999;
            for (auto& sh : shapes) {
                int n = 0;
                vector<int> col;
                u128 C[5] = {0,0,0,0,0};
                for (int c = 0; c < 5; c++) {
                    for (int t = 0; t < sh[c]; t++) {
                        C[c] |= bit128(n);
                        col.push_back(c);
                        n++;
                    }
                }
                int thr = (n % 2 == 0) ? 1 : 0;
                for (int r = 0; r < 10; r++) {
                    Digraph D(n);
                    for (int u = 0; u < n; u++) {
                        for (int v = 0; v < n; v++) {
                            if (col[u] == col[v]) continue;
                            if (ori && u > v) continue;
                            if (ori) {
                                int roll = rng() % 3;
                                if (roll == 0) D.add_arc(u, v);
                                else if (roll == 1) D.add_arc(v, u);
                            } else {
                                if (rng() % 3 == 0) D.add_arc(u, v);
                            }
                        }
                    }
                    for (int u = 0; u < n; u++) {
                        if (D.in[u] == 0) {
                            int v = rng() % n;
                            while (col[v] == col[u]) v = rng() % n;
                            if (ori) D.rem_arc(u, v);
                            D.add_arc(v, u);
                        }
                        if (sf && D.out[u] == 0) {
                            int v = rng() % n;
                            while (col[v] == col[u]) v = rng() % n;
                            if (ori) D.rem_arc(v, u);
                            D.add_arc(u, v);
                        }
                    }
                    if (!D.source_free() || (sf && !D.sink_free())) continue;
                    auto score = [&](const Digraph& G) {
                        int mn = 1000000;
                        for (int c = 0; c < 5; c++) mn = min(mn, eval_safes0(G, C[c]).delta);
                        return mn;
                    };
                    int cur = score(D);
                    int best_r = cur;
                    for (int step = 0; step < 3000; step++) {
                        int u = rng() % n, v = rng() % n;
                        if (col[u] == col[v]) continue;
                        Digraph G = D;
                        if (ori) {
                            if (G.has_arc(u, v)) { G.rem_arc(u, v); if (rng() % 2) G.add_arc(v, u); }
                            else if (G.has_arc(v, u)) { G.rem_arc(v, u); if (rng() % 2) G.add_arc(u, v); }
                            else G.add_arc(u, v);
                        } else {
                            if (G.has_arc(u, v)) G.rem_arc(u, v);
                            else G.add_arc(u, v);
                        }
                        if (!G.source_free() || (sf && !G.sink_free())) continue;
                        int sc = score(G);
                        double T = 1.5 * pow(0.05, (double)step / 3000.0);
                        if (sc >= cur || uniform_real_distribution<>(0,1)(rng) < exp((sc - cur) / T)) {
                            D = move(G); cur = sc;
                            if (cur > best_r) best_r = cur;
                            if (cur > thr) break;
                        }
                    }
                    if (best_r > best_overall) best_overall = best_r;
                    if (best_r > thr) {
                        ce_cnt++;
                        cout << "  FOUND 5-COL COLOR-CLASS CE! sf=" << sf << " ori=" << ori
                             << " n=" << n << " thr=" << thr << " min_C_delta=" << best_r << "\n";
                        break;
                    }
                }
            }
            cout << "5-col SA (sf=" << sf << ", ori=" << ori << "): best min_c delta=" << best_overall
                 << " CEs=" << ce_cnt << "\n";
        }
    }
}

void test_sinkfree_all_is_sa() {
    cout << "\n=== 4. SINK-FREE UNRESTRICTED ALL-IS ADVERSARIAL SA ===\n";
    mt19937 rng(12345);
    for (bool ori : {true, false}) {
        cout << "-- Mode: sink-free, ori=" << ori << " --\n";
        for (int n : {8, 9, 10, 11, 12, 13, 14, 15, 16}) {
            int thr = (n % 2 == 0) ? 1 : 0;
            int best_n = -999;
            int restarts = (n <= 13) ? 15 : 8;
            int steps = (n <= 13) ? 2500 : 1200;
            for (int r = 0; r < restarts; r++) {
                Digraph D(n);
                for (int i = 0; i < n; i++) D.add_arc(i, (i + 1) % n);
                for (int i = 0; i < n; i++) {
                    for (int j = 0; j < n; j++) {
                        if (i == j) continue;
                        if (ori && (D.has_arc(i, j) || D.has_arc(j, i))) continue;
                        if (rng() % 4 == 0) D.add_arc(i, j);
                    }
                }
                int cur = best_upto(D, 0).first;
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
                    int sc = best_upto(G, 0).first;
                    double T = 1.2 * pow(0.05, (double)step / steps);
                    if (sc >= cur || uniform_real_distribution<>(0, 1)(rng) < exp((sc - cur) / T)) {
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
    cout << "=== 1. SINK-FREE ORIENTED SC: P_11 + m LEAVES/HUB (|I| <= 2, 3) ===\n";
    for (int m : {2, 3, 4, 5, 6}) {
        auto D = make_Paley_leaves(11, m, 2);
        int thr = (D.n % 2 == 0) ? 1 : 0;
        auto [d1, I1] = best_upto(D, 1);
        auto [d2, I2] = best_upto(D, 2);
        int d3 = (D.n <= 44) ? best_upto(D, 3).first : -999;
        u128 I11 = 0;
        for (int i = 0; i < 11; i++) I11 |= bit128(11 + i * m);
        int d11 = eval_safes0(D, I11).delta;
        cout << "P11 + " << m << " leaves: n=" << D.n << " thr=" << thr
             << " ori=" << D.is_oriented() << " skf=" << D.sink_free() << " SC=" << D.is_strong()
             << " | d1=" << d1 << " d2=" << d2;
        if (d3 != -999) cout << " d3=" << d3;
        cout << " d(11-leaves)=" << d11
             << (d2 > thr ? "  *** REFUTES |I|<=2 SINK-FREE!! ***" : "") << "\n";
    }

    cout << "\n=== 2. P_7 + m LEAVES WITH SINK-FREE LEAF DRAINS ===\n";
    for (int mode : {1, 2, 3}) {
        int m = (mode == 3) ? 3 : 2;
        auto D = make_P7_leaf_drain(m, mode);
        int thr = (D.n % 2 == 0) ? 1 : 0;
        auto [d1, I1] = best_upto(D, 1);
        auto [d2, I2] = best_upto(D, 2);
        cout << "P7_drain(mode=" << mode << ", m=" << m << ") n=" << D.n << " thr=" << thr
             << " ori=" << D.is_oriented() << " skf=" << D.sink_free()
             << " | d1=" << d1 << " d2=" << d2 << "\n";
    }

    test_5col_color_classes();
    test_sinkfree_all_is_sa();
    return 0;
}
