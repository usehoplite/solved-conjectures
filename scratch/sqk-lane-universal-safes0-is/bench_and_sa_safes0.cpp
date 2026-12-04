#include <bits/stdc++.h>
using namespace std;

using Mask = uint64_t;

struct Digraph {
    int n;
    vector<Mask> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    void rem_arc(int u, int v) {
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
};

struct EvalRes {
    int delta;
    int delta_plus;
    int bound;
    int szI, szNp, szSp, szS0rem, szS0safe, szT, szIev;
};

EvalRes eval_is_safes0(const Digraph& D, Mask I) {
    int n = D.n;
    Mask all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    Mask Np = 0;
    for (Mask m = I; m; m &= m - 1) {
        int u = __builtin_ctzll(m);
        Np |= D.out[u];
    }
    Mask R = all & ~(I | Np);
    Mask S = 0;
    for (Mask m = R; m; m &= m - 1) {
        int v = __builtin_ctzll(m);
        if ((D.in[v] & R) == 0) S |= (1ULL << v);
    }
    Mask S0 = 0, Sp = 0, T = 0;
    for (Mask m = S; m; m &= m - 1) {
        int s = __builtin_ctzll(m);
        Mask outR = D.out[s] & R;
        if (outR == 0) S0 |= (1ULL << s);
        else {
            Sp |= (1ULL << s);
            T |= outR;
        }
    }
    Mask Yp = R & ~(S | T);

    Mask fixed_evictors = Sp | Yp;
    Mask A = S0;
    while (true) {
        Mask S0rem = S0 & ~A;
        Mask evictors = fixed_evictors | S0rem;
        Mask Np_Isafe = 0;
        for (Mask m = I; m; m &= m - 1) {
            int x = __builtin_ctzll(m);
            if ((D.in[x] & evictors) == 0) {
                Np_Isafe |= D.out[x];
            }
        }
        Mask newA = 0;
        for (Mask m = A; m; m &= m - 1) {
            int s = __builtin_ctzll(m);
            if (D.in[s] & Np_Isafe) newA |= (1ULL << s);
        }
        if (newA == A) break;
        A = newA;
    }
    Mask S0safe = A;
    Mask S0rem = S0 & ~S0safe;
    Mask guaranteed_Q = Sp | S0rem;
    int szIev = 0;
    for (Mask m = I; m; m &= m - 1) {
        int x = __builtin_ctzll(m);
        if (D.in[x] & guaranteed_Q) szIev++;
    }
    int szI = __builtin_popcountll(I);
    int szNp = __builtin_popcountll(Np);
    int szSp = __builtin_popcountll(Sp);
    int szS0rem = __builtin_popcountll(S0rem);
    int szS0safe = __builtin_popcountll(S0safe);
    int szT = __builtin_popcountll(T);
    int delta = szI - 2 * szIev - szNp + szSp + szS0rem - szS0safe - szT;

    Mask Np_Sp = 0;
    for (Mask m = Sp; m; m &= m - 1) {
        int w = __builtin_ctzll(m);
        Np_Sp |= (D.out[w] & Np);
    }
    Mask A2 = S0;
    while (true) {
        Mask S0rem2 = S0 & ~A2;
        Mask evictors = fixed_evictors | S0rem2;
        Mask Np_Isafe = Np_Sp;
        for (Mask m = I; m; m &= m - 1) {
            int x = __builtin_ctzll(m);
            if ((D.in[x] & evictors) == 0) Np_Isafe |= D.out[x];
        }
        Mask newA = 0;
        for (Mask m = A2; m; m &= m - 1) {
            int s = __builtin_ctzll(m);
            if (D.in[s] & Np_Isafe) newA |= (1ULL << s);
        }
        if (newA == A2) break;
        A2 = newA;
    }
    Mask S0rem2 = S0 & ~A2;
    Mask gQ2 = Sp | S0rem2;
    int szIev2 = 0;
    for (Mask m = I; m; m &= m - 1) {
        int x = __builtin_ctzll(m);
        if (D.in[x] & gQ2) szIev2++;
    }
    int delta_plus = szI - 2 * szIev2 - szNp + szSp + __builtin_popcountll(S0rem2) - __builtin_popcountll(A2) - szT;

    int bound = (n + delta) >= 0 ? (n + delta) / 2 : -((-(n + delta) + 1) / 2);
    return {delta, delta_plus, bound, szI, szNp, szSp, szS0rem, szS0safe, szT, szIev};
}

struct BestRes {
    int best_delta;
    int best_delta_plus;
    Mask best_I;
    int count_pass;
    int count_total;
};

BestRes best_is_upto(const Digraph& D, int max_k) {
    int n = D.n;
    int thresh = (n % 2 == 0) ? 1 : 0;
    BestRes res{1000000, 1000000, 0, 0, 0};

    vector<Mask> adj(n, 0);
    for (int i = 0; i < n; i++) adj[i] = D.out[i] | D.in[i] | (1ULL << i);

    auto consider = [&](Mask I) {
        auto ev = eval_is_safes0(D, I);
        res.count_total++;
        if (ev.delta <= thresh) res.count_pass++;
        if (ev.delta < res.best_delta) {
            res.best_delta = ev.delta;
            res.best_I = I;
        }
        if (ev.delta_plus < res.best_delta_plus) {
            res.best_delta_plus = ev.delta_plus;
        }
    };

    if (max_k == 1) {
        for (int i = 0; i < n; i++) consider(1ULL << i);
        return res;
    }
    if (max_k == 2) {
        for (int i = 0; i < n; i++) {
            consider(1ULL << i);
            for (int j = i + 1; j < n; j++) {
                if (!((adj[i] >> j) & 1ULL)) consider((1ULL << i) | (1ULL << j));
            }
        }
        return res;
    }
    function<void(int, int, Mask, Mask)> dfs = [&](int start, int depth, Mask I, Mask avail) {
        if (I) consider(I);
        if (max_k > 0 && depth == max_k) return;
        Mask m = avail;
        while (m) {
            int v = __builtin_ctzll(m);
            m &= m - 1;
            if (v < start) continue;
            dfs(v + 1, depth + 1, I | (1ULL << v), avail & ~adj[v]);
        }
    };
    Mask all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    dfs(0, 0, 0, all);
    return res;
}

Digraph make_D15() {
    Digraph D(15);
    for (int x = 0; x < 5; x++) {
        D.add_arc(x, (x + 1) % 5);
        D.add_arc(x, (x + 2) % 5);
        for (int j = 0; j < 2; j++) {
            int v = 5 + 2 * x + j;
            D.add_arc(x, v);
            D.add_arc(v, (x + 3) % 5);
        }
    }
    return D;
}

Digraph make_O_Tk_m(int k, int m) {
    int H = 2 * k + 1;
    Digraph D(H * (m + 1));
    for (int i = 0; i < H; i++) {
        for (int d = 1; d <= k; d++) D.add_arc(i, (i + d) % H);
        for (int j = 0; j < m; j++) {
            int v = H + i * m + j;
            D.add_arc(i, v);
            for (int t = 0; t < H; t++) if (t != i) D.add_arc(v, t);
        }
    }
    return D;
}

Digraph make_T_sinks(int H, int m) {
    int k = (H - 1) / 2;
    Digraph D(H * (m + 1));
    for (int i = 0; i < H; i++) {
        for (int d = 1; d <= k; d++) D.add_arc(i, (i + d) % H);
        for (int j = 0; j < m; j++) {
            int v = H + i * m + j;
            D.add_arc(i, v);
        }
    }
    return D;
}

Digraph make_K4_leaves(int m, bool sink_free) {
    Digraph D(4 * (m + 1));
    for (int i = 0; i < 4; i++) {
        for (int j = 0; j < 4; j++) if (i != j) D.add_arc(i, j);
        for (int t = 0; t < m; t++) {
            int v = 4 + i * m + t;
            D.add_arc(i, v);
            if (sink_free) {
                for (int u = 0; u < 4; u++) if (u != i) D.add_arc(v, u);
            }
        }
    }
    return D;
}

Digraph make_P7_plus() {
    Digraph D(14);
    int qr[3] = {1, 2, 4};
    for (int i = 0; i < 7; i++) {
        for (int d : qr) D.add_arc(i, (i + d) % 7);
        D.add_arc(i, 7 + i);
    }
    return D;
}

Digraph make_D15_blowup(int m) {
    Digraph D(5 * (m + 1));
    for (int x = 0; x < 5; x++) {
        D.add_arc(x, (x + 1) % 5);
        D.add_arc(x, (x + 2) % 5);
        for (int j = 0; j < m; j++) {
            int v = 5 + m * x + j;
            D.add_arc(x, v);
            D.add_arc(v, (x + 3) % 5);
        }
    }
    return D;
}

void report_bench(const string& name, const Digraph& D, bool do_all = false) {
    int n = D.n;
    int thresh = (n % 2 == 0) ? 1 : 0;
    auto r1 = best_is_upto(D, 1);
    auto r2 = best_is_upto(D, 2);
    auto r3 = (n <= 45) ? best_is_upto(D, 3) : BestRes{999, 999, 0, 0, 0};
    cout << left << setw(24) << name
         << " n=" << setw(2) << n
         << " thr=" << thresh
         << " | d1=" << setw(3) << r1.best_delta
         << " d2=" << setw(3) << r2.best_delta
         << " d3=" << setw(3) << r3.best_delta;
    if (do_all) {
        auto ra = best_is_upto(D, 0);
        cout << " dALL=" << setw(3) << ra.best_delta
             << " (dALL+=" << ra.best_delta_plus << ", |I|=" << __builtin_popcountll(ra.best_I) << ")";
    }
    cout << " | pass2=" << (r2.best_delta <= thresh ? "YES" : "NO ")
         << " pass3=" << (r3.best_delta <= thresh ? "YES" : "NO ")
         << "\n";
}

struct SAResult {
    int best_min_delta;
    Digraph best_D;
};

SAResult run_sa(int n, bool oriented, bool sink_free, int max_k, int restarts, int steps, uint64_t seed) {
    mt19937_64 rng(seed);
    int thresh = (n % 2 == 0) ? 1 : 0;
    int global_best = -1000000;
    Digraph global_D(n);

    for (int r = 0; r < restarts; r++) {
        Digraph D(n);
        vector<int> perm(n);
        iota(perm.begin(), perm.end(), 0);
        shuffle(perm.begin(), perm.end(), rng);
        for (int i = 0; i < n; i++) D.add_arc(perm[i], perm[(i + 1) % n]);
        double p = uniform_real_distribution<double>(0.05, 0.45)(rng);
        for (int u = 0; u < n; u++) {
            for (int v = 0; v < n; v++) {
                if (u == v || D.has_arc(u, v)) continue;
                if (oriented && D.has_arc(v, u)) continue;
                if (uniform_real_distribution<double>(0.0, 1.0)(rng) < p) D.add_arc(u, v);
            }
        }
        if (!sink_free && (r % 2 == 1)) {
            int nsinks = uniform_int_distribution<int>(1, max(1, n / 2))(rng);
            for (int i = 0; i < nsinks; i++) {
                int s = perm[i];
                for (int v = 0; v < n; v++) {
                    if (D.has_arc(s, v) && __builtin_popcountll(D.in[v]) > 1) D.rem_arc(s, v);
                }
            }
        }

        auto score_fn = [&](const Digraph& G) -> pair<int, long long> {
            int best_d = 1000000;
            int cnt_min = 0;
            long long sum_low = 0;
            vector<Mask> adj(n, 0);
            for (int i = 0; i < n; i++) adj[i] = G.out[i] | G.in[i] | (1ULL << i);

            auto upd = [&](Mask I) {
                int d = eval_is_safes0(G, I).delta;
                if (d < best_d) { best_d = d; cnt_min = 1; }
                else if (d == best_d) cnt_min++;
                if (d <= thresh) {
                    sum_low += (thresh + 1 - d);
                }
            };

            if (max_k == 2) {
                for (int i = 0; i < n; i++) {
                    upd(1ULL << i);
                    for (int j = i + 1; j < n; j++) {
                        if (!((adj[i] >> j) & 1ULL)) upd((1ULL << i) | (1ULL << j));
                    }
                }
            } else {
                for (int i = 0; i < n; i++) {
                    upd(1ULL << i);
                    for (int j = i + 1; j < n; j++) {
                        if ((adj[i] >> j) & 1ULL) continue;
                        upd((1ULL << i) | (1ULL << j));
                        Mask rem = (~(adj[i] | adj[j])) & (((1ULL << n) - 1ULL) ^ ((1ULL << (j + 1)) - 1ULL));
                        for (Mask m = rem; m; m &= m - 1) {
                            int k = __builtin_ctzll(m);
                            upd((1ULL << i) | (1ULL << j) | (1ULL << k));
                        }
                    }
                }
            }
            long long smooth = (long long)best_d * 1000000LL - (long long)sum_low * 100LL - cnt_min;
            return {best_d, smooth};
        };

        auto [cur_d, cur_s] = score_fn(D);
        if (cur_d > global_best) { global_best = cur_d; global_D = D; }
        if (cur_d > thresh) return {global_best, global_D};

        double T0 = 200000.0, T1 = 50.0;
        for (int st = 0; st < steps; st++) {
            double temp = T0 * pow(T1 / T0, (double)st / steps);
            int u = rng() % n;
            int v = rng() % (n - 1);
            if (v >= u) v++;

            bool had_uv = D.has_arc(u, v);
            bool had_vu = D.has_arc(v, u);
            int mut_type = 0;
            if (had_uv) {
                if (oriented && (rng() % 3 == 0)) {
                    if (__builtin_popcountll(D.in[v]) <= 1) continue;
                    if (sink_free && __builtin_popcountll(D.out[u]) <= 1) continue;
                    D.rem_arc(u, v);
                    D.add_arc(v, u);
                    mut_type = 1;
                } else {
                    if (__builtin_popcountll(D.in[v]) <= 1) continue;
                    if (sink_free && __builtin_popcountll(D.out[u]) <= 1) continue;
                    D.rem_arc(u, v);
                    mut_type = 0;
                }
            } else {
                if (oriented && had_vu) {
                    if (__builtin_popcountll(D.in[u]) <= 1) continue;
                    if (sink_free && __builtin_popcountll(D.out[v]) <= 1) continue;
                    D.rem_arc(v, u);
                    D.add_arc(u, v);
                    mut_type = 2;
                } else {
                    D.add_arc(u, v);
                    mut_type = 3;
                }
            }

            auto [nd, ns] = score_fn(D);
            long long diff = ns - cur_s;
            if (diff >= 0 || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((double)diff / temp)) {
                cur_d = nd; cur_s = ns;
                if (cur_d > global_best) {
                    global_best = cur_d;
                    global_D = D;
                    if (cur_d > thresh) return {global_best, global_D};
                }
            } else {
                if (mut_type == 0) D.add_arc(u, v);
                else if (mut_type == 1) { D.rem_arc(v, u); D.add_arc(u, v); }
                else if (mut_type == 2) { D.rem_arc(u, v); D.add_arc(v, u); }
                else D.rem_arc(u, v);
            }
        }
    }
    return {global_best, global_D};
}

void print_digraph(const Digraph& D) {
    cout << "  n=" << D.n << " sf=" << D.source_free() << " skf=" << D.sink_free()
         << " ori=" << D.is_oriented() << " adj=[";
    for (int i = 0; i < D.n; i++) {
        if (i) cout << ",";
        cout << D.out[i];
    }
    cout << "]\n";
}

int main() {
    cout << "=== PART 1: EXACT BENCHMARKS ON KNOWN HARD WITNESSES ===\n";
    report_bench("D_15 (Delta^-=4)", make_D15(), true);
    report_bench("D_15_blowup(m=3)", make_D15_blowup(3), false);
    report_bench("D_15_blowup(m=5)", make_D15_blowup(5), false);
    report_bench("O(T_5, 4) n=25", make_O_Tk_m(2, 4), false);
    report_bench("O(T_5, 5) n=30", make_O_Tk_m(2, 5), false);
    report_bench("O(T_5, 7) n=40", make_O_Tk_m(2, 7), false);
    report_bench("O(T_7, 3) n=28", make_O_Tk_m(3, 3), false);
    report_bench("O(T_7, 5) n=42", make_O_Tk_m(3, 5), false);
    report_bench("T_5 + 2 sinks/v n=15", make_T_sinks(5, 2), true);
    report_bench("T_5 + 3 sinks/v n=20", make_T_sinks(5, 3), false);
    report_bench("T_7 + 2 sinks/v n=21", make_T_sinks(7, 2), false);
    report_bench("T_7 + 3 sinks/v n=28", make_T_sinks(7, 3), false);
    report_bench("T_9 + 2 sinks/v n=27", make_T_sinks(9, 2), false);
    report_bench("K4<-> + 12 leaves (sf)", make_K4_leaves(3, true), true);
    report_bench("K4<-> + 12 sinks", make_K4_leaves(3, false), true);
    report_bench("P_7^+ n=14", make_P7_plus(), true);

    cout << "\n=== PART 2: HIGH-POWER ADVERSARIAL SA (|I| <= 2) ===\n";
    vector<int> ns = {7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20};
    for (int mode = 0; mode < 4; mode++) {
        bool ori = (mode < 2);
        bool skf = (mode % 2 == 0);
        cout << "\n-- Mode: " << (ori ? "ORIENTED" : "DIGONS") << ", "
             << (skf ? "SINK-FREE" : "SINK-BEARING") << " (|I|<=2) --\n";
        for (int n : ns) {
            int restarts = (n <= 14) ? 25 : 15;
            int steps = (n <= 14) ? 15000 : 8000;
            auto res = run_sa(n, ori, skf, 2, restarts, steps, 100000ULL + mode * 1000 + n);
            int thr = (n % 2 == 0) ? 1 : 0;
            cout << "  n=" << setw(2) << n << " thr=" << thr
                 << " best_min_delta=" << setw(3) << res.best_min_delta
                 << (res.best_min_delta > thr ? "  <-- CE FOUND!!" : "") << "\n";
            if (res.best_min_delta > thr) {
                print_digraph(res.best_D);
                if (n <= 18) {
                    auto r3 = best_is_upto(res.best_D, 3);
                    auto ra = best_is_upto(res.best_D, 0);
                    cout << "    check |I|<=3: best_delta=" << r3.best_delta
                         << " | ALL IS: best_delta=" << ra.best_delta
                         << " (d+=" << ra.best_delta_plus << ", |I|=" << __builtin_popcountll(ra.best_I) << ")\n";
                }
            }
        }
    }
    return 0;
}
