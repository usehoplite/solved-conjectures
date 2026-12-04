#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n_) : n(n_), out(n_, 0), in(n_, 0) {}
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
};

struct Thm21PlusResult {
    int min_margin;
    int deficit_sum;
    int fail_count;
};

int thm21plus_margin(const Digraph& D, int v) {
    int n = D.n;
    int e = (n % 2 == 0) ? 1 : 0;
    uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    int dplus = __builtin_popcountll(D.out[v]);
    if (dplus == 0) return 1000000;
    uint64_t rem = all & ~(D.out[v] | (1ULL << v));
    uint64_t Sv = 0;
    for (uint64_t m = rem; m; m &= m - 1) {
        int x = __builtin_ctzll(m);
        if ((D.in[x] & rem) == 0) Sv |= (1ULL << x);
    }
    int Q0_cnt = 0, R0_cnt = 0;
    while (true) {
        int picked = -1;
        for (uint64_t m = rem; m; m &= m - 1) {
            int x = __builtin_ctzll(m);
            if ((D.in[x] & rem) == 0 && (D.out[x] & rem) != 0) {
                picked = x;
                break;
            }
        }
        if (picked == -1) break;
        uint64_t del = (1ULL << picked) | (D.out[picked] & rem);
        Q0_cnt += 1;
        R0_cnt += __builtin_popcountll(del);
        rem &= ~del;
    }
    int S_iso = 0, I_cov = 0;
    for (uint64_t m = rem; m; m &= m - 1) {
        int x = __builtin_ctzll(m);
        if ((D.in[x] & rem) == 0 && (D.out[x] & rem) == 0) {
            if ((Sv >> x) & 1ULL) S_iso++;
            else I_cov++;
        }
    }
    int rhs = dplus + 2 + e + (R0_cnt - 2 * Q0_cnt) + I_cov;
    return S_iso - rhs;
}

Thm21PlusResult eval_graph(const Digraph& D) {
    int min_m = 1e9, def_sum = 0, fails = 0;
    for (int v = 0; v < D.n; v++) {
        int m = thm21plus_margin(D, v);
        if (m < min_m) min_m = m;
        if (m < 0) {
            def_sum += -m;
            fails++;
        }
    }
    return {min_m, def_sum, fails};
}

pair<int,int> kseed_margin(const Digraph& D, uint64_t A) {
    int n = D.n;
    int e = (n % 2 == 0) ? 1 : 0;
    int k = __builtin_popcountll(A);
    uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    uint64_t NpA = 0;
    for (uint64_t m = A; m; m &= m - 1) {
        int a = __builtin_ctzll(m);
        NpA |= D.out[a];
    }
    NpA &= ~A;
    int dNpA = __builtin_popcountll(NpA);
    uint64_t rem = all & ~(A | NpA);
    uint64_t SA = 0;
    for (uint64_t m = rem; m; m &= m - 1) {
        int x = __builtin_ctzll(m);
        if ((D.in[x] & rem) == 0) SA |= (1ULL << x);
    }
    int Q0_cnt = 0, R0_cnt = 0;
    while (true) {
        int picked = -1;
        for (uint64_t m = rem; m; m &= m - 1) {
            int x = __builtin_ctzll(m);
            if ((D.in[x] & rem) == 0 && (D.out[x] & rem) != 0) {
                picked = x;
                break;
            }
        }
        if (picked == -1) break;
        uint64_t del = (1ULL << picked) | (D.out[picked] & rem);
        Q0_cnt += 1;
        R0_cnt += __builtin_popcountll(del);
        rem &= ~del;
    }
    int S_iso = 0, I_cov = 0;
    for (uint64_t m = rem; m; m &= m - 1) {
        int x = __builtin_ctzll(m);
        if ((D.in[x] & rem) == 0 && (D.out[x] & rem) == 0) {
            if ((SA >> x) & 1ULL) S_iso++;
            else I_cov++;
        }
    }
    int sigma = dNpA + S_iso + (R0_cnt - 2 * Q0_cnt) + I_cov;
    int rhs = dNpA - k + 3 + e + (R0_cnt - 2 * Q0_cnt) + I_cov;
    return {sigma - (k - e), S_iso - rhs};
}

Digraph build_P7_3sinks() {
    Digraph D(28);
    int qr[3] = {1, 2, 4};
    for (int i = 0; i < 7; i++) {
        for (int r : qr) D.add_arc(i, (i + r) % 7);
        for (int j = 0; j < 3; j++) D.add_arc(i, 7 + 3 * i + j);
    }
    return D;
}

Digraph build_G(int k, int m, int L) {
    int n = k * m * (1 + L);
    Digraph D(n);
    auto hub = [&](int c, int j) { return c * m + j; };
    auto leaf = [&](int c, int j, int t) { return k * m + (c * m + j) * L + t; };
    for (int c = 0; c < k; c++) {
        int nc = (c + 1) % k;
        for (int j = 0; j < m; j++) {
            int h = hub(c, j);
            for (int j2 = 0; j2 < m; j2++) D.add_arc(h, hub(nc, j2));
            for (int t = 0; t < L; t++) {
                int lf = leaf(c, j, t);
                D.add_arc(h, lf);
                for (int j2 = 0; j2 < m; j2++) {
                    if (j2 != j) D.add_arc(lf, hub(c, j2));
                }
            }
        }
    }
    return D;
}

void sa_din6_odd(int n, int max_din, int restarts, int steps_per_restart, uint64_t seed) {
    mt19937_64 rng(seed);
    int best_def = 1e9;
    int best_minm = -1e9;
    for (int r = 0; r < restarts; r++) {
        Digraph D(n);
        for (int v = 0; v < n; v++) D.add_arc(v, (v + 1) % n);
        for (int tries = 0; tries < n * 4; tries++) {
            int u = rng() % n, v = rng() % n;
            if (u == v || D.has_arc(u, v) || D.has_arc(v, u)) continue;
            if (__builtin_popcountll(D.in[v]) >= max_din) continue;
            D.add_arc(u, v);
        }
        auto cur = eval_graph(D);
        double T = 3.0;
        for (int st = 0; st < steps_per_restart; st++) {
            if (cur.deficit_sum == 0) {
                cout << "!!! FOUND WITNESS n=" << n << " max_din=" << max_din << " minM=" << cur.min_margin << " !!!\n";
                return;
            }
            int op = rng() % 3;
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            bool changed = false;
            int action = 0;
            if (op == 0 && !D.has_arc(u, v) && !D.has_arc(v, u) && __builtin_popcountll(D.in[v]) < max_din) {
                D.add_arc(u, v); changed = true; action = 1;
            } else if (op == 1 && D.has_arc(u, v) && __builtin_popcountll(D.out[u]) > 1 && __builtin_popcountll(D.in[v]) > 1) {
                D.del_arc(u, v); changed = true; action = 2;
            } else if (op == 2 && D.has_arc(u, v) && __builtin_popcountll(D.out[u]) > 1 && __builtin_popcountll(D.in[v]) > 1 && __builtin_popcountll(D.in[u]) < max_din) {
                D.del_arc(u, v); D.add_arc(v, u); changed = true; action = 3;
            }
            if (!changed) continue;
            auto nxt = eval_graph(D);
            int dE = nxt.deficit_sum - cur.deficit_sum;
            if (dE <= 0 || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp(-dE / T)) {
                cur = nxt;
                if (cur.deficit_sum < best_def || (cur.deficit_sum == best_def && cur.min_margin > best_minm)) {
                    best_def = cur.deficit_sum;
                    best_minm = cur.min_margin;
                }
            } else {
                if (action == 1) D.del_arc(u, v);
                else if (action == 2) D.add_arc(u, v);
                else { D.del_arc(v, u); D.add_arc(u, v); }
            }
            T *= 0.9997;
            if (T < 0.05) T = 0.05;
        }
    }
    cout << "SA odd ori SF Din<=" << max_din << " n=" << n << ": best_def=" << best_def << " best_minM=" << best_minm << "\n";
}

int main() {
    cout << "=== 1. Testing k-Seed CL Repair on P7_3sinks (n=28) ===\n";
    Digraph P = build_P7_3sinks();
    auto rP = eval_graph(P);
    cout << "P7_3sinks Thm 2.1+: minM=" << rP.min_margin << " fails=" << rP.fail_count << "\n";
    uint64_t S0 = 0;
    for (int w : {1, 2, 4}) for (int j = 0; j < 3; j++) S0 |= (1ULL << (7 + 3*w + j));
    auto ks_S0 = kseed_margin(P, S0);
    cout << "  A = S_iso(0) (9 sinks): Sigma-(k-e)=" << ks_S0.first << " margin=" << ks_S0.second << "\n";
    uint64_t A_0_sinks = (1ULL << 0);
    for (int i = 1; i < 7; i++) for (int j = 0; j < 3; j++) A_0_sinks |= (1ULL << (7 + 3*i + j));
    auto ks_0s = kseed_margin(P, A_0_sinks);
    cout << "  A = {0} u (18 non-child sinks) (k=19): Sigma-(k-e)=" << ks_0s.first << " margin=" << ks_0s.second << "\n";
    for (int s = 1; s <= 18; s++) {
        uint64_t A = (1ULL << 0);
        int cnt = 0;
        for (int i = 1; i < 7 && cnt < s; i++) {
            for (int j = 0; j < 3 && cnt < s; j++) {
                A |= (1ULL << (7 + 3*i + j));
                cnt++;
            }
        }
        auto ks = kseed_margin(P, A);
        if (ks.first >= 0 && ks.second < 0) {
            cout << "  KILLED P7_3sinks! A={0} + " << s << " sinks (k=" << (1+s) << "): Sigma-(k-e)=" << ks.first << " margin=" << ks.second << "\n";
            break;
        }
    }

    cout << "\n=== 2. Testing k-Seed CL Repair on G(3,4,4) (n=60) ===\n";
    Digraph G = build_G(3, 4, 4);
    auto rG = eval_graph(G);
    cout << "G(3,4,4) Thm 2.1+: minM=" << rG.min_margin << " fails=" << rG.fail_count << "\n";
    uint64_t S_hub0 = 0;
    for (int j = 0; j < 4; j++) for (int t = 0; t < 4; t++) S_hub0 |= (1ULL << (12 + (4 + j)*4 + t));
    auto ks_Gh = kseed_margin(G, S_hub0);
    cout << "  A = S_iso(hub 0) (16 leaves): Sigma-(k-e)=" << ks_Gh.first << " margin=" << ks_Gh.second << "\n";
    uint64_t all_leaves = 0;
    for (int i = 12; i < 60; i++) all_leaves |= (1ULL << i);
    auto ks_Gl = kseed_margin(G, all_leaves);
    cout << "  A = W1 (all 48 leaves): Sigma-(k-e)=" << ks_Gl.first << " margin=" << ks_Gl.second << "\n";

    cout << "\n=== 3. SA Search for Odd Oriented SF Delta^- <= 6 on Thm 2.1+ ===\n";
    for (int n : {15, 19, 21, 25, 29, 33, 39}) {
        sa_din6_odd(n, 6, 15, 20000, 12345 + n);
    }
    return 0;
}
