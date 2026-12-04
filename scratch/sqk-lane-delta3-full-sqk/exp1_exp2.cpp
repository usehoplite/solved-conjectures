#include <bits/stdc++.h>
using namespace std;

using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, in;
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
    int d_out(int u) const { return __builtin_popcountll(out[u]); }
    int d_in(int u) const { return __builtin_popcountll(in[u]); }
    bool source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    bool sink_free() const {
        for (int i = 0; i < n; ++i) if (out[i] == 0) return false;
        return true;
    }
    int max_in() const {
        int m = 0;
        for (int i = 0; i < n; ++i) m = max(m, d_in(i));
        return m;
    }
    int max_out() const {
        int m = 0;
        for (int i = 0; i < n; ++i) m = max(m, d_out(i));
        return m;
    }
};

struct ClowInfo {
    u64 S_mask, E_mask;
    int s_cnt, e_cnt;
    bool v_in_NS;
    int margin_t1;
    int margin_strict;
};

ClowInfo clow_info(const Digraph& D, int v) {
    u64 all = (1ULL << D.n) - 1;
    u64 rem = all & ~(D.out[v] | (1ULL << v));
    u64 S = 0, tmp = rem;
    while (tmp) {
        int u = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        if ((D.in[u] & rem) == 0) S |= (1ULL << u);
    }
    u64 NS = 0;
    tmp = S;
    while (tmp) {
        int u = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        NS |= D.out[u];
    }
    u64 E = D.out[v] | NS;
    int sc = __builtin_popcountll(S);
    int ec = __builtin_popcountll(E);
    bool vin = (NS >> v) & 1ULL;
    return {S, E, sc, ec, vin, ec - sc - (vin ? 0 : 1), ec - sc - 1};
}

struct T01Solver {
    const Digraph& D;
    u64 all;
    int best_sz;
    int target_u;
    int limit_sz;

    T01Solver(const Digraph& D, int target_u, int limit_sz)
        : D(D), all((1ULL << D.n) - 1), best_sz(D.n + 1), target_u(target_u), limit_sz(limit_sz) {}

    void dfs(u64 Q, int qsz, u64 forb, u64 cov1, u64 cov2) {
        if (qsz >= best_sz) return;
        if (limit_sz >= 0 && best_sz <= limit_sz) return;
        if (cov2 == all) {
            best_sz = qsz;
            return;
        }
        if (qsz + 1 >= best_sz) return;
        u64 uncov = all & ~cov2;
        int best_cands = 1000;
        u64 best_mask = 0;
        u64 tmp = uncov;
        while (tmp) {
            int w = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            u64 d2 = D.in[w] | (1ULL << w);
            u64 t2 = D.in[w];
            while (t2) {
                int p = __builtin_ctzll(t2);
                t2 &= t2 - 1;
                d2 |= D.in[p];
            }
            u64 cands = d2 & ~forb;
            int c = __builtin_popcountll(cands);
            if (c < best_cands) {
                best_cands = c;
                best_mask = cands;
                if (c <= 1) break;
            }
        }
        if (best_cands == 0) return;
        tmp = best_mask;
        while (tmp) {
            int x = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            u64 nforb = forb | (1ULL << x) | D.out[x] | D.in[x];
            u64 ncov1 = cov1 | (1ULL << x) | D.out[x];
            u64 ncov2 = cov2 | ncov1;
            u64 ox = D.out[x];
            while (ox) {
                int y = __builtin_ctzll(ox);
                ox &= ox - 1;
                ncov2 |= D.out[y];
            }
            dfs(Q | (1ULL << x), qsz + 1, nforb, ncov1, ncov2);
            if (limit_sz >= 0 && best_sz <= limit_sz) return;
        }
    }

    int solve() {
        u64 first_cands = D.in[target_u] | (1ULL << target_u);
        u64 tmp = first_cands;
        while (tmp) {
            int x = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            u64 nforb = (1ULL << x) | D.out[x] | D.in[x];
            u64 ncov1 = (1ULL << x) | D.out[x];
            u64 ncov2 = ncov1;
            u64 ox = D.out[x];
            while (ox) {
                int y = __builtin_ctzll(ox);
                ox &= ox - 1;
                ncov2 |= D.out[y];
            }
            dfs(1ULL << x, 1, nforb, ncov1, ncov2);
            if (limit_sz >= 0 && best_sz <= limit_sz) return best_sz;
        }
        return best_sz;
    }
};

Digraph gen_delta_in_le3(int n, bool allow_digons, mt19937_64& rng) {
    Digraph D(n);
    for (int v = 0; v < n; ++v) {
        int d = (rng() % 3) + 1;
        int tries = 0;
        while (D.d_in(v) < d && tries < 50) {
            tries++;
            int u = rng() % n;
            if (u == v || D.has_arc(u, v)) continue;
            if (!allow_digons && D.has_arc(v, u)) continue;
            D.add_arc(u, v);
        }
        if (D.d_in(v) == 0) {
            for (int u = 0; u < n; ++u) {
                if (u != v && (allow_digons || !D.has_arc(v, u))) {
                    D.add_arc(u, v);
                    break;
                }
            }
        }
    }
    return D;
}

int main() {
    mt19937_64 rng(12345);

    cout << "=== 1A: Fixed T01-SQK on Delta^-(H) <= 3 ===" << endl;
    for (int n : {6, 8, 10, 12, 14}) {
        int fails = 0, total = 0;
        for (int it = 0; it < 300; ++it) {
            Digraph D = gen_delta_in_le3(n, it % 2 == 1, rng);
            if (!D.source_free() || D.max_in() > 3) continue;
            total++;
            for (int u = 0; u < n; ++u) {
                T01Solver solver(D, u, n / 2);
                if (solver.solve() > n / 2) {
                    fails++;
                    cout << "FAIL T01-SQK n=" << n << " u=" << u << endl;
                    break;
                }
            }
        }
        cout << "n=" << n << ": tested " << total << " digraphs, T01-SQK fails = " << fails << endl;
    }

    cout << "\n=== 1B: SA on Delta^-(D) <= 3 with |Z| = 1 (minimize max_v margin_t1) ===" << endl;
    for (int n : {7, 9, 11, 13, 15, 17}) {
        int best_global = 100;
        for (int restart = 0; restart < 20; ++restart) {
            Digraph D(n);
            for (int i = 0; i < n - 1; ++i) D.add_arc(i, (i + 1) % (n - 1));
            D.add_arc(0, n - 1);
            auto eval = [&](const Digraph& G) -> double {
                int mx = -100, sum_m = 0;
                for (int v = 0; v < G.n - 1; ++v) {
                    auto ci = clow_info(G, v);
                    mx = max(mx, ci.margin_t1);
                    sum_m += ci.margin_t1;
                }
                return mx * 100.0 + sum_m * 0.5;
            };
            double cur = eval(D);
            for (int step = 0; step < 3000; ++step) {
                Digraph cand = D;
                int op = rng() % 3;
                if (op == 0) {
                    int u = rng() % (n - 1), v = rng() % n;
                    if (u == v || cand.has_arc(u, v) || cand.d_in(v) >= 3) continue;
                    cand.add_arc(u, v);
                } else if (op == 1) {
                    int u = rng() % (n - 1), v = rng() % n;
                    if (!cand.has_arc(u, v) || cand.d_in(v) <= 1) continue;
                    cand.rem_arc(u, v);
                    if ((cand.out[u] & ((1ULL << (n - 1)) - 1)) == 0) continue;
                } else {
                    int v = rng() % n;
                    if (cand.d_in(v) == 0) continue;
                    vector<int> ins;
                    for (int u = 0; u < n - 1; ++u) if (cand.has_arc(u, v)) ins.push_back(u);
                    int u_old = ins[rng() % ins.size()];
                    int u_new = rng() % (n - 1);
                    if (u_new == v || cand.has_arc(u_new, v)) continue;
                    cand.rem_arc(u_old, v);
                    cand.add_arc(u_new, v);
                    if ((cand.out[u_old] & ((1ULL << (n - 1)) - 1)) == 0) continue;
                }
                double nc = eval(cand);
                double temp = 5.0 * (1.0 - step / 3000.0) + 0.05;
                if (nc <= cur || exp((cur - nc) / temp) > (rng() % 10000) / 10000.0) {
                    D = cand;
                    cur = nc;
                    int mx = -100;
                    for (int v = 0; v < n - 1; ++v) mx = max(mx, clow_info(D, v).margin_t1);
                    if (mx < best_global) best_global = mx;
                }
            }
        }
        cout << "n=" << n << " (|Z|=1): best max_v margin_t1 = " << best_global << endl;
    }

    cout << "\n=== 2: SA on Delta^+(D) <= 3 Sink-Free (b_max = 0) minimizing unweighted sum & max margin ===" << endl;
    for (int dig = 0; dig <= 1; ++dig) {
        int min_sum = 1000, min_max = 1000;
        Digraph best_sum_D, best_max_D;
        for (int n : {6, 8, 9, 10, 12, 14}) {
            for (int restart = 0; restart < 15; ++restart) {
                Digraph D(n);
                for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
                auto eval_sum = [&](const Digraph& G) -> int {
                    int s = 0;
                    for (int v = 0; v < G.n; ++v) s += clow_info(G, v).margin_t1;
                    return s;
                };
                auto eval_max = [&](const Digraph& G) -> pair<int,int> {
                    int mx = -100, s = 0;
                    for (int v = 0; v < G.n; ++v) {
                        int m = clow_info(G, v).margin_t1;
                        mx = max(mx, m);
                        s += m;
                    }
                    return {mx, s};
                };
                int cur_s = eval_sum(D);
                for (int step = 0; step < 4000; ++step) {
                    Digraph cand = D;
                    int op = rng() % 3;
                    if (op == 0) {
                        int u = rng() % n, v = rng() % n;
                        if (u == v || cand.has_arc(u, v) || cand.d_out(u) >= 3) continue;
                        if (!dig && cand.has_arc(v, u)) continue;
                        cand.add_arc(u, v);
                    } else if (op == 1) {
                        int u = rng() % n, v = rng() % n;
                        if (!cand.has_arc(u, v) || cand.d_out(u) <= 1 || cand.d_in(v) <= 1) continue;
                        cand.rem_arc(u, v);
                    } else {
                        int u = rng() % n;
                        vector<int> outs;
                        for (int v = 0; v < n; ++v) if (cand.has_arc(u, v)) outs.push_back(v);
                        int v_old = outs[rng() % outs.size()];
                        int v_new = rng() % n;
                        if (v_new == u || cand.has_arc(u, v_new)) continue;
                        if (!dig && cand.has_arc(v_new, u)) continue;
                        if (cand.d_in(v_old) <= 1) continue;
                        cand.rem_arc(u, v_old);
                        cand.add_arc(u, v_new);
                    }
                    int ns = eval_sum(cand);
                    double temp = 3.0 * (1.0 - step / 4000.0) + 0.05;
                    if (ns <= cur_s || exp((cur_s - ns) / temp) > (rng() % 10000) / 10000.0) {
                        D = cand;
                        cur_s = ns;
                        if (ns < min_sum) { min_sum = ns; best_sum_D = D; }
                        auto [mx, sm] = eval_max(D);
                        if (mx < min_max) { min_max = mx; best_max_D = D; }
                    }
                }
            }
        }
        cout << (dig ? "[DIGONS] " : "[ORIENTED] ")
             << "min unweighted sum = " << min_sum << " (n=" << best_sum_D.n << ")"
             << ", min max_v margin = " << min_max << " (n=" << best_max_D.n << ")" << endl;
        if (best_sum_D.n > 0) {
            cout << "  Best neg-sum graph (n=" << best_sum_D.n << "):" << endl;
            for (int v = 0; v < best_sum_D.n; ++v) {
                auto ci = clow_info(best_sum_D, v);
                cout << "    v=" << v << " d-=" << best_sum_D.d_in(v)
                     << " d+=" << best_sum_D.d_out(v)
                     << " |S|=" << ci.s_cnt << " |E|=" << ci.e_cnt
                     << " vin=" << ci.v_in_NS << " m=" << ci.margin_t1 << endl;
            }
        }
    }
    return 0;
}
