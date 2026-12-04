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
    u64 S_mask;
    u64 E_mask;
    int s_cnt;
    int e_cnt;
    bool v_in_NS;
    int margin_t1;
    int margin_strict;
};

ClowInfo clow_info(const Digraph& D, int v) {
    u64 all = (1ULL << D.n) - 1;
    u64 Npv_closed = D.out[v] | (1ULL << v);
    u64 rem = all & ~Npv_closed;
    u64 S = 0;
    u64 tmp = rem;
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

struct QKSolver {
    const Digraph& D;
    u64 all;
    int best_sz;
    int target_u;
    int limit_sz;

    QKSolver(const Digraph& D, int target_u = -1, int limit_sz = -1)
        : D(D), all((1ULL << D.n) - 1), best_sz(D.n + 1), target_u(target_u), limit_sz(limit_sz) {}

    void dfs(int idx, u64 Q, int qsz, u64 forb, u64 cov1, u64 cov2) {
        if (qsz >= best_sz) return;
        if (limit_sz >= 0 && best_sz <= limit_sz) return;
        if (cov2 == all) {
            if (target_u < 0 || ((cov1 >> target_u) & 1ULL)) {
                best_sz = qsz;
            }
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
            u64 d1 = D.in[w] | (1ULL << w);
            u64 d2 = d1;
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
        if (target_u >= 0 && !((cov1 >> target_u) & 1ULL)) {
            u64 t1cands = (D.in[target_u] | (1ULL << target_u)) & ~forb;
            int tc = __builtin_popcountll(t1cands);
            if (tc == 0) return;
            if (tc < best_cands) {
                best_mask = t1cands;
            }
        }
        tmp = best_mask;
        while (tmp) {
            int x = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            u64 nQ = Q | (1ULL << x);
            u64 nforb = forb | (1ULL << x) | D.out[x] | D.in[x];
            u64 ncov1 = cov1 | (1ULL << x) | D.out[x];
            u64 ncov2 = cov2 | ncov1;
            u64 ox = D.out[x];
            while (ox) {
                int y = __builtin_ctzll(ox);
                ox &= ox - 1;
                ncov2 |= D.out[y];
            }
            dfs(idx + 1, nQ, qsz + 1, nforb, ncov1, ncov2);
            if (limit_sz >= 0 && best_sz <= limit_sz) return;
        }
    }

    int solve() {
        dfs(0, 0, 0, 0, 0, 0);
        return best_sz;
    }
};

Digraph gen_delta_in_le3(int n, bool allow_digons, mt19937_64& rng) {
    Digraph D(n);
    uniform_int_distribution<int> d_dist(1, 3);
    for (int v = 0; v < n; ++v) {
        int d = d_dist(rng);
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

Digraph gen_delta_out_le3(int n, bool allow_digons, bool sink_free, mt19937_64& rng) {
    for (int attempt = 0; attempt < 200; ++attempt) {
        Digraph D(n);
        vector<int> perm(n);
        iota(perm.begin(), perm.end(), 0);
        shuffle(perm.begin(), perm.end(), rng);
        for (int i = 0; i < n; ++i) {
            D.add_arc(perm[i], perm[(i + 1) % n]);
        }
        for (int u = 0; u < n; ++u) {
            int target_d = (rng() % 3) + 1;
            int tries = 0;
            while (D.d_out(u) < target_d && tries < 30) {
                tries++;
                int v = rng() % n;
                if (u == v || D.has_arc(u, v)) continue;
                if (!allow_digons && D.has_arc(v, u)) continue;
                D.add_arc(u, v);
            }
        }
        if (D.source_free() && (!sink_free || D.sink_free()) && D.max_out() <= 3) return D;
    }
    return Digraph(n);
}

int main() {
    mt19937_64 rng(42);

    cout << "=== PART 1A: T01-SQK on Delta^-(H) <= 3 ===" << endl;
    for (int n : {6, 8, 10, 12, 14}) {
        int fails = 0, total = 0;
        for (int it = 0; it < 200; ++it) {
            bool dig = (it % 2 == 1);
            Digraph D = gen_delta_in_le3(n, dig, rng);
            if (!D.source_free() || D.max_in() > 3) continue;
            total++;
            for (int u = 0; u < n; ++u) {
                QKSolver solver(D, u, n / 2);
                int sz = solver.solve();
                if (sz > n / 2) {
                    fails++;
                    cout << "FAIL T01-SQK at n=" << n << " u=" << u << " sz=" << sz << endl;
                    break;
                }
            }
        }
        cout << "n=" << n << ": tested " << total << " digraphs, T01-SQK fails = " << fails << endl;
    }

    cout << "\n=== PART 1B: Delta^-(D) <= 3 with |Z| = 1 (single sink, no N^+(w)={z}) ===" << endl;
    for (int n : {7, 9, 11, 13, 15}) {
        int clow_fails = 0, total = 0;
        int min_max_margin = 100;
        for (int it = 0; it < 2000; ++it) {
            Digraph D(n);
            vector<int> perm(n - 1);
            iota(perm.begin(), perm.end(), 0);
            shuffle(perm.begin(), perm.end(), rng);
            for (int i = 0; i < n - 1; ++i) D.add_arc(perm[i], perm[(i + 1) % (n - 1)]);
            for (int v = 0; v < n - 1; ++v) {
                int td = (rng() % 3) + 1;
                int tries = 0;
                while (D.d_in(v) < td && tries < 20) {
                    tries++;
                    int u = rng() % (n - 1);
                    if (u != v && !D.has_arc(u, v)) D.add_arc(u, v);
                }
            }
            int z = n - 1;
            int dz = (rng() % 3) + 1;
            for (int t = 0; t < dz; ++t) {
                int u = rng() % (n - 1);
                D.add_arc(u, z);
            }
            if (!D.source_free() || D.max_in() > 3) continue;
            total++;
            int best_m = -100;
            for (int v = 0; v < n - 1; ++v) {
                auto ci = clow_info(D, v);
                best_m = max(best_m, ci.margin_t1);
            }
            min_max_margin = min(min_max_margin, best_m);
            if (best_m < 0) clow_fails++;
        }
        cout << "n=" << n << " (|Z|=1): tested " << total << ", Clow t=1 fails=" << clow_fails
             << ", min(max_v margin)=" << min_max_margin << endl;
    }

    cout << "\n=== PART 2: Delta^+(D) <= 3 Sink-Free (b_max = 0) Tight Witnesses ===" << endl;
    for (int dig = 0; dig <= 1; ++dig) {
        int tight_cnt = 0, fail_cnt = 0, strict_fail = 0;
        int neg_unweighted = 0;
        int neg_w_dout = 0;
        int neg_w_inv_dout = 0;
        int neg_w_din = 0;
        int neg_w_4mdout = 0;
        for (int n : {4, 5, 6, 7, 8, 9, 10, 12}) {
            for (int it = 0; it < 2000; ++it) {
                Digraph D = gen_delta_out_le3(n, dig == 1, true, rng);
                if (!D.source_free() || !D.sink_free() || D.max_out() > 3) continue;
                int best_m = -100, best_strict = -100;
                long long s_unw = 0, s_dout = 0, s_inv = 0, s_din = 0, s_4m = 0;
                for (int v = 0; v < n; ++v) {
                    auto ci = clow_info(D, v);
                    best_m = max(best_m, ci.margin_t1);
                    best_strict = max(best_strict, ci.margin_strict);
                    int m = ci.margin_t1;
                    int dp = D.d_out(v);
                    int dm = D.d_in(v);
                    s_unw += m;
                    s_dout += (long long)dp * m;
                    s_inv += (long long)(6 / dp) * m;
                    s_din += (long long)dm * m;
                    s_4m += (long long)(4 - dp) * m;
                }
                if (best_m < 0) fail_cnt++;
                if (best_strict < 0) strict_fail++;
                if (best_m == 0) tight_cnt++;
                if (s_unw < 0) neg_unweighted++;
                if (s_dout < 0) neg_w_dout++;
                if (s_inv < 0) neg_w_inv_dout++;
                if (s_din < 0) neg_w_din++;
                if (s_4m < 0) neg_w_4mdout++;
            }
        }
        cout << (dig ? "[DIGONS] " : "[ORIENTED] ")
             << "fails=" << fail_cnt << " strict_fails=" << strict_fail
             << " tight(max=0)=" << tight_cnt
             << " | neg sums: unw=" << neg_unweighted
             << " w=d+=" << neg_w_dout
             << " w=6/d+=" << neg_w_inv_dout
             << " w=d-=" << neg_w_din
             << " w=4-d+=" << neg_w_4mdout << endl;
    }
    return 0;
}
