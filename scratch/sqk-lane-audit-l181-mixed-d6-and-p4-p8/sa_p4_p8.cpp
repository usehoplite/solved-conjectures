#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out_m[16];
    uint32_t in_m[16];
    uint32_t all_m;
};

static inline bool is_sc(const Digraph& g) {
    uint32_t vis = 1u;
    uint32_t q = 1u;
    while (q) {
        int u = __builtin_ctz(q);
        q &= q - 1;
        uint32_t nxt = g.out_m[u] & ~vis;
        vis |= nxt;
        q |= nxt;
    }
    if (vis != g.all_m) return false;
    vis = 1u; q = 1u;
    while (q) {
        int u = __builtin_ctz(q);
        q &= q - 1;
        uint32_t nxt = g.in_m[u] & ~vis;
        vis |= nxt;
        q |= nxt;
    }
    return vis == g.all_m;
}

static inline uint32_t n_out(const Digraph& g, uint32_t S) {
    uint32_t res = 0;
    while (S) {
        int u = __builtin_ctz(S);
        S &= S - 1;
        res |= g.out_m[u];
    }
    return res;
}

static inline uint32_t n_in(const Digraph& g, uint32_t S) {
    uint32_t res = 0;
    while (S) {
        int u = __builtin_ctz(S);
        S &= S - 1;
        res |= g.in_m[u];
    }
    return res;
}

struct EvalRes {
    int best_p4;           // max_{in-QK R} (|N+(R)| - |R|), want < 0
    int p4_pass_cnt;       // # in-QKs with |N+(R)| >= |R|
    int min_ov_weak;       // min_{Q, R} |Q & R|, want > 0
    int disj_weak_cnt;     // # pairs (Q, R) disjoint
    int min_ov_strong;     // min_{small Q, small R} |Q & R|, want > 0
    int disj_strong_cnt;   // # small pairs disjoint
    int n_out_qk, n_in_qk;
};

static EvalRes evaluate(const Digraph& g) {
    vector<uint32_t> out_qks, in_qks;
    uint32_t sym[16];
    for (int i = 0; i < g.n; i++) sym[i] = g.out_m[i] | g.in_m[i] | (1u << i);

    // Enumerate all non-empty independent sets
    function<void(int, uint32_t, uint32_t)> dfs = [&](int start, uint32_t cur, uint32_t allowed) {
        if (cur) {
            uint32_t d1 = n_out(g, cur);
            if ((cur | d1 | n_out(g, d1)) == g.all_m) out_qks.push_back(cur);
            uint32_t r1 = n_in(g, cur);
            if ((cur | r1 | n_in(g, r1)) == g.all_m) in_qks.push_back(cur);
        }
        uint32_t m = allowed;
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            dfs(u + 1, cur | (1u << u), m & ~sym[u]);
        }
    };
    dfs(0, 0u, g.all_m);

    EvalRes r;
    r.best_p4 = -100;
    r.p4_pass_cnt = 0;
    r.n_out_qk = (int)out_qks.size();
    r.n_in_qk = (int)in_qks.size();
    for (uint32_t R : in_qks) {
        int sz = __builtin_popcount(R);
        int ex = __builtin_popcount(n_out(g, R)) - sz;
        if (ex > r.best_p4) r.best_p4 = ex;
        if (ex >= 0) r.p4_pass_cnt++;
    }

    r.min_ov_weak = 100;
    r.disj_weak_cnt = 0;
    r.min_ov_strong = 100;
    r.disj_strong_cnt = 0;
    int half = g.n / 2;
    for (uint32_t Q : out_qks) {
        bool qs = (__builtin_popcount(Q) <= half);
        for (uint32_t R : in_qks) {
            int ov = __builtin_popcount(Q & R);
            if (ov < r.min_ov_weak) r.min_ov_weak = ov;
            if (ov == 0) r.disj_weak_cnt++;
            if (qs && __builtin_popcount(R) <= half) {
                if (ov < r.min_ov_strong) r.min_ov_strong = ov;
                if (ov == 0) r.disj_strong_cnt++;
            }
        }
    }
    return r;
}

static void print_graph(const string& tag, const Digraph& g, const EvalRes& r) {
    cout << "!!! COUNTEREXAMPLE [" << tag << "] n=" << g.n
         << " best_p4=" << r.best_p4 << " min_ov_weak=" << r.min_ov_weak
         << " min_ov_strong=" << r.min_ov_strong
         << " n_out_qk=" << r.n_out_qk << " n_in_qk=" << r.n_in_qk << "\n";
    cout << "EDGES: [";
    bool first = true;
    for (int i = 0; i < g.n; i++) {
        for (int j = 0; j < g.n; j++) {
            if ((g.out_m[i] >> j) & 1u) {
                if (!first) cout << ",";
                first = false;
                cout << "(" << i << "," << j << ")";
            }
        }
    }
    cout << "]\n" << flush;
}

int main() {
    mt19937_64 rng(20261205ULL);
    auto t0 = chrono::steady_clock::now();

    bool found_p4 = false, found_p8w = false, found_p8s = false;
    long long total_evals = 0;

    // Target 0: P4_ex (minimize best_p4, then p4_pass_cnt)
    // Target 1: P8_disj weak (maximize min_ov_weak, minimize disj_weak_cnt)
    // Target 2: P8_disj strong (maximize min_ov_strong, minimize disj_strong_cnt)
    for (int round = 0; round < 300; round++) {
        auto now = chrono::steady_clock::now();
        if (chrono::duration<double>(now - t0).count() > 26.0) break;

        int mode = round % 3; // 0=P4_ex, 1=P8_weak, 2=P8_strong
        int n = 6 + (round / 3) % 9; // n = 6..14
        bool oriented = (round % 6 < 3);

        // Build random SC digraph (Hamilton cycle + random arcs, biased unbalanced/dense)
        Digraph g;
        g.n = n;
        g.all_m = (1u << n) - 1u;
        memset(g.out_m, 0, sizeof(g.out_m));
        memset(g.in_m, 0, sizeof(g.in_m));
        for (int i = 0; i < n; i++) {
            int j = (i + 1) % n;
            g.out_m[i] |= (1u << j);
            g.in_m[j] |= (1u << i);
        }
        double p = oriented ? (0.25 + 0.35 * ((round % 5) / 4.0)) : (0.18 + 0.30 * ((round % 5) / 4.0));
        for (int i = 0; i < n; i++) {
            for (int j = 0; j < n; j++) {
                if (i == j) continue;
                if (oriented && ((g.out_m[j] >> i) & 1u)) continue;
                if (uniform_real_distribution<double>(0.0, 1.0)(rng) < p) {
                    g.out_m[i] |= (1u << j);
                    g.in_m[j] |= (1u << i);
                }
            }
        }
        auto score = [&](const EvalRes& e) -> double {
            if (mode == 0) return e.best_p4 * 100.0 + e.p4_pass_cnt;
            if (mode == 1) return -e.min_ov_weak * 1000.0 + e.disj_weak_cnt;
            return -e.min_ov_strong * 1000.0 + e.disj_strong_cnt;
        };

        EvalRes cur_e = evaluate(g);
        total_evals++;
        double cur_s = score(cur_e);
        double temp = 15.0;

        int steps = (n <= 10) ? 1200 : (n <= 12 ? 500 : 200);
        for (int st = 0; st < steps; st++) {
            if (!found_p4 && cur_e.best_p4 < 0) {
                found_p4 = true;
                print_graph("P4_ex", g, cur_e);
            }
            if (!found_p8w && cur_e.min_ov_weak > 0) {
                found_p8w = true;
                print_graph("P8_disj_WEAK", g, cur_e);
            }
            if (!found_p8s && cur_e.min_ov_strong > 0) {
                found_p8s = true;
                print_graph("P8_disj_STRONG", g, cur_e);
            }
            if (found_p4 && found_p8w && found_p8s) break;

            Digraph ng = g;
            int u = rng() % n;
            int v = rng() % (n - 1);
            if (v >= u) v++;
            if (oriented) {
                bool has_uv = (ng.out_m[u] >> v) & 1u;
                bool has_vu = (ng.out_m[v] >> u) & 1u;
                int choice = rng() % 3;
                if (has_uv) {
                    ng.out_m[u] &= ~(1u << v); ng.in_m[v] &= ~(1u << u);
                    if (choice == 0) { ng.out_m[v] |= (1u << u); ng.in_m[u] |= (1u << v); }
                } else if (has_vu) {
                    ng.out_m[v] &= ~(1u << u); ng.in_m[u] &= ~(1u << v);
                    if (choice == 0) { ng.out_m[u] |= (1u << v); ng.in_m[v] |= (1u << u); }
                } else {
                    if (choice < 2) { ng.out_m[u] |= (1u << v); ng.in_m[v] |= (1u << u); }
                    else { ng.out_m[v] |= (1u << u); ng.in_m[u] |= (1u << v); }
                }
            } else {
                ng.out_m[u] ^= (1u << v);
                ng.in_m[v] ^= (1u << u);
            }
            if (!is_sc(ng)) continue;
            EvalRes ne = evaluate(ng);
            total_evals++;
            double ns = score(ne);
            if (ns <= cur_s || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cur_s - ns) / temp)) {
                g = ng; cur_e = ne; cur_s = ns;
            }
            temp *= 0.995;
        }
        if (found_p4 && found_p8w && found_p8s) break;
    }

    cout << "DONE total_evals=" << total_evals
         << " found_p4=" << found_p4
         << " found_p8w=" << found_p8w
         << " found_p8s=" << found_p8s << "\n";
    return 0;
}
