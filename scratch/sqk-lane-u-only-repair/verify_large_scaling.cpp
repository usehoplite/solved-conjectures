#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <unordered_set>
#include <vector>

struct Digraph {
    int n, d, m, k, y;
    std::vector<std::vector<int>> adj, in_adj;
    std::vector<int> block_of; // 0=Y, 1=A, 2=M, 3=S, 4=C
    std::vector<int> copy_of;  // -1 for Y, 0..k-1 for copies
    std::vector<std::vector<int>> A, M, S, C;
};

Digraph build_D_U_kill_pp(int d, int m, int k, uint64_t seed = 42) {
    assert(2 <= m && 2 * m + 1 <= d - 2);
    assert(1 <= k && 2 * k < d);
    int y = d * m;
    int d_Y = d - 2 * k;
    assert(y > 2 * d_Y);

    std::mt19937_64 rng(seed);
    Digraph G;
    G.d = d; G.m = m; G.k = k; G.y = y;
    int s_len = d - m;
    int m_len = 2 * m + 1;
    G.n = y + k * (3 * d + m + 1);
    G.adj.assign(G.n, {});
    G.in_adj.assign(G.n, {});
    G.block_of.assign(G.n, 0);
    G.copy_of.assign(G.n, -1);
    G.A.resize(k); G.M.resize(k); G.S.resize(k); G.C.resize(k);

    int cur = y;
    for (int j = 0; j < k; ++j) {
        for (int i = 0; i < d; ++i) { G.A[j].push_back(cur); G.block_of[cur] = 1; G.copy_of[cur] = j; cur++; }
        for (int i = 0; i < m_len; ++i) { G.M[j].push_back(cur); G.block_of[cur] = 2; G.copy_of[cur] = j; cur++; }
        for (int i = 0; i < s_len; ++i) { G.S[j].push_back(cur); G.block_of[cur] = 3; G.copy_of[cur] = j; cur++; }
        for (int i = 0; i < d; ++i) { G.C[j].push_back(cur); G.block_of[cur] = 4; G.copy_of[cur] = j; cur++; }
    }
    assert(cur == G.n);

    auto add_arc = [&](int u, int v) {
        G.adj[u].push_back(v);
        G.in_adj[v].push_back(u);
    };

    // 1. Internal arcs in Y: (d - 2k)-regular oriented circulant
    int half_y = (y - 1) / 2;
    std::vector<int> pool(half_y);
    std::iota(pool.begin(), pool.end(), 1);
    std::shuffle(pool.begin(), pool.end(), rng);
    for (int i = 0; i < d_Y; ++i) {
        int off = pool[i];
        int step = (rng() & 1) ? off : (y - off);
        for (int idx = 0; idx < y; ++idx) {
            add_arc(idx, (idx + step) % y);
        }
    }

    std::vector<int> permY(y);
    std::iota(permY.begin(), permY.end(), 0);

    for (int j = 0; j < k; ++j) {
        // 2a. A -> M complete
        for (int a : G.A[j])
            for (int v : G.M[j])
                add_arc(a, v);

        // 2b. A -> S rotating window of length d - 2m - 1
        int deg_a_s = d - 2 * m - 1;
        std::vector<int> s_in_a(s_len, 0);
        for (int i = 0; i < d; ++i) {
            for (int t = 0; t < deg_a_s; ++t) {
                int r = (i + t) % s_len;
                add_arc(G.A[j][i], G.S[j][r]);
                s_in_a[r]++;
            }
        }
        std::vector<int> rem_s(s_len);
        for (int r = 0; r < s_len; ++r) rem_s[r] = d - s_in_a[r];

        // 2c. M -> S: total d arcs, >= 1 per s
        std::vector<int> m_in(s_len, 1);
        std::vector<int> ord(s_len);
        std::iota(ord.begin(), ord.end(), 0);
        std::sort(ord.begin(), ord.end(), [&](int a, int b) { return rem_s[a] > rem_s[b]; });
        for (int idx = 0; idx < m; ++idx) m_in[ord[idx % s_len]]++;

        std::vector<int> m_to_s(m_len, 0);
        int pos = 0;
        for (int r = 0; r < s_len; ++r) {
            for (int c = 0; c < m_in[r]; ++c) {
                int mi = pos % m_len;
                add_arc(G.M[j][mi], G.S[j][r]);
                m_to_s[mi]++;
                pos++;
            }
        }
        assert(pos == d);

        // 2d. Y -> S: total y arcs
        std::shuffle(permY.begin(), permY.end(), rng);
        pos = 0;
        for (int r = 0; r < s_len; ++r) {
            int need = rem_s[r] - m_in[r];
            for (int c = 0; c < need; ++c) add_arc(permY[pos++], G.S[j][r]);
        }
        assert(pos == y);

        // 2e. M -> Y: total 2*y arcs (each y gets 2)
        std::shuffle(permY.begin(), permY.end(), rng);
        pos = 0;
        for (int i = 0; i < m_len; ++i) {
            int need = d - m_to_s[i];
            for (int c = 0; c < need; ++c) {
                add_arc(G.M[j][i], permY[pos % y]);
                pos++;
            }
        }
        assert(pos == 2 * y);

        // 2f. S -> C complete
        for (int s : G.S[j])
            for (int c : G.C[j])
                add_arc(s, c);

        // 2g. Y -> C: m per c
        std::shuffle(permY.begin(), permY.end(), rng);
        for (int i = 0; i < d; ++i)
            for (int c = 0; c < m; ++c)
                add_arc(permY[i * m + c], G.C[j][i]);

        // 2h. C -> A complete
        for (int c : G.C[j])
            for (int a : G.A[j])
                add_arc(c, a);
    }

    // Verify exact d-regularity, no self-loops, no duplicates, no 2-cycles
    for (int u = 0; u < G.n; ++u) {
        assert((int)G.adj[u].size() == d);
        assert((int)G.in_adj[u].size() == d);
        std::sort(G.adj[u].begin(), G.adj[u].end());
        assert(std::unique(G.adj[u].begin(), G.adj[u].end()) == G.adj[u].end());
        assert(!std::binary_search(G.adj[u].begin(), G.adj[u].end(), u));
    }
    for (int u = 0; u < G.n; ++u) {
        for (int v : G.adj[u]) {
            assert(!std::binary_search(G.adj[v].begin(), G.adj[v].end(), u));
        }
    }
    return G;
}

std::vector<uint8_t> n_pp_mask(const Digraph& G, const std::vector<int>& I, int& cov1_cnt, int& cov2_cnt) {
    std::vector<uint8_t> m1(G.n, 0), m2(G.n, 0);
    cov1_cnt = 0; cov2_cnt = 0;
    for (int u : I) {
        if (!m1[u]) { m1[u] = 1; cov1_cnt++; }
        for (int v : G.adj[u]) {
            if (!m1[v]) { m1[v] = 1; cov1_cnt++; }
        }
    }
    for (int u = 0; u < G.n; ++u) {
        if (m1[u]) {
            if (!m2[u]) { m2[u] = 1; cov2_cnt++; }
            for (int v : G.adj[u]) {
                if (!m2[v]) { m2[v] = 1; cov2_cnt++; }
            }
        }
    }
    return m2;
}

std::vector<int> cl_qk(const Digraph& G, std::vector<int> sub, std::mt19937_64& rng) {
    if (sub.empty()) return {};
    std::vector<uint8_t> in_sub(G.n, 0);
    for (int u : sub) in_sub[u] = 1;
    std::shuffle(sub.begin(), sub.end(), rng);

    // Iterative CL stack: pick v, remove N^+[v] from sub, push v
    std::vector<int> stack_v;
    for (int v : sub) {
        if (!in_sub[v]) continue;
        stack_v.push_back(v);
        in_sub[v] = 0;
        for (int w : G.adj[v]) in_sub[w] = 0;
    }
    // Unwind
    std::vector<int> Q;
    std::vector<uint8_t> in_Q(G.n, 0);
    for (int i = (int)stack_v.size() - 1; i >= 0; --i) {
        int v = stack_v[i];
        bool has_in = false;
        for (int u : G.in_adj[v]) {
            if (in_Q[u]) { has_in = true; break; }
        }
        if (!has_in) {
            Q.push_back(v);
            in_Q[v] = 1;
        }
    }
    return Q;
}

std::vector<int> sample_is(const Digraph& G, const std::vector<int>& nodes, double p, std::mt19937_64& rng) {
    std::uniform_real_distribution<double> U(0.0, 1.0);
    std::vector<int> cand;
    for (int v : nodes) if (U(rng) < p) cand.push_back(v);
    std::shuffle(cand.begin(), cand.end(), rng);
    std::vector<uint8_t> blocked(G.n, 0);
    std::vector<int> I;
    for (int v : cand) {
        if (blocked[v]) continue;
        I.push_back(v);
        blocked[v] = 1;
        for (int w : G.adj[v]) blocked[w] = 1;
        for (int w : G.in_adj[v]) blocked[w] = 1;
    }
    return I;
}

std::vector<int> sample_mis(const Digraph& G, std::vector<int> nodes, std::mt19937_64& rng) {
    std::shuffle(nodes.begin(), nodes.end(), rng);
    std::vector<uint8_t> blocked(G.n, 0);
    std::vector<int> I;
    for (int v : nodes) {
        if (blocked[v]) continue;
        I.push_back(v);
        blocked[v] = 1;
        for (int w : G.adj[v]) blocked[w] = 1;
        for (int w : G.in_adj[v]) blocked[w] = 1;
    }
    return I;
}

struct Result { bool ok; int steps; int cov1; bool y_wiped; };

Result run_iterated_u_repair(const Digraph& G, std::vector<int> I, std::mt19937_64& rng, int max_steps = 20) {
    for (int step = 0; step <= max_steps; ++step) {
        int c1 = 0, c2 = 0;
        auto m2 = n_pp_mask(G, I, c1, c2);
        if (c2 == G.n) {
            bool yw = true;
            for (int u : I) if (G.block_of[u] == 0) { yw = false; break; }
            return {true, step, c1, yw};
        }
        std::vector<int> U;
        for (int v = 0; v < G.n; ++v) if (!m2[v]) U.push_back(v);
        auto Q_U = cl_qk(G, U, rng);
        std::vector<uint8_t> killed(G.n, 0);
        for (int q : Q_U) for (int w : G.adj[q]) killed[w] = 1;
        std::vector<int> next_I;
        for (int u : I) if (!killed[u]) next_I.push_back(u);
        for (int q : Q_U) next_I.push_back(q);
        I.swap(next_I);
    }
    return {false, max_steps, 0, false};
}

int main() {
    struct Cfg { int d, m, k; };
    std::vector<Cfg> cfgs = {
        {100, 40, 1},
        {200, 80, 4},
        {256, 64, 5},
        {320, 120, 5},
        {400, 100, 6}
    };
    for (auto [d, m, k] : cfgs) {
        auto G = build_D_U_kill_pp(d, m, k, 42);
        int gadget = k * (3 * d + m + 1);
        std::vector<int> Qstar;
        for (int j = 0; j < k; ++j)
            for (int a : G.A[j]) Qstar.push_back(a);
        int q1 = 0, q2 = 0;
        n_pp_mask(G, Qstar, q1, q2);
        assert(q2 == G.n);

        std::cout << "\n=== D_U_kill++^(k=" << k << ")(d=" << d << ", m=" << m << "): "
                  << "n=" << G.n << ", |Y|=" << G.y
                  << ", gadget=" << gadget << " (" << (double)gadget / G.n << "n)"
                  << ", |N^+[Q*]|=" << q1 << " (" << (double)q1 / G.n << "n)"
                  << ", d/n^(2/3)=" << (double)d / std::pow(G.n, 2.0 / 3.0) << " ===\n";

        std::vector<int> allV(G.n), B2K, onlyY(G.y);
        std::iota(allV.begin(), allV.end(), 0);
        std::iota(onlyY.begin(), onlyY.end(), 0);
        for (int v = 0; v < G.n; ++v) if (G.block_of[v] != 2) B2K.push_back(v);

        std::mt19937_64 rng(123);
        int trials = 30;

        auto run_mode = [&](const char* name, const std::vector<int>& nodes, double p, bool is_mis) {
            int collapsed = 0, y_wiped = 0;
            double sum_cov = 0, sum_steps = 0;
            for (int t = 0; t < trials; ++t) {
                auto I0 = is_mis ? sample_mis(G, nodes, rng) : sample_is(G, nodes, p, rng);
                auto res = run_iterated_u_repair(G, I0, rng);
                assert(res.ok);
                if (res.cov1 <= gadget) collapsed++;
                if (res.y_wiped) y_wiped++;
                sum_cov += res.cov1;
                sum_steps += res.steps;
            }
            std::cout << "  [" << name << "] collapsed<=" << gadget << ": " << collapsed << "/" << trials
                      << ", Y-wiped: " << y_wiped << "/" << trials
                      << ", avg|N^+[Q]|=" << (int)(sum_cov / trials)
                      << " (" << (sum_cov / trials / G.n) << "n), avg_steps=" << (sum_steps / trials) << "\n";
        };

        run_mode("p=0.5/d (V) ", allV, 0.5 / d, false);
        run_mode("p=1.0/d (V) ", allV, 1.0 / d, false);
        run_mode("p=2.0/d (V) ", allV, 2.0 / d, false);
        run_mode("p=1.0/d (Y) ", onlyY, 1.0 / d, false);
        run_mode("MIS (V)     ", allV, 0.0, true);
        run_mode("MIS (B_2K)  ", B2K, 0.0, true);
    }
    return 0;
}
