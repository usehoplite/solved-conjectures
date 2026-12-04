#include <bits/stdc++.h>
using namespace std;

using u32 = uint32_t;

struct Digraph {
    int n;
    u32 out[32]{};
    u32 in[32]{};
    void clear(int N) {
        n = N;
        for (int i = 0; i < 32; ++i) out[i] = in[i] = 0;
    }
    inline void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    inline void rem_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    inline bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
};

// Exact check if induced subdigraph on mask has an out-kernel
bool has_out_kernel(const Digraph& D, u32 mask) {
    if (mask == 0) return true;
    // Pick a vertex v in mask with min in-degree inside mask
    int best_v = -1, best_d = 100;
    u32 tmp = mask;
    while (tmp) {
        int v = __builtin_ctz(tmp);
        tmp &= tmp - 1;
        u32 cand = ((1u << v) | D.in[v]) & mask;
        int d = __builtin_popcount(cand);
        if (d < best_d) { best_d = d; best_v = v; if (d == 1) break; }
    }
    u32 cand = ((1u << best_v) | D.in[best_v]) & mask;
    // Try putting u in kernel
    while (cand) {
        int u = __builtin_ctz(cand);
        cand &= cand - 1;
        // Putting u in kernel removes u and N^+(u), and forbids N^-(u) from kernel
        // Wait: if we forbid N^-(u) from kernel, we must still dominate N^-(u)!
        // Simpler: standard recursive kernel search with (rem_to_dom, allowed_in_K)
        break;
    }
    // Use proper (undom, avail) DFS
    function<bool(u32, u32)> dfs = [&](u32 undom, u32 avail) -> bool {
        if (undom == 0) return true;
        int bv = -1, bd = 100;
        u32 t = undom;
        while (t) {
            int v = __builtin_ctz(t);
            t &= t - 1;
            u32 c = ((1u << v) | D.in[v]) & avail;
            int d = __builtin_popcount(c);
            if (d == 0) return false;
            if (d < bd) { bd = d; bv = v; if (d == 1) break; }
        }
        u32 c = ((1u << bv) | D.in[bv]) & avail;
        while (c) {
            int u = __builtin_ctz(c);
            c &= c - 1;
            u32 n_undom = undom & ~((1u << u) | D.out[u]);
            u32 n_avail = avail & ~((1u << u) | D.out[u] | D.in[u]);
            if (dfs(n_undom, n_avail)) return true;
            avail &= ~(1u << u);
        }
        return false;
    };
    return dfs(mask, mask);
}

// Check if D[mask] is out-kernel-perfect (for |mask| <= 10)
bool is_okp(const Digraph& D, u32 mask) {
    // Iterate all nonempty subsets of mask
    for (u32 sub = mask; sub > 0; sub = (sub - 1) & mask) {
        if (!has_out_kernel(D, sub)) return false;
    }
    return true;
}

struct QKEnum {
    const Digraph* D;
    u32 all_mask;
    u32 in2[32];
    vector<u32> qks, cov;
    int limit;

    void init(const Digraph& g, int lim = 100000) {
        D = &g;
        all_mask = (g.n == 32) ? ~0u : ((1u << g.n) - 1u);
        limit = lim;
        qks.clear(); cov.clear();
        for (int v = 0; v < g.n; ++v) {
            u32 m = (1u << v) | g.in[v];
            u32 t = g.in[v];
            while (t) { int u = __builtin_ctz(t); t &= t - 1; m |= g.in[u]; }
            in2[v] = m;
        }
        dfs(0, 0, 0, 0);
    }

    void dfs(u32 cur, u32 forb, u32 dom1, u32 dom2) {
        if ((int)qks.size() >= limit) return;
        if (dom2 == all_mask) {
            qks.push_back(cur);
            cov.push_back(dom1);
            u32 avail = all_mask & ~forb;
            while (avail) {
                int v = __builtin_ctz(avail);
                avail &= avail - 1;
                dfs(cur | (1u << v), forb | (1u << v) | D->out[v] | D->in[v],
                    dom1 | (1u << v) | D->out[v], all_mask);
                forb |= (1u << v);
                if ((int)qks.size() >= limit) return;
            }
            return;
        }
        u32 undom = all_mask & ~dom2;
        int best_cnt = 100;
        u32 best_cand = 0;
        u32 tmp = undom;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            u32 cand = in2[v] & ~forb;
            int cnt = __builtin_popcount(cand);
            if (cnt == 0) return;
            if (cnt < best_cnt) { best_cnt = cnt; best_cand = cand; if (cnt == 1) break; }
        }
        u32 c = best_cand;
        while (c) {
            int u = __builtin_ctz(c);
            c &= c - 1;
            u32 nforb = forb | (1u << u) | D->out[u] | D->in[u];
            u32 ndom1 = dom1 | (1u << u) | D->out[u];
            u32 ndom2 = dom2 | ndom1;
            u32 added = ndom1 & ~dom1;
            while (added) { int x = __builtin_ctz(added); added &= added - 1; ndom2 |= D->out[x]; }
            dfs(cur | (1u << u), nforb, ndom1, ndom2);
            forb |= (1u << u);
            if ((int)qks.size() >= limit) return;
        }
    }
};

struct Eval {
    int num_qks, disj_pairs, disj_cov, any_cov, max_disj_cov, max_any_cov;
    bool trunc;
};

Eval eval_graph(const Digraph& D, int lim = 10000) {
    QKEnum qe;
    qe.init(D, lim);
    int m = (int)qe.qks.size();
    u32 all_mask = (1u << D.n) - 1u;
    Eval e{m, 0, 0, 0, -1, -1, m >= lim};
    int cm = min(m, 2000);
    for (int i = 0; i < cm; ++i) {
        u32 q1 = qe.qks[i], c1 = qe.cov[i];
        int pc1 = __builtin_popcount(c1);
        if (pc1 > e.max_any_cov) e.max_any_cov = pc1;
        if (c1 == all_mask) e.any_cov++;
        for (int j = i + 1; j < cm; ++j) {
            u32 c12 = c1 | qe.cov[j];
            int pc = __builtin_popcount(c12);
            if (pc > e.max_any_cov) e.max_any_cov = pc;
            if (c12 == all_mask) e.any_cov++;
            if ((q1 & qe.qks[j]) == 0) {
                e.disj_pairs++;
                if (pc > e.max_disj_cov) e.max_disj_cov = pc;
                if (c12 == all_mask) e.disj_cov++;
            }
        }
    }
    return e;
}

mt19937_64 rng(42424242ULL);

// Build structured 5-chromatic undirected graphs
vector<pair<int,int>> grotzsch_edges() {
    // 11 vertices: 0..4 C5, 5..9 shadow of 0..4, 10 apex connected to 5..9
    vector<pair<int,int>> E;
    for (int i = 0; i < 5; ++i) {
        int j = (i + 1) % 5;
        E.push_back({i, j});
        E.push_back({i, 5 + j});
        E.push_back({j, 5 + i});
        E.push_back({5 + i, 10});
    }
    return E;
}

vector<pair<int,int>> chvatal_edges() {
    // 12 vertices, 24 edges, 4-regular, triangle-free, chi=4 (wait: Chvatal is 4-chromatic, let's still include!)
    // Actually let's build Clebsch (16v, 40e, chi=4) and Kneser KG(7,2) (21v, chi=5) and Mycielski(C5) (chi=4),
    // Wait: Grotzsch has chi=4! Mycielski(Grotzsch) has 23v and chi=5!
    // What about 5-chromatic graphs on <= 21 vertices?
    // 1. K_5 (5v), K_{2,2,2,2,2} (10v), etc.
    // 2. KG(7,2) (21v, 105e, chi=5)
    // 3. Join of C5 + C5 (10v, chi=6!) -> remove edges or C5 + K2 (7v, chi=5) -> wait C5+K2 is 5-chromatic!
    // 4. Complement of C7? C7_bar has 7v, alpha=2, chi=4.
    // 5. Complement of C9? 9v, alpha=2, chi=5!
    // 6. C5 + C5 minus a matching?
    vector<pair<int,int>> E;
    // Complement of C9 (9 vertices, 27 edges, chi=5!)
    for (int i = 0; i < 9; ++i)
        for (int j = i + 1; j < 9; ++j)
            if ((j - i) != 1 && (j - i) != 8) E.push_back({i, j});
    return E;
}

vector<pair<int,int>> kg72_edges() {
    // 21 vertices = pairs {a,b} in [0..6]
    vector<pair<int,int>> verts;
    for (int a = 0; a < 7; ++a)
        for (int b = a + 1; b < 7; ++b)
            verts.push_back({a, b});
    vector<pair<int,int>> E;
    for (int i = 0; i < 21; ++i) {
        for (int j = i + 1; j < 21; ++j) {
            if (verts[i].first != verts[j].first && verts[i].first != verts[j].second &&
                verts[i].second != verts[j].first && verts[i].second != verts[j].second) {
                E.push_back({i, j});
            }
        }
    }
    return E;
}

void sa_on_undirected(string name, int n, const vector<pair<int,int>>& E, int trials, int steps) {
    int best_disj_cov = 1e9;
    int best_any_cov = 1e9;
    for (int t = 0; t < trials; ++t) {
        Digraph D;
        D.clear(n);
        for (auto [u, v] : E) {
            if (rng() & 1) D.add_arc(u, v);
            else D.add_arc(v, u);
        }
        // Repair sources
        for (int v = 0; v < n; ++v) {
            if (D.in[v] == 0) {
                for (auto [a, b] : E) {
                    if (a == v || b == v) {
                        int u = (a == v ? b : a);
                        D.rem_arc(v, u);
                        D.add_arc(u, v);
                        break;
                    }
                }
            }
        }
        if (!D.source_free()) continue;
        auto sc = eval_graph(D, 4000);
        double cur = (sc.max_disj_cov < n) ? (-1000.0 + sc.max_disj_cov) : log(1.0 + sc.disj_cov);
        double temp = 1.0;
        for (int s = 0; s < steps; ++s) {
            auto [u, v] = E[rng() % E.size()];
            Digraph D2 = D;
            if (D2.has_arc(u, v)) { D2.rem_arc(u, v); D2.add_arc(v, u); }
            else { D2.rem_arc(v, u); D2.add_arc(u, v); }
            if (!D2.source_free()) continue;
            auto sc2 = eval_graph(D2, 4000);
            if (sc2.disj_cov == 0) {
                auto fsc = eval_graph(D2, 150000);
                if (fsc.disj_cov == 0 && !fsc.trunc) {
                    cout << "!!! COUNTEREXAMPLE [" << name << "] n=" << n
                         << " num_qks=" << fsc.num_qks << " disj_pairs=" << fsc.disj_pairs
                         << " disj_cov=" << fsc.disj_cov << " any_cov=" << fsc.any_cov
                         << " max_disj_cov=" << fsc.max_disj_cov << "/" << n << "\n";
                    cout << "arcs=[";
                    bool first = true;
                    for (int a = 0; a < n; ++a)
                        for (int b = 0; b < n; ++b)
                            if (D2.has_arc(a, b)) {
                                if (!first) cout << ",";
                                first = false;
                                cout << "(" << a << "," << b << ")";
                            }
                    cout << "]\n";
                    return;
                }
            }
            if (sc2.disj_cov < best_disj_cov) best_disj_cov = sc2.disj_cov;
            if (sc2.any_cov < best_any_cov) best_any_cov = sc2.any_cov;
            double v2 = (sc2.max_disj_cov < n) ? (-1000.0 + sc2.max_disj_cov) : log(1.0 + sc2.disj_cov);
            if (v2 <= cur || exp((cur - v2) / temp) > (double)(rng() % 10000) / 10000.0) {
                D = D2; cur = v2;
            }
            temp *= 0.994;
        }
    }
    cout << "[OK] " << name << " (n=" << n << ", m=" << E.size() << ") min_disj_cov_pairs=" << best_disj_cov
         << " min_any_cov_pairs=" << best_any_cov << "\n";
}

// Test general 2-KP digraphs: generate random OKP A1 (size m) and OKP A2 (size n-m) with digons allowed,
// and arbitrary cross-arcs!
void test_general_2kp(int n, int m, int trials) {
    int tested = 0, min_disj_cov = 1e9;
    u32 mask1 = (1u << m) - 1u;
    u32 mask2 = ((1u << n) - 1u) & ~mask1;
    uniform_real_distribution<double> U(0.0, 1.0);
    for (int t = 0; t < trials; ++t) {
        Digraph D;
        D.clear(n);
        // Generate A1 as a random OKP digraph (start with acyclic or odd-cycle-free or add digons until OKP)
        for (int i = 0; i < m; ++i)
            for (int j = 0; j < m; ++j)
                if (i != j && U(rng) < 0.45) D.add_arc(i, j);
        // If not OKP, add symmetric arcs or remove arcs? Faster: just reject if not OKP (for m<=6, fast!)
        if (!is_okp(D, mask1)) continue;
        for (int i = m; i < n; ++i)
            for (int j = m; j < n; ++j)
                if (i != j && U(rng) < 0.45) D.add_arc(i, j);
        if (!is_okp(D, mask2)) continue;
        for (int i = 0; i < m; ++i)
            for (int j = m; j < n; ++j) {
                if (U(rng) < 0.5) D.add_arc(i, j);
                if (U(rng) < 0.5) D.add_arc(j, i);
            }
        if (!D.source_free()) continue;
        tested++;
        auto sc = eval_graph(D, 20000);
        if (sc.disj_cov == 0) {
            auto fsc = eval_graph(D, 200000);
            if (fsc.disj_cov == 0) {
                cout << "!!! 2-KP COUNTEREXAMPLE n=" << n << " m=" << m
                     << " disj_pairs=" << fsc.disj_pairs << " max_disj_cov=" << fsc.max_disj_cov << "\n";
                return;
            }
        }
        if (sc.disj_cov < min_disj_cov) min_disj_cov = sc.disj_cov;
    }
    cout << "[OK] General 2-KP (digons) n=" << n << " (" << m << "+" << (n-m) << ") tested=" << tested
         << " min_disj_cov_pairs=" << min_disj_cov << "\n";
}

int main() {
    cout << "=== GENERAL 2-KP (with digons, arbitrary OKP parts) ===\n";
    test_general_2kp(8, 4, 2000);
    test_general_2kp(10, 5, 3000);
    test_general_2kp(12, 6, 4000);

    cout << "\n=== STRUCTURED 4-/5-CHROMATIC ORIENTATIONS (Disjoint Pair-Covering) ===\n";
    sa_on_undirected("Grotzsch (chi=4)", 11, grotzsch_edges(), 30, 400);
    sa_on_undirected("C9_bar (chi=5)", 9, chvatal_edges(), 60, 600);
    sa_on_undirected("KG(7,2) (chi=5)", 21, kg72_edges(), 10, 80);

    // Also C_7_bar + K_1? (8v, chi=5)
    vector<pair<int,int>> c7b_k1;
    for (int i = 0; i < 7; ++i) {
        c7b_k1.push_back({i, 7});
        for (int j = i + 1; j < 7; ++j)
            if ((j - i) != 1 && (j - i) != 6) c7b_k1.push_back({i, j});
    }
    sa_on_undirected("C7_bar + K1 (chi=5)", 8, c7b_k1, 60, 600);

    // Also K_{2,2,2,2,2} (10v, chi=5)
    vector<pair<int,int>> k22222;
    for (int i = 0; i < 10; ++i)
        for (int j = i + 1; j < 10; ++j)
            if ((i % 5) != (j % 5)) k22222.push_back({i, j});
    sa_on_undirected("K_{2,2,2,2,2} (chi=5)", 10, k22222, 60, 600);

    // Also K_{3,3,3,3,3} (15v, chi=5)
    vector<pair<int,int>> k33333;
    for (int i = 0; i < 15; ++i)
        for (int j = i + 1; j < 15; ++j)
            if ((i % 5) != (j % 5)) k33333.push_back({i, j});
    sa_on_undirected("K_{3,3,3,3,3} (chi=5)", 15, k33333, 20, 150);

    return 0;
}
