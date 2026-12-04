#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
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
    int d_out(int u) const { return __builtin_popcountll(out[u]); }
    int d_in(int u) const { return __builtin_popcountll(in[u]); }
};

struct VStat { int s_sz, e_sz, d_out, d_in; bool v_in; int m_str, m_t1; };

vector<VStat> compute_stats(const Digraph& g) {
    int n = g.n;
    uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    vector<VStat> st(n);
    for (int v = 0; v < n; ++v) {
        st[v].d_out = g.d_out(v);
        st[v].d_in = g.d_in(v);
        uint64_t np = g.out[v] | (1ULL << v);
        uint64_t R = all & ~np;
        uint64_t S = 0, rem = R;
        while (rem) {
            int u = __builtin_ctzll(rem); rem &= rem - 1;
            if ((g.in[u] & ~np) == 0) S |= (1ULL << u);
        }
        uint64_t nps = 0, srem = S;
        while (srem) {
            int u = __builtin_ctzll(srem); srem &= srem - 1;
            nps |= g.out[u];
        }
        bool vin = (nps >> v) & 1ULL;
        uint64_t E = (g.out[v] | nps) & ~(1ULL << v);
        st[v].s_sz = __builtin_popcountll(S);
        st[v].e_sz = __builtin_popcountll(E);
        st[v].v_in = vin;
        st[v].m_str = st[v].e_sz - st[v].s_sz - 1;
        st[v].m_t1 = st[v].e_sz - st[v].s_sz - 1 + (vin ? 2 : 0);
    }
    return st;
}

// Part 1: Attack SEL1 (argmin |S(v)| - d+(v)) pushing Delta* UP while minimizing m_t1
void attack_sel1(const string& name, bool oriented, int min_dout, uint64_t seed) {
    mt19937_64 rng(seed);
    int best_m = 1e9, best_delta = -1e9, max_delta = -1e9;
    Digraph best_g;
    long long evals = 0;
    vector<int> ns = {6, 8, 9, 10, 12, 15, 18, 21, 24, 30};

    auto eval = [&](const Digraph& g, int& out_wm, int& out_dstar) {
        auto st = compute_stats(g);
        int dstar = 1e9;
        for (int v = 0; v < g.n; ++v) dstar = min(dstar, st[v].s_sz - st[v].d_out);
        int wm = 1e9, sum = 0, cnt = 0;
        for (int v = 0; v < g.n; ++v) {
            if (st[v].s_sz - st[v].d_out == dstar) {
                wm = min(wm, st[v].m_t1);
                sum += st[v].m_t1;
                cnt++;
            }
        }
        out_wm = wm; out_dstar = dstar;
        return wm * 100.0 + (double)sum / cnt - dstar * 10.0;
    };

    for (int n : ns) {
        for (int r = 0; r < 20; ++r) {
            Digraph g(n);
            for (int i = 0; i < n; ++i) {
                g.add_arc(i, (i + 1) % n);
                g.add_arc(i, (i + 2) % n);
                if (min_dout == 3 || (rng() & 1)) {
                    int j = (i + 3) % n;
                    if (j != i && !g.has_arc(i, j) && (!oriented || !g.has_arc(j, i))) g.add_arc(i, j);
                }
            }
            int wm, ds;
            double cur = eval(g, wm, ds); evals++;
            if (ds > max_delta) max_delta = ds;
            if (wm < best_m || (wm == best_m && ds > best_delta)) { best_m = wm; best_delta = ds; best_g = g; }

            for (int step = 0; step < 4000; ++step) {
                double T = 5.0 * pow(0.01, (double)step / 4000.0);
                Digraph ng = g;
                int mv = rng() % 3;
                bool ok = false;
                if (mv == 0 && min_dout < 3) {
                    int u = rng() % n, v = rng() % n;
                    if (u != v) {
                        if (ng.has_arc(u, v)) {
                            if (ng.d_out(u) > min_dout && ng.d_in(v) > 1) { ng.del_arc(u, v); ok = true; }
                        } else {
                            if (ng.d_out(u) < 3 && (!oriented || !ng.has_arc(v, u))) { ng.add_arc(u, v); ok = true; }
                        }
                    }
                } else if (mv == 1) {
                    int u = rng() % n;
                    uint64_t m = ng.out[u]; int k = rng() % ng.d_out(u), v = -1;
                    while (m) { int b = __builtin_ctzll(m); m &= m - 1; if (k-- == 0) { v = b; break; } }
                    int w = rng() % n;
                    if (v != -1 && w != u && w != v && !ng.has_arc(u, w) &&
                        (!oriented || !ng.has_arc(w, u)) && ng.d_in(v) > 1) {
                        ng.del_arc(u, v); ng.add_arc(u, w); ok = true;
                    }
                } else {
                    int u = rng() % n, x = rng() % n;
                    if (u != x) {
                        auto pick = [&](int a) {
                            uint64_t m = ng.out[a]; int k = rng() % ng.d_out(a);
                            while (m) { int b = __builtin_ctzll(m); m &= m - 1; if (k-- == 0) return b; }
                            return -1;
                        };
                        int v = pick(u), y = pick(x);
                        if (v != -1 && y != -1 && v != y && u != y && x != v &&
                            !ng.has_arc(u, y) && !ng.has_arc(x, v) &&
                            (!oriented || (!ng.has_arc(y, u) && !ng.has_arc(v, x)))) {
                            ng.del_arc(u, v); ng.del_arc(x, y);
                            ng.add_arc(u, y); ng.add_arc(x, v); ok = true;
                        }
                    }
                }
                if (!ok) continue;
                int nwm, nds;
                double nv = eval(ng, nwm, nds); evals++;
                if (nds > max_delta) max_delta = nds;
                if (nv <= cur || uniform_real_distribution<double>(0, 1)(rng) < exp((cur - nv) / T)) {
                    g = std::move(ng); cur = nv;
                    if (nwm < best_m || (nwm == best_m && nds > best_delta)) {
                        best_m = nwm; best_delta = nds; best_g = g;
                    }
                }
            }
        }
    }
    cout << "[" << name << "] evals=" << evals << " best_m_t1=" << best_m
         << " (at Delta*=" << best_delta << ", n=" << best_g.n << ") max_Delta*=" << max_delta << "\n";
    if (best_m < 0) {
        auto st = compute_stats(best_g);
        for (int v = 0; v < best_g.n; ++v) {
            cout << "  " << v << " (d-=" << st[v].d_in << ", d+=" << st[v].d_out
                 << ", |S|=" << st[v].s_sz << ", |E|=" << st[v].e_sz
                 << ", vin=" << st[v].v_in << ", m_t1=" << st[v].m_t1 << "):";
            for (int u = 0; u < best_g.n; ++u) if (best_g.has_arc(v, u)) cout << " " << u;
            cout << "\n";
        }
    }
}

// Part 2: Check if every Delta^- <= 2 (and 2-acyclic / 4-colorable) source-free digraph has
// TWO DISJOINT QKs Q1, Q2 with N^+[Q1] U N^+[Q2] = V!
bool has_two_disj_covering_qks(const Digraph& g) {
    int n = g.n;
    uint64_t all = (1ULL << n) - 1ULL;
    vector<uint64_t> n2(n, 0), adj(n, 0);
    for (int v = 0; v < n; ++v) {
        uint64_t np = g.out[v] | (1ULL << v);
        uint64_t r2 = np, m = g.out[v];
        while (m) { int u = __builtin_ctzll(m); m &= m - 1; r2 |= g.out[u]; }
        n2[v] = r2;
        adj[v] = g.out[v] | g.in[v] | (1ULL << v);
    }
    vector<uint64_t> suf(n + 1, 0);
    for (int v = n - 1; v >= 0; --v) suf[v] = suf[v + 1] | n2[v];
    vector<pair<uint64_t, uint64_t>> qks; // (qmask, np_mask)
    function<void(uint64_t, uint64_t, uint64_t, uint64_t, int)> dfs =
        [&](uint64_t qm, uint64_t forb, uint64_t c2, uint64_t npm, int sv) {
        if (qks.size() >= 6000) return;
        if (c2 == all) qks.push_back({qm, npm});
        if ((c2 | suf[sv]) != all) return;
        for (int v = sv; v < n; ++v) {
            if ((forb >> v) & 1ULL) continue;
            dfs(qm | (1ULL << v), forb | adj[v], c2 | n2[v], npm | g.out[v] | (1ULL << v), v + 1);
        }
    };
    dfs(0, 0, 0, 0, 0);
    for (size_t i = 0; i < qks.size(); ++i)
        for (size_t j = i; j < qks.size(); ++j)
            if ((qks[i].first & qks[j].first) == 0 && (qks[i].second | qks[j].second) == all)
                return true;
    return false;
}

void test_2okp_disj_cover() {
    mt19937_64 rng(1234);
    int tested = 0, fails = 0;
    // 1. Random Delta^- <= 2 source-free (digons & sinks allowed)
    for (int n : {4, 5, 6, 7, 8, 9, 10, 11}) {
        for (int t = 0; t < 200; ++t) {
            Digraph g(n);
            for (int v = 0; v < n; ++v) {
                int din = 1 + (rng() % 2);
                int tries = 0;
                while (g.d_in(v) < din && tries < 40) {
                    tries++;
                    int u = rng() % n;
                    if (u != v && !g.has_arc(u, v)) g.add_arc(u, v);
                }
            }
            tested++;
            if (!has_two_disj_covering_qks(g)) {
                fails++;
                if (fails <= 2) {
                    cout << "2DISJ_COVER FAIL (Delta^-<=2, n=" << n << ")\n";
                    for (int u = 0; u < n; ++u) {
                        cout << "  " << u << ":";
                        for (int v = 0; v < n; ++v) if (g.has_arc(u, v)) cout << " " << v;
                        cout << "\n";
                    }
                }
            }
        }
    }
    cout << "[DELTA_IN_LE2_2DISJ_COVER] tested=" << tested << " fails=" << fails << "\n";

    // 2. Random 2-acyclic source-free (V = A1 U A2 acyclic, digons allowed between A1,A2)
    tested = 0; fails = 0;
    for (int n : {5, 6, 7, 8, 9, 10}) {
        for (int t = 0; t < 200; ++t) {
            Digraph g(n);
            int split = n / 2;
            // Acyclic inside [0..split-1] and [split..n-1]
            for (int i = 0; i < split; ++i)
                for (int j = i + 1; j < split; ++j)
                    if (rng() % 3 == 0) g.add_arc(i, j);
            for (int i = split; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (rng() % 3 == 0) g.add_arc(i, j);
            // Arbitrary arcs between A1 and A2
            for (int i = 0; i < split; ++i)
                for (int j = split; j < n; ++j) {
                    if (rng() % 3 == 0) g.add_arc(i, j);
                    if (rng() % 3 == 0) g.add_arc(j, i);
                }
            // Ensure source-free
            for (int v = 0; v < n; ++v) if (g.d_in(v) == 0) {
                int u = (v < split) ? (split + rng() % (n - split)) : (rng() % split);
                g.add_arc(u, v);
            }
            tested++;
            if (!has_two_disj_covering_qks(g)) {
                fails++;
                if (fails <= 2) {
                    cout << "2DISJ_COVER FAIL (2-acyclic, n=" << n << ")\n";
                    for (int u = 0; u < n; ++u) {
                        cout << "  " << u << ":";
                        for (int v = 0; v < n; ++v) if (g.has_arc(u, v)) cout << " " << v;
                        cout << "\n";
                    }
                }
            }
        }
    }
    cout << "[2ACYCLIC_2DISJ_COVER] tested=" << tested << " fails=" << fails << "\n";
}

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    attack_sel1("SEL1_DEEP_ORI_d23", true,  2, 1001);
    attack_sel1("SEL1_DEEP_DIG_d23", false, 2, 1002);
    attack_sel1("SEL1_DEEP_ORI_3REG", true,  3, 1003);
    attack_sel1("SEL1_DEEP_DIG_3REG", false, 3, 1004);
    test_2okp_disj_cover();
    return 0;
}
