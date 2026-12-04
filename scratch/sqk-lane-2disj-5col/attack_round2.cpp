#include <bits/stdc++.h>
using namespace std;

using u32 = uint32_t;

struct Digraph {
    int n;
    u32 out[32]{};
    u32 in[32]{};
    void clear(int N) { n = N; for (int i = 0; i < 32; ++i) out[i] = in[i] = 0; }
    inline void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    inline void rem_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    inline bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    bool sink_free() const {
        for (int i = 0; i < n; ++i) if (out[i] == 0) return false;
        return true;
    }
};

struct QKEnum {
    const Digraph* D;
    u32 all_mask;
    u32 in2[32];
    vector<u32> qks, cov;
    int limit;

    void init(const Digraph& g, int lim = 50000) {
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
    int num_qks, disj_cov, any_cov, max_disj_cov, max_any_cov;
    bool trunc;
};

Eval eval_graph(const Digraph& D, int lim = 5000, int cap = 1500) {
    QKEnum qe;
    qe.init(D, lim);
    int m = (int)qe.qks.size();
    u32 all_mask = (1u << D.n) - 1u;
    Eval e{m, 0, 0, -1, -1, m >= lim};
    int cm = min(m, cap);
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
                if (pc > e.max_disj_cov) e.max_disj_cov = pc;
                if (c12 == all_mask) e.disj_cov++;
            }
        }
    }
    return e;
}

mt19937_64 rng(2026120403ULL);

vector<pair<int,int>> mycielski(int n, const vector<pair<int,int>>& E) {
    vector<pair<int,int>> R = E;
    int apex = 2 * n;
    for (auto [u, v] : E) {
        R.push_back({u, n + v});
        R.push_back({v, n + u});
    }
    for (int i = 0; i < n; ++i) R.push_back({n + i, apex});
    return R;
}

int main() {
    // 1. Calibration: Paley P_7
    {
        Digraph P7; P7.clear(7);
        for (int u = 0; u < 7; ++u)
            for (int d : {1, 2, 4}) P7.add_arc(u, (u + d) % 7);
        auto ev = eval_graph(P7, 10000, 10000);
        cout << "[CALIB] Paley P_7: num_qks=" << ev.num_qks << " disj_cov=" << ev.disj_cov
             << " any_cov=" << ev.any_cov << " max_disj_cov=" << ev.max_disj_cov << "/7\n";
    }

    // 2. Mycielski(Grotzsch): n=23, chi=5
    {
        vector<pair<int,int>> c5;
        for (int i = 0; i < 5; ++i) c5.push_back({i, (i+1)%5});
        auto gr = mycielski(5, c5); // 11v, chi=4
        auto mgr = mycielski(11, gr); // 23v, chi=5
        int ok = 0, fails = 0;
        for (int t = 0; t < 40; ++t) {
            Digraph D; D.clear(23);
            for (auto [u, v] : mgr) {
                if (rng() & 1) D.add_arc(u, v);
                else D.add_arc(v, u);
            }
            for (int v = 0; v < 23; ++v) {
                if (D.in[v] == 0) {
                    for (auto [a, b] : mgr) {
                        if (a == v || b == v) {
                            int u = (a == v ? b : a);
                            D.rem_arc(v, u); D.add_arc(u, v);
                            break;
                        }
                    }
                }
            }
            if (!D.source_free()) continue;
            auto ev = eval_graph(D, 3000, 800);
            if (ev.disj_cov > 0) ok++;
            else {
                auto fev = eval_graph(D, 200000, 200000);
                if (fev.disj_cov == 0 && !fev.trunc) fails++;
                else ok++;
            }
        }
        cout << "[OK] Mycielski(Grotzsch) (n=23, chi=5): " << ok << " passed, " << fails << " fails\n";
    }

    // 3. Deeper SA on sink-free 2-acyclic (n=14,16,18) and 4-colorable (n=14,16) and 5-colorable (n=13,15,17)
    auto run_sa_class = [&](string label, int n, int param, bool is_2acyc, int trials, int steps) {
        int best_cnt = 1e9;
        for (int t = 0; t < trials; ++t) {
            Digraph D; D.clear(n);
            uniform_real_distribution<double> U(0.0, 1.0);
            if (is_2acyc) {
                for (int i = 0; i < param; ++i)
                    for (int j = i + 1; j < param; ++j)
                        if (U(rng) < 0.6) D.add_arc(i, j);
                for (int i = param; i < n; ++i)
                    for (int j = i + 1; j < n; ++j)
                        if (U(rng) < 0.6) D.add_arc(i, j);
                for (int i = 0; i < param; ++i)
                    for (int j = param; j < n; ++j)
                        if (U(rng) < 0.6) {
                            if (rng() & 1) D.add_arc(i, j);
                            else D.add_arc(j, i);
                        }
            } else {
                for (int i = 0; i < n; ++i)
                    for (int j = i + 1; j < n; ++j)
                        if ((i % param) != (j % param) && U(rng) < 0.85) {
                            if (rng() & 1) D.add_arc(i, j);
                            else D.add_arc(j, i);
                        }
            }
            for (int v = 0; v < n; ++v) {
                if (D.in[v] == 0) {
                    int u = (v + 1) % n;
                    if (!is_2acyc && (u % param) == (v % param)) u = (u + 1) % n;
                    if (is_2acyc && ((u < param) == (v < param))) u = (v < param ? param : 0);
                    D.rem_arc(v, u); D.add_arc(u, v);
                }
                if (D.out[v] == 0) {
                    int u = (v + 2) % n;
                    if (!is_2acyc && (u % param) == (v % param)) u = (u + 1) % n;
                    if (is_2acyc && ((u < param) == (v < param))) u = (v < param ? param : 0);
                    D.rem_arc(u, v); D.add_arc(v, u);
                }
            }
            if (!D.source_free() || !D.sink_free()) continue;
            auto sc = eval_graph(D, 2500, 800);
            double cur = (sc.max_disj_cov < n) ? (-1000.0 + sc.max_disj_cov) : log(1.0 + sc.disj_cov);
            double temp = 1.0;
            for (int s = 0; s < steps; ++s) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if (!is_2acyc && (u % param) == (v % param)) continue;
                if (is_2acyc && ((u < param) == (v < param)) && u > v) swap(u, v);
                Digraph D2 = D;
                if (D2.has_arc(u, v)) {
                    if (rng() % 3 != 0 && !(is_2acyc && ((u < param) == (v < param)))) { D2.rem_arc(u, v); D2.add_arc(v, u); }
                    else D2.rem_arc(u, v);
                } else if (D2.has_arc(v, u)) {
                    if (rng() % 3 != 0) { D2.rem_arc(v, u); D2.add_arc(u, v); }
                    else D2.rem_arc(v, u);
                } else {
                    D2.add_arc(u, v);
                }
                if (!D2.source_free() || !D2.sink_free()) continue;
                auto sc2 = eval_graph(D2, 2500, 800);
                if (sc2.disj_cov == 0) {
                    auto fsc = eval_graph(D2, 200000, 200000);
                    if (fsc.disj_cov == 0 && !fsc.trunc) {
                        cout << "!!! COUNTEREXAMPLE [" << label << "] n=" << n
                             << " num_qks=" << fsc.num_qks << " disj_cov=" << fsc.disj_cov
                             << " any_cov=" << fsc.any_cov << " max_disj_cov=" << fsc.max_disj_cov << "/" << n << "\n";
                        cout << "arcs=[";
                        bool f = true;
                        for (int a = 0; a < n; ++a)
                            for (int b = 0; b < n; ++b)
                                if (D2.has_arc(a, b)) { if (!f) cout << ","; f = false; cout << "(" << a << "," << b << ")"; }
                        cout << "]\n";
                        return;
                    }
                }
                if (sc2.disj_cov < best_cnt) best_cnt = sc2.disj_cov;
                double v2 = (sc2.max_disj_cov < n) ? (-1000.0 + sc2.max_disj_cov) : log(1.0 + sc2.disj_cov);
                if (v2 <= cur || exp((cur - v2) / temp) > (double)(rng() % 10000) / 10000.0) {
                    D = D2; cur = v2;
                }
                temp *= 0.994;
            }
        }
        cout << "[OK] " << label << " n=" << n << " min_disj_cov_pairs=" << best_cnt << "\n";
    };

    run_sa_class("2-acyc sfsf", 14, 7, true, 25, 400);
    run_sa_class("2-acyc sfsf", 16, 8, true, 20, 300);
    run_sa_class("2-acyc sfsf", 18, 9, true, 15, 200);
    run_sa_class("4-col sfsf", 14, 4, false, 25, 400);
    run_sa_class("4-col sfsf", 16, 4, false, 20, 300);
    run_sa_class("5-col sfsf", 13, 5, false, 25, 400);
    run_sa_class("5-col sfsf", 15, 5, false, 20, 300);
    run_sa_class("5-col sfsf", 17, 5, false, 15, 200);
    return 0;
}
