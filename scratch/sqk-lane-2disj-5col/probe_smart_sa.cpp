#include <bits/stdc++.h>
using namespace std;

using u32 = uint32_t;
using u64 = uint64_t;

struct Digraph {
    int n;
    u32 out[32]{};
    u32 in[32]{};
    void clear(int N) {
        n = N;
        for (int i = 0; i < 32; ++i) out[i] = in[i] = 0;
    }
    inline void add_arc(int u, int v) {
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    inline void rem_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    inline bool has_arc(int u, int v) const {
        return (out[u] >> v) & 1u;
    }
    bool source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
};

struct QKEnum {
    const Digraph* D;
    u32 all_mask;
    u32 in2[32];
    vector<u32> qks;
    vector<u32> cov;
    int limit;

    void init(const Digraph& g, int lim = 200000) {
        D = &g;
        all_mask = (g.n == 32) ? ~0u : ((1u << g.n) - 1u);
        limit = lim;
        qks.clear();
        cov.clear();
        for (int v = 0; v < g.n; ++v) {
            u32 m = (1u << v) | g.in[v];
            u32 t = g.in[v];
            while (t) {
                int u = __builtin_ctz(t);
                t &= t - 1;
                m |= g.in[u];
            }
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
                u32 nforb = forb | (1u << v) | D->out[v] | D->in[v];
                u32 ndom1 = dom1 | (1u << v) | D->out[v];
                dfs(cur | (1u << v), nforb, ndom1, all_mask);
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
            if (cnt < best_cnt) {
                best_cnt = cnt;
                best_cand = cand;
                if (cnt == 1) break;
            }
        }
        u32 c = best_cand;
        while (c) {
            int u = __builtin_ctz(c);
            c &= c - 1;
            u32 nforb = forb | (1u << u) | D->out[u] | D->in[u];
            u32 ndom1 = dom1 | (1u << u) | D->out[u];
            u32 ndom2 = dom2 | ndom1;
            u32 added = ndom1 & ~dom1;
            while (added) {
                int x = __builtin_ctz(added);
                added &= added - 1;
                ndom2 |= D->out[x];
            }
            dfs(cur | (1u << u), nforb, ndom1, ndom2);
            forb |= (1u << u);
            if ((int)qks.size() >= limit) return;
        }
    }
};

struct Score {
    int num_qks;
    int disj_pairs;
    int disj_cov_pairs;
    int any_cov_pairs;
    int max_disj_cov;
    int max_any_cov;
    bool truncated;
};

Score evaluate(const Digraph& D, int lim = 12000) {
    QKEnum qe;
    qe.init(D, lim);
    int m = (int)qe.qks.size();
    u32 all_mask = (1u << D.n) - 1u;
    Score sc{m, 0, 0, 0, -1, -1, m >= lim};
    int cm = min(m, 1500);
    for (int i = 0; i < cm; ++i) {
        u32 q1 = qe.qks[i], c1 = qe.cov[i];
        if (c1 == all_mask) sc.any_cov_pairs++;
        int pc1 = __builtin_popcount(c1);
        if (pc1 > sc.max_any_cov) sc.max_any_cov = pc1;
        for (int j = i + 1; j < cm; ++j) {
            u32 c12 = c1 | qe.cov[j];
            int pc = __builtin_popcount(c12);
            if (pc > sc.max_any_cov) sc.max_any_cov = pc;
            if (c12 == all_mask) sc.any_cov_pairs++;
            if ((q1 & qe.qks[j]) == 0) {
                sc.disj_pairs++;
                if (pc > sc.max_disj_cov) sc.max_disj_cov = pc;
                if (c12 == all_mask) sc.disj_cov_pairs++;
            }
        }
    }
    return sc;
}

mt19937_64 rng(987654321ULL);

Digraph gen_kcol(int n, int k, double p_arc, bool allow_digons, bool require_sf) {
    Digraph D;
    D.clear(n);
    uniform_real_distribution<double> U(0.0, 1.0);
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            if ((i % k) == (j % k)) continue;
            if (allow_digons) {
                if (U(rng) < p_arc) D.add_arc(i, j);
                if (U(rng) < p_arc) D.add_arc(j, i);
            } else {
                if (U(rng) < p_arc) {
                    if (rng() & 1) D.add_arc(i, j);
                    else D.add_arc(j, i);
                }
            }
        }
    }
    if (require_sf) {
        for (int v = 0; v < n; ++v) {
            if (D.in[v] == 0) {
                vector<int> cand;
                for (int u = 0; u < n; ++u) if ((u % k) != (v % k)) cand.push_back(u);
                int u = cand[rng() % cand.size()];
                if (!allow_digons && D.has_arc(v, u)) D.rem_arc(v, u);
                D.add_arc(u, v);
            }
        }
    }
    return D;
}

Digraph gen_2acyc(int n, int m, double p_in, double p_cross, bool allow_digons) {
    Digraph D;
    D.clear(n);
    uniform_real_distribution<double> U(0.0, 1.0);
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j)
            if (U(rng) < p_in) D.add_arc(i, j);
    for (int i = m; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            if (U(rng) < p_in) D.add_arc(i, j);
    for (int i = 0; i < m; ++i) {
        for (int j = m; j < n; ++j) {
            if (allow_digons) {
                if (U(rng) < p_cross) D.add_arc(i, j);
                if (U(rng) < p_cross) D.add_arc(j, i);
            } else {
                if (U(rng) < p_cross) {
                    if (rng() & 1) D.add_arc(i, j);
                    else D.add_arc(j, i);
                }
            }
        }
    }
    for (int v = 0; v < n; ++v) {
        if (D.in[v] == 0) {
            int u = (v < m) ? (m + rng() % (n - m)) : (rng() % m);
            if (!allow_digons && D.has_arc(v, u)) D.rem_arc(v, u);
            D.add_arc(u, v);
        }
    }
    return D;
}

void print_graph(const Digraph& D) {
    cout << "n=" << D.n << " arcs=[";
    bool first = true;
    for (int u = 0; u < D.n; ++u)
        for (int v = 0; v < D.n; ++v)
            if (D.has_arc(u, v)) {
                if (!first) cout << ",";
                first = false;
                cout << "(" << u << "," << v << ")";
            }
    cout << "]\n";
}

// mode 0: Disjoint Pair-Covering (target: disj_cov_pairs == 0)
// mode 1: Pair-Covering (target: any_cov_pairs == 0)
// mode 2: Two Disjoint QKs (target: disj_pairs == 0)
double obj_val(const Score& sc, int n, int mode) {
    if (mode == 0) {
        if (sc.max_disj_cov < n) return -1000.0 + sc.max_disj_cov;
        return log(1.0 + sc.disj_cov_pairs);
    } else if (mode == 1) {
        if (sc.max_any_cov < n) return -1000.0 + sc.max_any_cov;
        return log(1.0 + sc.any_cov_pairs);
    } else {
        if (sc.disj_pairs == 0) return -1000.0;
        return log(1.0 + sc.disj_pairs);
    }
}

void run_smooth_sa(string label, int n, int param, bool is_2acyc, bool allow_digons, bool require_sf, int mode, int trials, int steps) {
    int best_pairs = 1e9;
    int best_cov = n;
    for (int t = 0; t < trials; ++t) {
        Digraph D = is_2acyc ? gen_2acyc(n, param, 0.7, 0.7, allow_digons)
                             : gen_kcol(n, param, 0.85, allow_digons, require_sf);
        if (require_sf && !D.source_free()) continue;
        auto sc = evaluate(D, 4000);
        double cur = obj_val(sc, n, mode);
        double temp = 1.0;
        for (int s = 0; s < steps; ++s) {
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            if (!is_2acyc && (u % param) == (v % param)) continue;
            if (is_2acyc && ((u < param) == (v < param)) && u > v) swap(u, v);
            Digraph D2 = D;
            if (allow_digons) {
                if (D2.has_arc(u, v)) D2.rem_arc(u, v);
                else D2.add_arc(u, v);
            } else {
                if (D2.has_arc(u, v)) {
                    if (rng() % 3 != 0) { D2.rem_arc(u, v); D2.add_arc(v, u); }
                    else D2.rem_arc(u, v);
                } else if (D2.has_arc(v, u)) {
                    if (rng() % 3 != 0) { D2.rem_arc(v, u); D2.add_arc(u, v); }
                    else D2.rem_arc(v, u);
                } else {
                    D2.add_arc(u, v);
                }
                if (is_2acyc && ((u < param) == (v < param)) && D2.has_arc(v, u)) {
                    D2.rem_arc(v, u);
                }
            }
            if (require_sf && !D2.source_free()) continue;
            auto sc2 = evaluate(D2, 4000);
            int p2 = (mode == 0) ? sc2.disj_cov_pairs : (mode == 1 ? sc2.any_cov_pairs : sc2.disj_pairs);
            if (p2 == 0) {
                // Full verify!
                auto fsc = evaluate(D2, 200000);
                int fp = (mode == 0) ? fsc.disj_cov_pairs : (mode == 1 ? fsc.any_cov_pairs : fsc.disj_pairs);
                if (fp == 0 && !fsc.truncated) {
                    cout << "!!! COUNTEREXAMPLE [" << label << "] n=" << n
                         << " num_qks=" << fsc.num_qks
                         << " disj_pairs=" << fsc.disj_pairs
                         << " disj_cov_pairs=" << fsc.disj_cov_pairs
                         << " any_cov_pairs=" << fsc.any_cov_pairs
                         << " max_disj_cov=" << fsc.max_disj_cov << "/" << n
                         << " max_any_cov=" << fsc.max_any_cov << "/" << n << "\n";
                    print_graph(D2);
                    return;
                }
            }
            if (p2 < best_pairs) best_pairs = p2;
            double v2 = obj_val(sc2, n, mode);
            if (v2 <= cur || exp((cur - v2) / temp) > (double)(rng() % 10000) / 10000.0) {
                D = D2;
                cur = v2;
            }
            temp *= 0.995;
        }
    }
    cout << "[OK] " << label << " n=" << n << " min_valid_pairs=" << best_pairs << "\n";
}

int main() {
    cout << "=== SMOOTH SA: TARGET 1 (4-col & 2-acyc Disjoint Pair-Covering) ===\n";
    for (int n : {6, 8, 10, 12, 14}) {
        run_smooth_sa("4-col ori sf DisjPC", n, 4, false, false, true, 0, 30, 500);
        run_smooth_sa("2-acyc ori sf DisjPC", n, n/2, true, false, true, 0, 30, 500);
    }
    for (int n : {6, 8, 10, 12}) {
        run_smooth_sa("4-col dig sf DisjPC", n, 4, false, true, true, 0, 20, 400);
        run_smooth_sa("2-acyc dig sf DisjPC", n, n/2, true, true, true, 0, 20, 400);
    }
    cout << "\n=== SMOOTH SA: TARGET 2 (5-col & 6-col DisjPC & PC) ===\n";
    for (int n : {7, 8, 9, 10, 11, 12, 14}) {
        run_smooth_sa("5-col ori sf DisjPC", n, 5, false, false, true, 0, 40, 600);
        run_smooth_sa("5-col ori ANY PC", n, 5, false, false, false, 1, 30, 500);
        run_smooth_sa("6-col ori sf DisjPC", n, 6, false, false, true, 0, 40, 600);
    }
    return 0;
}
