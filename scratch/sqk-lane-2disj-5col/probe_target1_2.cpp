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

// Enumerate all quasi-kernels (stored as bitmasks) up to a cap, or all of them
// Actually, for n <= 20, enumerating all maximal or all QKs via branching on independent sets + 2-dom check.
// Even better: branch on vertices, maintaining:
//   cur: chosen independent set
//   forb: vertices adjacent (in or out) to cur, or already decided
//   dom1: cur | N^+(cur)
//   dom2: dom1 | N^+(dom1)
// Prune if there is a vertex v not in dom2 whose in-neighbors and distance-2-in-neighbors are all forbidden?
// For n <= 18, simple independent set enumeration with pruning is very fast when graph is moderately dense,
// and for sparser graphs we can just enumerate QKs by picking a vertex not in dom2 and branching on its closed 2-in-neighborhood!
struct QKEnum {
    const Digraph* D;
    u32 all_mask;
    u32 in2[32]; // closed 2-in-neighborhood of v: {v} U N^-(v) U N^-(N^-(v))
    vector<u32> qks;
    vector<u32> cov; // N^+[Q] for each Q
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
            // Can we extend cur? Usually smaller QKs have smaller dom1, larger QKs have larger dom1.
            // WAIT: for Pair-Covering, LARGER QKs have LARGER dom1! So we MUST continue extending cur!
            u32 avail = all_mask & ~forb;
            while (avail) {
                int v = __builtin_ctz(avail);
                avail &= avail - 1;
                u32 nforb = forb | (1u << v) | D->out[v] | D->in[v];
                u32 ndom1 = dom1 | (1u << v) | D->out[v];
                dfs(cur | (1u << v), nforb, ndom1, all_mask);
                forb |= (1u << v); // exclude v in remaining branches
                if ((int)qks.size() >= limit) return;
            }
            return;
        }
        // Pick an undominated vertex with minimum available candidates in in2[v]
        u32 undom = all_mask & ~dom2;
        int best_v = -1, best_cnt = 100;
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
                best_v = v;
                best_cand = cand;
                if (cnt == 1) break;
            }
        }
        // Branch on candidates in best_cand
        u32 c = best_cand;
        while (c) {
            int u = __builtin_ctz(c);
            c &= c - 1;
            u32 nforb = forb | (1u << u) | D->out[u] | D->in[u];
            u32 ndom1 = dom1 | (1u << u) | D->out[u];
            u32 ndom2 = dom2 | ndom1;
            // update dom2 with N^+(new dom1)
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

struct EvalResult {
    int num_qks;
    bool has_2disj;
    int best_disj_cov; // max |N^+[Q1] U N^+[Q2]| over Q1 & Q2 == 0
    int best_any_cov;  // max |N^+[Q1] U N^+[Q2]| over all Q1, Q2
};

EvalResult evaluate(const Digraph& D, int lim = 50000) {
    QKEnum qe;
    qe.init(D, lim);
    int m = (int)qe.qks.size();
    EvalResult res{m, false, -1, -1};
    // Deduplicate by (qk, cov)? qks are already unique.
    // Fast check: if m is large, we can still check pairs, or cap at 2000 for SA speed.
    int check_m = min(m, 3000);
    for (int i = 0; i < check_m; ++i) {
        u32 q1 = qe.qks[i], c1 = qe.cov[i];
        int pc1 = __builtin_popcount(c1);
        if (pc1 > res.best_any_cov) res.best_any_cov = pc1;
        for (int j = i + 1; j < check_m; ++j) {
            u32 c12 = c1 | qe.cov[j];
            int pc = __builtin_popcount(c12);
            if (pc > res.best_any_cov) res.best_any_cov = pc;
            if ((q1 & qe.qks[j]) == 0) {
                res.has_2disj = true;
                if (pc > res.best_disj_cov) {
                    res.best_disj_cov = pc;
                    if (res.best_disj_cov == D.n) return res;
                }
            }
        }
    }
    return res;
}

mt19937_64 rng(20261204ULL);

// Generate random k-colorable source-free digraph
Digraph gen_kcol(int n, int k, double p_arc, bool allow_digons) {
    Digraph D;
    D.clear(n);
    vector<int> col(n);
    for (int i = 0; i < n; ++i) col[i] = i % k;
    uniform_real_distribution<double> U(0.0, 1.0);
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            if (col[i] == col[j]) continue;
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
    // Repair sources
    for (int v = 0; v < n; ++v) {
        if (D.in[v] == 0) {
            vector<int> cand;
            for (int u = 0; u < n; ++u) if (col[u] != col[v]) cand.push_back(u);
            int u = cand[rng() % cand.size()];
            if (!allow_digons && D.has_arc(v, u)) D.rem_arc(v, u);
            D.add_arc(u, v);
        }
    }
    return D;
}

// Generate random 2-acyclic source-free digraph: A1 = {0..m-1} acyclic (i<j => only i->j), A2 = {m..n-1} acyclic (i<j => only i->j)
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
    for (int u = 0; u < D.n; ++u) {
        for (int v = 0; v < D.n; ++v) {
            if (D.has_arc(u, v)) {
                if (!first) cout << ",";
                first = false;
                cout << "(" << u << "," << v << ")";
            }
        }
    }
    cout << "]\n";
}

// SA for k-colorable or 2-acyclic minimizing best_disj_cov (or best_any_cov if mode==1)
void run_sa(string label, int n, int param, bool is_2acyc, bool allow_digons, bool require_sf, int mode, int trials, int steps) {
    int global_min = n + 1;
    int fails = 0;
    Digraph best_D;
    for (int t = 0; t < trials; ++t) {
        Digraph D = is_2acyc ? gen_2acyc(n, param, 0.5, 0.5, allow_digons)
                             : gen_kcol(n, param, 0.65, allow_digons);
        if (require_sf && !D.source_free()) continue;
        auto ev = evaluate(D, 8000);
        int cur_val = (mode == 0) ? ev.best_disj_cov : ev.best_any_cov;
        if (cur_val < 0) cur_val = -1;
        if (cur_val < global_min) {
            global_min = cur_val;
            best_D = D;
        }
        if (cur_val < n) {
            // Re-verify with full enumeration!
            auto full_ev = evaluate(D, 200000);
            int fv = (mode == 0) ? full_ev.best_disj_cov : full_ev.best_any_cov;
            if (fv < n) {
                fails++;
                cout << "!!! COUNTEREXAMPLE [" << label << "] n=" << n
                     << " disj_cov=" << full_ev.best_disj_cov << "/" << n
                     << " any_cov=" << full_ev.best_any_cov << "/" << n
                     << " has_2disj=" << full_ev.has_2disj
                     << " num_qks=" << full_ev.num_qks << "\n";
                print_graph(D);
                return;
            }
        }
        double temp = 1.5;
        for (int s = 0; s < steps; ++s) {
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            if (!is_2acyc && (u % param) == (v % param)) continue;
            if (is_2acyc) {
                bool su = (u < param), sv = (v < param);
                if (su == sv && u > v) swap(u, v); // keep topological order inside A1, A2
            }
            Digraph D2 = D;
            if (allow_digons) {
                if (D2.has_arc(u, v)) D2.rem_arc(u, v);
                else D2.add_arc(u, v);
            } else {
                if (D2.has_arc(u, v)) {
                    if (rng() & 1) { D2.rem_arc(u, v); D2.add_arc(v, u); }
                    else D2.rem_arc(u, v);
                } else if (D2.has_arc(v, u)) {
                    if (rng() & 1) { D2.rem_arc(v, u); D2.add_arc(u, v); }
                    else D2.rem_arc(v, u);
                } else {
                    D2.add_arc(u, v);
                }
                // if 2-acyc and same side, disallow v->u
                if (is_2acyc && ((u < param) == (v < param)) && D2.has_arc(v, u)) {
                    D2.rem_arc(v, u);
                }
            }
            if (require_sf && !D2.source_free()) continue;
            auto ev2 = evaluate(D2, 8000);
            int v2 = (mode == 0) ? ev2.best_disj_cov : ev2.best_any_cov;
            if (v2 < global_min) {
                auto full_ev = evaluate(D2, 200000);
                int fv = (mode == 0) ? full_ev.best_disj_cov : full_ev.best_any_cov;
                if (fv < global_min) {
                    global_min = fv;
                    best_D = D2;
                }
                if (fv < n) {
                    fails++;
                    cout << "!!! COUNTEREXAMPLE [" << label << "] n=" << n
                         << " disj_cov=" << full_ev.best_disj_cov << "/" << n
                         << " any_cov=" << full_ev.best_any_cov << "/" << n
                         << " has_2disj=" << full_ev.has_2disj
                         << " num_qks=" << full_ev.num_qks << "\n";
                    print_graph(D2);
                    return;
                }
            }
            if (v2 <= cur_val || exp((cur_val - v2) / temp) > (double)(rng() % 10000) / 10000.0) {
                D = D2;
                cur_val = v2;
            }
            temp *= 0.992;
        }
    }
    cout << "[OK] " << label << " n=" << n << " min_cov=" << global_min << "/" << n << " (0 fails)\n";
}

int main() {
    cout << "=== TARGET 1: 4-colorable & 2-acyclic Disjoint Pair-Covering ===\n";
    for (int n : {6, 8, 10, 12}) {
        run_sa("4-col ori sf DisjPC", n, 4, false, false, true, 0, 40, 200);
        run_sa("4-col dig sf DisjPC", n, 4, false, true, true, 0, 40, 200);
    }
    for (int n : {6, 8, 10, 12}) {
        run_sa("2-acyc ori sf DisjPC", n, n/2, true, false, true, 0, 40, 200);
        run_sa("2-acyc dig sf DisjPC", n, n/2, true, true, true, 0, 40, 200);
    }
    cout << "\n=== TARGET 2: 5-colorable & 6-colorable Disjoint Pair-Covering & Pair-Covering ===\n";
    for (int n : {7, 8, 9, 10, 12, 14}) {
        run_sa("5-col ori sf DisjPC", n, 5, false, false, true, 0, 40, 250);
        run_sa("5-col dig sf DisjPC", n, 5, false, true, true, 0, 30, 200);
        run_sa("5-col ori ANY PC", n, 5, false, false, false, 1, 30, 200);
    }
    for (int n : {7, 8, 9, 10, 12}) {
        run_sa("6-col ori sf DisjPC", n, 6, false, false, true, 0, 40, 250);
    }
    return 0;
}
