#include <bits/stdc++.h>
using namespace std;

using u32 = uint32_t;
using u64 = uint64_t;

struct Digraph {
    int n;
    u32 out[32];
    u32 in[32];
    Digraph(int n_ = 0) : n(n_) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
    }
    inline void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    inline void del_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    inline bool has_arc(int u, int v) const {
        return (out[u] >> v) & 1u;
    }
};

inline bool is_dag(const Digraph& g, u32 mask) {
    u32 rem = mask;
    while (rem) {
        u32 srcs = 0;
        u32 tmp = rem;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            if ((g.in[v] & rem) == 0) srcs |= (1u << v);
        }
        if (!srcs) return false;
        rem &= ~srcs;
    }
    return true;
}

inline bool is_sf(const Digraph& g) {
    for (int i = 0; i < g.n; ++i)
        if (g.in[i] == 0) return false;
    return true;
}

inline u32 nplus(const Digraph& g, u32 S) {
    u32 res = 0;
    while (S) {
        int v = __builtin_ctz(S);
        S &= S - 1;
        res |= g.out[v];
    }
    return res;
}

inline bool is_cic(const Digraph& g, u32 V1, u32 V2) {
    return (V1 & ~nplus(g, V2)) == 0;
}

inline u32 source_kernel(const Digraph& g, u32 mask) {
    u32 rem = mask;
    u32 K = 0;
    while (rem) {
        u32 srcs = 0;
        u32 tmp = rem;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            if ((g.in[v] & rem) == 0) srcs |= (1u << v);
        }
        K |= srcs;
        u32 killed = srcs | (nplus(g, srcs) & rem);
        rem &= ~killed;
    }
    return K;
}

inline u32 compute_B(const Digraph& g, u32 V1, u32 V2, u32* out_X = nullptr, u32* out_K2 = nullptr) {
    u32 K2 = source_kernel(g, V2);
    u32 X = V2 & ~nplus(g, V1);
    u32 srcX = 0;
    u32 tmp = X;
    while (tmp) {
        int v = __builtin_ctz(tmp);
        tmp &= tmp - 1;
        if ((g.in[v] & X) == 0) srcX |= (1u << v);
    }
    if (out_X) *out_X = X;
    if (out_K2) *out_K2 = K2;
    return K2 & srcX;
}

inline u32 compute_S(const Digraph& g, u32 V1, u32 V2, u32 B) {
    u32 S = 0;
    u32 tmp = V1;
    while (tmp) {
        int v = __builtin_ctz(tmp);
        tmp &= tmp - 1;
        if (((g.in[v] & V2) & ~B) == 0) S |= (1u << v);
    }
    return S;
}

struct TraceResult {
    int steps = 0;
    int max_osc = 0;
    int ret_in_X = 0;
    int repeat_piv = 0;
    int cycle = 0;
    int min_in_X_deg = 99;
    u32 ret_piv_mask = 0;
    u32 ret_in_X_mask = 0;
    u32 rep_piv_mask = 0;
};

TraceResult eval_single(const Digraph& g, u32 V1_init, bool batch = false) {
    u32 all = (1u << g.n) - 1u;
    u32 V1 = V1_init;
    u32 V2 = all ^ V1;
    TraceResult res;
    u32 pivoted = 0;
    u32 returned = 0;
    u32 seen[64];
    int seen_cnt = 0;

    for (int step = 0; step < 60; ++step) {
        for (int i = 0; i < seen_cnt; ++i) {
            if (seen[i] == V1) {
                res.cycle = 1;
                return res;
            }
        }
        seen[seen_cnt++] = V1;

        u32 X = 0, K2 = 0;
        u32 B = compute_B(g, V1, V2, &X, &K2);

        u32 ret_now = pivoted & V2;
        returned |= ret_now;
        if (ret_now) {
            u32 tmp = ret_now;
            while (tmp) {
                int s = __builtin_ctz(tmp);
                tmp &= tmp - 1;
                int d1 = __builtin_popcount(g.in[s] & V1);
                if (d1 < res.min_in_X_deg) res.min_in_X_deg = d1;
            }
        }
        if (ret_now & X) {
            res.ret_in_X = 1;
            res.ret_in_X_mask |= (ret_now & X);
        }
        if (pivoted & B) {
            res.repeat_piv = 1;
            res.rep_piv_mask |= (pivoted & B);
        }

        if (!B) break;
        u32 piv = batch ? B : (1u << __builtin_ctz(B));
        pivoted |= piv;
        u32 S = compute_S(g, V1, V2, piv);
        V1 = (V1 & ~S) | piv;
        V2 = all ^ V1;
        res.steps++;
    }
    res.ret_piv_mask = returned;
    res.max_osc = __builtin_popcount(returned);
    return res;
}

void dfs_nondet(const Digraph& g, u32 V1, u32 pivoted, u32 path_V1[], int depth, int& nodes_left, TraceResult& best) {
    if (nodes_left <= 0 || depth >= 25) return;
    nodes_left--;
    u32 all = (1u << g.n) - 1u;
    u32 V2 = all ^ V1;

    for (int i = 0; i < depth; ++i) {
        if (path_V1[i] == V1) {
            best.cycle = 1;
            return;
        }
    }
    path_V1[depth] = V1;

    u32 X = 0, K2 = 0;
    u32 B = compute_B(g, V1, V2, &X, &K2);

    u32 ret_now = pivoted & V2;
    if (ret_now) {
        u32 tmp = ret_now;
        while (tmp) {
            int s = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            int d1 = __builtin_popcount(g.in[s] & V1);
            if (d1 < best.min_in_X_deg) best.min_in_X_deg = d1;
        }
        int oc = __builtin_popcount(ret_now);
        if (oc > best.max_osc) best.max_osc = oc;
    }
    if (ret_now & X) {
        best.ret_in_X = 1;
        best.ret_in_X_mask |= (ret_now & X);
    }
    if (pivoted & B) {
        best.repeat_piv = 1;
        best.rep_piv_mask |= (pivoted & B);
    }
    if (depth > best.steps) best.steps = depth;
    if (!B) return;

    u32 tmp = B;
    while (tmp && nodes_left > 0) {
        int s = __builtin_ctz(tmp);
        tmp &= tmp - 1;
        u32 piv = 1u << s;
        u32 S = compute_S(g, V1, V2, piv);
        u32 nV1 = (V1 & ~S) | piv;
        dfs_nondet(g, nV1, pivoted | piv, path_V1, depth + 1, nodes_left, best);
        if (best.cycle || best.repeat_piv) return;
    }
}

void print_graph(const string& tag, const Digraph& g, u32 V1) {
    cout << "=== FOUND " << tag << " (n=" << g.n << ", V1=0x" << hex << V1 << dec << ") ===\n";
    cout << "V1 = [";
    bool first = true;
    for (int i = 0; i < g.n; ++i) if ((V1 >> i) & 1) { if (!first) cout << ","; cout << i; first = false; }
    cout << "]\nArcs = [";
    first = true;
    for (int u = 0; u < g.n; ++u)
        for (int v = 0; v < g.n; ++v)
            if (g.has_arc(u, v)) {
                if (!first) cout << ",";
                cout << "(" << u << "," << v << ")";
                first = false;
            }
    cout << "]\n";
}

Digraph random_cic_sf(int n, int k1, mt19937_64& rng, double p_in = 0.25, double p_cross = 0.22) {
    Digraph g(n);
    for (int i = 0; i < k1; ++i)
        for (int j = i + 1; j < k1; ++j)
            if ((rng() & 1023) < (u64)(p_in * 1024)) g.add_arc(i, j);
    for (int i = k1; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            if ((rng() & 1023) < (u64)(p_in * 1024)) g.add_arc(i, j);
    for (int i = 0; i < k1; ++i)
        for (int j = k1; j < n; ++j) {
            if ((rng() & 1023) < (u64)(p_cross * 1024)) g.add_arc(i, j);
            if ((rng() & 1023) < (u64)(p_cross * 1024)) g.add_arc(j, i);
        }
    u32 V2 = ((1u << n) - 1u) ^ ((1u << k1) - 1u);
    for (int i = 0; i < k1; ++i) {
        if ((g.in[i] & V2) == 0) {
            int u = k1 + (rng() % (n - k1));
            g.add_arc(u, i);
        }
    }
    for (int i = k1; i < n; ++i) {
        if (g.in[i] == 0) {
            if (i == k1) {
                int u = rng() % k1;
                g.add_arc(u, i);
            } else {
                int u = rng() % i;
                g.add_arc(u, i);
            }
        }
    }
    return g;
}

int main() {
    auto t0 = chrono::steady_clock::now();
    mt19937_64 rng(20261205237ULL);

    u64 total_evals = 0;
    int found_ret_X = 0, found_rep_piv = 0, found_cycle = 0;
    int best_steps = 0, best_osc = 0, best_min_d1 = 99;

    // 1. Test hand-designed gadget
    {
        Digraph g(10);
        g.add_arc(0, 6);
        g.add_arc(6, 7); g.add_arc(6, 8);
        g.add_arc(7, 9); g.add_arc(8, 9);
        g.add_arc(9, 1); g.add_arc(9, 2);
        g.add_arc(1, 2); g.add_arc(1, 6);
        g.add_arc(2, 7); g.add_arc(2, 8);
        g.add_arc(7, 3); g.add_arc(3, 1);
        g.add_arc(8, 4);
        g.add_arc(6, 0); g.add_arc(6, 5); g.add_arc(5, 1);
        u32 V1_0 = (1u << 6) - 1u;
        cout << "Hand gadget valid? dag1=" << is_dag(g, V1_0)
             << " dag2=" << is_dag(g, ((1u<<10)-1)^V1_0)
             << " sf=" << is_sf(g) << " cic=" << is_cic(g, V1_0, ((1u<<10)-1)^V1_0) << "\n";
        TraceResult tr = eval_single(g, V1_0, false);
        cout << "Hand gadget single: steps=" << tr.steps << " osc=" << tr.max_osc
             << " min_d1=" << tr.min_in_X_deg << " retX=" << tr.ret_in_X
             << " repPiv=" << tr.repeat_piv << " cyc=" << tr.cycle << "\n";
        TraceResult tb = eval_single(g, V1_0, true);
        cout << "Hand gadget batch:  steps=" << tb.steps << " osc=" << tb.max_osc
             << " min_d1=" << tb.min_in_X_deg << " retX=" << tb.ret_in_X
             << " repPiv=" << tb.repeat_piv << " cyc=" << tb.cycle << "\n";
    }

    // 2. Massive SA + Nondeterministic DFS hunter across n = 8..20
    vector<int> ns = {8, 10, 12, 14, 16, 18, 20};
    for (int round = 0; ; ++round) {
        auto now = chrono::steady_clock::now();
        double elapsed = chrono::duration<double>(now - t0).count();
        if (elapsed > 18.0) break;

        int n = ns[round % ns.size()];
        int k1 = 2 + (rng() % (n - 5));
        u32 V1_0 = (1u << k1) - 1u;
        u32 V2_0 = ((1u << n) - 1u) ^ V1_0;
        Digraph cur = random_cic_sf(n, k1, rng, 0.25, 0.20);

        auto score_of = [&](const Digraph& g, TraceResult& out_tr) -> int {
            total_evals++;
            TraceResult tr;
            u32 path_V1[32];
            int nodes = 40;
            dfs_nondet(g, V1_0, 0, path_V1, 0, nodes, tr);
            out_tr = tr;
            int sc = tr.steps * 10 + tr.max_osc * 100;
            if (tr.min_in_X_deg < 99) sc += (20 - min(20, tr.min_in_X_deg)) * 30;
            if (tr.ret_in_X) sc += 100000;
            if (tr.repeat_piv) sc += 1000000;
            if (tr.cycle) sc += 10000000;
            return sc;
        };

        TraceResult cur_tr;
        int cur_sc = score_of(cur, cur_tr);

        for (int it = 0; it < 2000; ++it) {
            Digraph nxt = cur;
            int muts = 1 + (rng() % 2);
            for (int m = 0; m < muts; ++m) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                bool u1 = (u < k1), v1 = (v < k1);
                if (u1 == v1 && u > v) swap(u, v);
                if (nxt.has_arc(u, v)) nxt.del_arc(u, v);
                else nxt.add_arc(u, v);
            }
            if (!is_sf(nxt) || !is_cic(nxt, V1_0, V2_0)) continue;

            TraceResult nxt_tr;
            int nxt_sc = score_of(nxt, nxt_tr);

            if (nxt_tr.steps > best_steps) best_steps = nxt_tr.steps;
            if (nxt_tr.max_osc > best_osc) best_osc = nxt_tr.max_osc;
            if (nxt_tr.min_in_X_deg < best_min_d1) best_min_d1 = nxt_tr.min_in_X_deg;

            if (nxt_tr.ret_in_X && !found_ret_X) {
                found_ret_X = 1;
                print_graph("CONJECTURE_A_REFUTED (returned pivot in X)", nxt, V1_0);
                cout << "  ret_in_X_mask=0x" << hex << nxt_tr.ret_in_X_mask
                     << " rep_piv_mask=0x" << nxt_tr.rep_piv_mask << dec
                     << " steps=" << nxt_tr.steps << " osc=" << nxt_tr.max_osc << "\n";
                TraceResult tb = eval_single(nxt, V1_0, true);
                cout << "  Batch on witness: steps=" << tb.steps << " osc=" << tb.max_osc
                     << " retX=" << tb.ret_in_X << " repPiv=" << tb.repeat_piv << " cyc=" << tb.cycle << "\n";
            }
            if (nxt_tr.repeat_piv && !found_rep_piv) {
                found_rep_piv = 1;
                print_graph("CONJECTURE_B_REFUTED (REPEAT PIVOT!)", nxt, V1_0);
                cout << "  rep_piv_mask=0x" << hex << nxt_tr.rep_piv_mask << dec
                     << " steps=" << nxt_tr.steps << " osc=" << nxt_tr.max_osc << "\n";
                TraceResult tb = eval_single(nxt, V1_0, true);
                cout << "  Batch on witness: steps=" << tb.steps << " osc=" << tb.max_osc
                     << " retX=" << tb.ret_in_X << " repPiv=" << tb.repeat_piv << " cyc=" << tb.cycle << "\n";
            }
            if (nxt_tr.cycle && !found_cycle) {
                found_cycle = 1;
                print_graph("CYCLE_FOUND!", nxt, V1_0);
            }

            if (nxt_sc >= cur_sc || (rng() % 100) < 5) {
                cur = nxt;
                cur_sc = nxt_sc;
                cur_tr = nxt_tr;
            }
            if (found_rep_piv && found_cycle) break;
        }
        if (found_rep_piv && found_cycle) break;
    }

    auto t1 = chrono::steady_clock::now();
    cout << fixed << setprecision(2);
    cout << "SUMMARY: evals=" << total_evals
         << " time=" << chrono::duration<double>(t1 - t0).count() << "s"
         << " best_steps=" << best_steps
         << " best_osc=" << best_osc
         << " best_min_d1=" << best_min_d1
         << " found_ret_X=" << found_ret_X
         << " found_rep_piv=" << found_rep_piv
         << " found_cycle=" << found_cycle << "\n";
    return 0;
}
