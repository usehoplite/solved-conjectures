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
};

struct ClowInfo {
    u64 S_mask, E_mask;
    int s_cnt, e_cnt;
    bool v_in_NS;
    int margin_t1;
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
    return {S, E, sc, ec, vin, ec - sc - (vin ? 0 : 1)};
}

void print_graph(const Digraph& D, const string& label) {
    cout << "--- " << label << " (n=" << D.n << ") ---" << endl;
    for (int v = 0; v < D.n; ++v) {
        auto ci = clow_info(D, v);
        cout << "  v=" << v << " (d-=" << D.d_in(v) << ", d+=" << D.d_out(v)
             << ", |S|=" << ci.s_cnt << ", |E|=" << ci.e_cnt
             << ", vin=" << ci.v_in_NS << ", m=" << ci.margin_t1 << ") -> {";
        bool first = true;
        for (int u = 0; u < D.n; ++u) if (D.has_arc(v, u)) {
            if (!first) cout << ",";
            cout << u;
            first = false;
        }
        cout << "}" << endl;
    }
}

// SA to test if a specific rule/predicate can EVER be violated on sink-free Delta^+(D) <= 3
// Rule 0: max_v margin_t1 < 0 (Clow Conj 5.1)
// Rule 1: max_{v in argmax d^-(v)} margin_t1 < 0
// Rule 2: max_{v in argmin d^+(v)} margin_t1 < 0
// Rule 3: sum_v w(v) * margin_t1(v) < 0 where w(v) = d^-(v)^2
// Rule 4: sum_v w(v) * margin_t1(v) < 0 where w(v) = 1 / (1 + |S(v)|)  [always favors small |S(v)|!]
// Rule 5: max_{v in argmin |S(v)|} margin_t1 < 0
// Rule 6: max_{v in argmin (|S(v)| - d^+(v))} margin_t1 < 0
int main() {
    mt19937_64 rng(777);

    for (int dig = 0; dig <= 1; ++dig) {
        cout << "\n================ " << (dig ? "DIGONS" : "ORIENTED") << " (b_max = 0, sink-free) ================" << endl;
        // Collect tight graphs (max_v margin == 0)
        vector<Digraph> tight_graphs;
        int rule_fails[7] = {0};
        Digraph rule_ce[7];
        for (int n : {4, 5, 6, 7, 8, 9, 10, 12}) {
            for (int restart = 0; restart < 25; ++restart) {
                Digraph D(n);
                for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
                int target_rule = restart % 7;
                auto score = [&](const Digraph& G) -> double {
                    vector<ClowInfo> ci(G.n);
                    int mx_m = -100, mx_din = 0, mn_dout = 100, mn_S = 100, mn_Sd = 100;
                    for (int v = 0; v < G.n; ++v) {
                        ci[v] = clow_info(G, v);
                        mx_m = max(mx_m, ci[v].margin_t1);
                        mx_din = max(mx_din, G.d_in(v));
                        mn_dout = min(mn_dout, G.d_out(v));
                        mn_S = min(mn_S, ci[v].s_cnt);
                        mn_Sd = min(mn_Sd, ci[v].s_cnt - G.d_out(v));
                    }
                    if (target_rule == 0) {
                        double s = 0;
                        for (int v = 0; v < G.n; ++v) s += ci[v].margin_t1;
                        return mx_m * 100.0 + s * 0.2;
                    } else if (target_rule == 1) {
                        int best = -100;
                        for (int v = 0; v < G.n; ++v) if (G.d_in(v) == mx_din) best = max(best, ci[v].margin_t1);
                        return best * 100.0 + mx_m;
                    } else if (target_rule == 2) {
                        int best = -100;
                        for (int v = 0; v < G.n; ++v) if (G.d_out(v) == mn_dout) best = max(best, ci[v].margin_t1);
                        return best * 100.0 + mx_m;
                    } else if (target_rule == 3) {
                        double s = 0;
                        for (int v = 0; v < G.n; ++v) s += (double)G.d_in(v) * G.d_in(v) * ci[v].margin_t1;
                        return s;
                    } else if (target_rule == 4) {
                        double s = 0;
                        for (int v = 0; v < G.n; ++v) s += ci[v].margin_t1 / (1.0 + ci[v].s_cnt);
                        return s;
                    } else if (target_rule == 5) {
                        int best = -100;
                        for (int v = 0; v < G.n; ++v) if (ci[v].s_cnt == mn_S) best = max(best, ci[v].margin_t1);
                        return best * 100.0 + mx_m;
                    } else {
                        int best = -100;
                        for (int v = 0; v < G.n; ++v) if (ci[v].s_cnt - G.d_out(v) == mn_Sd) best = max(best, ci[v].margin_t1);
                        return best * 100.0 + mx_m;
                    }
                };
                double cur = score(D);
                for (int step = 0; step < 3000; ++step) {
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
                    double nc = score(cand);
                    double temp = 5.0 * (1.0 - step / 3000.0) + 0.05;
                    if (nc <= cur || exp((cur - nc) / temp) > (rng() % 10000) / 10000.0) {
                        D = cand;
                        cur = nc;
                        // Check all 7 rules on D
                        vector<ClowInfo> ci(n);
                        int mx_m = -100, mx_din = 0, mn_dout = 100, mn_S = 100, mn_Sd = 100;
                        for (int v = 0; v < n; ++v) {
                            ci[v] = clow_info(D, v);
                            mx_m = max(mx_m, ci[v].margin_t1);
                            mx_din = max(mx_din, D.d_in(v));
                            mn_dout = min(mn_dout, D.d_out(v));
                            mn_S = min(mn_S, ci[v].s_cnt);
                            mn_Sd = min(mn_Sd, ci[v].s_cnt - D.d_out(v));
                        }
                        if (mx_m == 0 && tight_graphs.size() < 4 && (tight_graphs.empty() || tight_graphs.back().n != n)) {
                            tight_graphs.push_back(D);
                        }
                        if (mx_m < 0 && !rule_fails[0]) { rule_fails[0] = 1; rule_ce[0] = D; }
                        int b1 = -100, b2 = -100, b5 = -100, b6 = -100;
                        double s3 = 0, s4 = 0;
                        for (int v = 0; v < n; ++v) {
                            if (D.d_in(v) == mx_din) b1 = max(b1, ci[v].margin_t1);
                            if (D.d_out(v) == mn_dout) b2 = max(b2, ci[v].margin_t1);
                            if (ci[v].s_cnt == mn_S) b5 = max(b5, ci[v].margin_t1);
                            if (ci[v].s_cnt - D.d_out(v) == mn_Sd) b6 = max(b6, ci[v].margin_t1);
                            s3 += (double)D.d_in(v) * D.d_in(v) * ci[v].margin_t1;
                            s4 += ci[v].margin_t1 / (1.0 + ci[v].s_cnt);
                        }
                        if (b1 < 0 && !rule_fails[1]) { rule_fails[1] = 1; rule_ce[1] = D; }
                        if (b2 < 0 && !rule_fails[2]) { rule_fails[2] = 1; rule_ce[2] = D; }
                        if (s3 < -1e-9 && !rule_fails[3]) { rule_fails[3] = 1; rule_ce[3] = D; }
                        if (s4 < -1e-9 && !rule_fails[4]) { rule_fails[4] = 1; rule_ce[4] = D; }
                        if (b5 < 0 && !rule_fails[5]) { rule_fails[5] = 1; rule_ce[5] = D; }
                        if (b6 < 0 && !rule_fails[6]) { rule_fails[6] = 1; rule_ce[6] = D; }
                    }
                }
            }
        }
        const char* rnames[7] = {
            "Rule0: Clow t=1 (exists v)",
            "Rule1: argmax d^-(v)",
            "Rule2: argmin d^+(v)",
            "Rule3: sum d^-(v)^2 * m(v) >= 0",
            "Rule4: sum m(v)/(1+|S(v)|) >= 0",
            "Rule5: argmin |S(v)|",
            "Rule6: argmin (|S(v)| - d^+(v))"
        };
        for (int r = 0; r < 7; ++r) {
            cout << "  " << rnames[r] << " -> " << (rule_fails[r] ? "FAIL (CE found at n=" + to_string(rule_ce[r].n) + ")" : "0 FAILS") << endl;
        }
        for (size_t i = 0; i < tight_graphs.size(); ++i) {
            print_graph(tight_graphs[i], "Tight max=0 #" + to_string(i));
        }
    }
    return 0;
}
