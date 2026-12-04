#include <bits/stdc++.h>
using namespace std;

// Fast bitmask digraph (n <= 14)
struct Digraph {
    int n;
    uint32_t out[16];
    uint32_t in[16];
    Digraph(int n_ = 0) : n(n_) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void set_arc(int u, int v, bool val) {
        if (u == v) return;
        if (val) { out[u] |= (1u << v); in[v] |= (1u << u); }
        else { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
};

// Enumerate all quasi-kernels of induced subdigraph on `mask`
// Returns vector of bitmasks Q <= mask
vector<uint32_t> get_qks(const Digraph& D, uint32_t mask) {
    vector<uint32_t> res;
    if (mask == 0) return res;
    int verts[16], k = 0;
    for (int i = 0; i < D.n; ++i) if ((mask >> i) & 1u) verts[k++] = i;

    // Precompute closed out-neighborhood and 2-step out-neighborhood inside mask
    uint32_t n1[16], n2[16], adj[16];
    for (int i = 0; i < k; ++i) {
        int u = verts[i];
        uint32_t o = D.out[u] & mask;
        n1[i] = o | (1u << u);
        uint32_t o2 = n1[i];
        uint32_t tmp = o;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            o2 |= (D.out[v] & mask);
        }
        n2[i] = o2;
        adj[i] = (D.out[u] | D.in[u]) & mask;
    }

    // Backtrack over independent sets
    auto dfs = [&](auto&& self, int idx, uint32_t curQ, uint32_t forbidden, uint32_t cov2) -> void {
        if (cov2 == mask) {
            res.push_back(curQ);
            // Any superset that's still independent is also a QK
        }
        for (int i = idx; i < k; ++i) {
            int u = verts[i];
            if ((forbidden >> u) & 1u) continue;
            self(self, i + 1, curQ | (1u << u), forbidden | adj[i] | (1u << u), cov2 | n2[i]);
        }
    };
    dfs(dfs, 0, 0, 0, 0);
    return res;
}

// Compute w(N+_mask[Q])
inline double cov_weight(const Digraph& D, uint32_t mask, uint32_t Q, const vector<double>& w) {
    uint32_t cov = Q;
    uint32_t tmp = Q;
    while (tmp) {
        int u = __builtin_ctz(tmp);
        tmp &= tmp - 1;
        cov |= (D.out[u] & mask);
    }
    double s = 0;
    while (cov) {
        int u = __builtin_ctz(cov);
        cov &= cov - 1;
        s += w[u];
    }
    return s;
}

struct PivotEval {
    bool ok;          // exists >=1/2-QK of H_v whose CL lift covers >= 1/2 of D
    double best_lift; // max lifted coverage / W over >=1/2-QKs of H_v
    int num_good_qks; // number of >=1/2-QKs of H_v
};

PivotEval eval_pivot(const Digraph& D, int v, const vector<double>& w, double W) {
    uint32_t full = (1u << D.n) - 1u;
    uint32_t npv = D.out[v] | (1u << v);
    uint32_t H = full & ~npv;
    if (H == 0) return {true, 1.0, 0};

    double WH = 0;
    for (int i = 0; i < D.n; ++i) if ((H >> i) & 1u) WH += w[i];

    auto qks = get_qks(D, H);
    double best = -1.0;
    int good_cnt = 0;
    bool ok = false;
    for (uint32_t Qp : qks) {
        double cH = cov_weight(D, H, Qp, w);
        if (cH + 1e-12 >= 0.5 * WH) {
            good_cnt++;
            // Check if v in N+_D(Qp)
            bool hits_v = (Qp & D.in[v]) != 0;
            uint32_t Q = hits_v ? Qp : (Qp | (1u << v));
            double cD = cov_weight(D, full, Q, w) / W;
            if (cD > best) best = cD;
            if (cD + 1e-12 >= 0.5) ok = true;
        }
    }
    return {ok, best, good_cnt};
}

// Returns min over v? No, for Existential-over-Q', we want MAX over v of best_lift(v)
pair<double, int> eval_instance(const Digraph& D, const vector<double>& w) {
    double W = 0;
    for (double x : w) W += x;
    if (W <= 1e-12) return {1.0, 0};
    double best_overall = -1.0;
    int best_v = -1;
    for (int v = 0; v < D.n; ++v) {
        auto pe = eval_pivot(D, v, w, W);
        if (pe.best_lift > best_overall) {
            best_overall = pe.best_lift;
            best_v = v;
        }
    }
    return {best_overall, best_v};
}

Digraph rand_tournament(int n, mt19937_64& rng) {
    Digraph D(n);
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
    return D;
}

Digraph rand_digraph(int n, double p_arc, bool allow_digon, mt19937_64& rng) {
    Digraph D(n);
    uniform_real_distribution<double> U(0, 1);
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            if (allow_digon) {
                if (U(rng) < p_arc) D.add_arc(i, j);
                if (U(rng) < p_arc) D.add_arc(j, i);
            } else {
                double r = U(rng);
                if (r < p_arc * 0.5) D.add_arc(i, j);
                else if (r < p_arc) D.add_arc(j, i);
            }
        }
    }
    return D;
}

vector<double> rand_weights(int n, int mode, mt19937_64& rng) {
    vector<double> w(n, 0.0);
    if (mode == 0) {
        for (int i = 0; i < n; ++i) w[i] = (rng() % 10);
    } else if (mode == 1) {
        // Sparse weights (many zeros!)
        for (int i = 0; i < n; ++i) w[i] = (rng() % 3 == 0) ? (rng() % 10 + 1) : 0;
    } else {
        exponential_distribution<double> E(1.0);
        for (int i = 0; i < n; ++i) w[i] = E(rng);
    }
    double s = 0; for (double x : w) s += x;
    if (s == 0) w[0] = 1.0;
    return w;
}

int main() {
    mt19937_64 rng(20261204ULL);

    // PART 1: Test candidate pivot rules on tournaments (n = 5..10)
    cout << "=== PART 1: Candidate Pivot Rules on Tournaments (n=5..10) ===\n";
    vector<string> rule_names = {
        "max w(N^-[v])",
        "max w(N^-(v))",
        "max w(N^-[v])-w(N^+[v])",
        "min w(N^+(v))-w(N^-(v))",
        "max w(N^+[v])",
        "min_{v in S} w(N^+[v]) (S: cov>=1/2)",
        "max_{v in S} w(N^-[v])",
        "max_{v in B} w(N^+[v] cap B) else S",
        "min w(v) among S",
        "max w(v) among V"
    };
    vector<int> rule_fails(rule_names.size(), 0);
    int total_T = 0;
    for (int n = 5; n <= 10; ++n) {
        int trials = (n <= 8 ? 5000 : 2000);
        for (int t = 0; t < trials; ++t) {
            Digraph D = rand_tournament(n, rng);
            vector<double> w = rand_weights(n, t % 3, rng);
            double W = 0; for (double x : w) W += x;
            total_T++;

            vector<double> np(n), nm(n), np_open(n), nm_open(n);
            uint32_t S_mask = 0, B_mask = 0;
            for (int v = 0; v < n; ++v) {
                double po = 0, mo = 0;
                for (int u = 0; u < n; ++u) {
                    if (D.has_arc(v, u)) po += w[u];
                    if (D.has_arc(u, v)) mo += w[u];
                }
                np_open[v] = po; nm_open[v] = mo;
                np[v] = po + w[v]; nm[v] = mo + w[v];
                if (np[v] + 1e-12 >= 0.5 * W) S_mask |= (1u << v);
                else B_mask |= (1u << v);
            }

            // Evaluate each rule (pick argmax/argmin with worst-case tie-breaking? Check if ANY argmax/argmin works, and also first)
            auto check_rule = [&](int r, vector<int> cands) {
                bool any_ok = false;
                for (int v : cands) {
                    if (eval_pivot(D, v, w, W).ok) { any_ok = true; break; }
                }
                if (!any_ok) rule_fails[r]++;
            };

            auto argmax_all = [&](const vector<double>& val, uint32_t mask) {
                double best = -1e18;
                vector<int> res;
                for (int v = 0; v < n; ++v) if ((mask >> v) & 1u) {
                    if (val[v] > best + 1e-12) { best = val[v]; res = {v}; }
                    else if (fabs(val[v] - best) <= 1e-12) res.push_back(v);
                }
                return res;
            };
            auto argmin_all = [&](const vector<double>& val, uint32_t mask) {
                vector<double> neg(n);
                for (int i = 0; i < n; ++i) neg[i] = -val[i];
                return argmax_all(neg, mask);
            };

            uint32_t full = (1u << n) - 1u;
            check_rule(0, argmax_all(nm, full));
            check_rule(1, argmax_all(nm_open, full));
            vector<double> diff1(n), diff2(n), npB(n);
            for (int v = 0; v < n; ++v) {
                diff1[v] = nm[v] - np[v];
                diff2[v] = np_open[v] - nm_open[v];
                double sb = 0;
                for (int u = 0; u < n; ++u) if (((B_mask >> u) & 1u) && (u == v || D.has_arc(v, u))) sb += w[u];
                npB[v] = sb;
            }
            check_rule(2, argmax_all(diff1, full));
            check_rule(3, argmin_all(diff2, full));
            check_rule(4, argmax_all(np, full));
            check_rule(5, S_mask ? argmin_all(np, S_mask) : vector<int>{0});
            check_rule(6, S_mask ? argmax_all(nm, S_mask) : vector<int>{0});
            check_rule(7, B_mask ? argmax_all(npB, B_mask) : argmax_all(np, S_mask));
            check_rule(8, S_mask ? argmin_all(w, S_mask) : vector<int>{0});
            check_rule(9, argmax_all(w, full));
        }
    }
    cout << "Total tournaments tested: " << total_T << "\n";
    for (size_t i = 0; i < rule_names.size(); ++i) {
        cout << "  Rule " << i << " [" << rule_names[i] << "]: fails = " << rule_fails[i] << "\n";
    }

    // PART 2: Adversarial SA trying to break Existential-over-Q' on Tournaments & General Digraphs
    cout << "\n=== PART 2: Adversarial SA on Existential-over-Q' ===\n";
    for (int mode = 0; mode < 3; ++mode) {
        string mname = (mode == 0 ? "Tournament" : (mode == 1 ? "Oriented" : "Digons"));
        double global_min = 1.0;
        Digraph bestD;
        vector<double> bestW;
        int total_evals = 0;

        for (int n : {6, 7, 8, 9, 10}) {
            int restarts = (n <= 8 ? 40 : 20);
            int steps = (n <= 8 ? 800 : 400);
            for (int r = 0; r < restarts; ++r) {
                Digraph D = (mode == 0) ? rand_tournament(n, rng)
                                        : rand_digraph(n, (mode == 1 ? 0.65 : 0.45), mode == 2, rng);
                vector<double> w = rand_weights(n, r % 2, rng);
                // Ensure integer weights in [0, 20]
                for (int i = 0; i < n; ++i) w[i] = (int)w[i];
                double cur = eval_instance(D, w).first;
                total_evals++;
                if (cur < global_min) { global_min = cur; bestD = D; bestW = w; }

                double temp = 0.05;
                for (int s = 0; s < steps; ++s) {
                    Digraph nD = D;
                    vector<double> nw = w;
                    if (rng() % 2 == 0) {
                        int u = rng() % n, v = rng() % n;
                        if (u != v) {
                            if (mode == 0) {
                                bool h = nD.has_arc(u, v);
                                nD.set_arc(u, v, !h);
                                nD.set_arc(v, u, h);
                            } else if (mode == 1) {
                                int state = (nD.has_arc(u, v) ? 1 : (nD.has_arc(v, u) ? 2 : 0));
                                int nstate = (state + 1 + (rng() % 2)) % 3;
                                nD.set_arc(u, v, nstate == 1);
                                nD.set_arc(v, u, nstate == 2);
                            } else {
                                nD.set_arc(u, v, !nD.has_arc(u, v));
                            }
                        }
                    } else {
                        int u = rng() % n;
                        int delta = (int)(rng() % 7) - 3;
                        nw[u] = max(0.0, min(30.0, nw[u] + delta));
                        double sw = 0; for (double x : nw) sw += x;
                        if (sw == 0) nw[u] = 1;
                    }
                    double nxt = eval_instance(nD, nw).first;
                    total_evals++;
                    if (nxt < cur || uniform_real_distribution<double>(0, 1)(rng) < exp((cur - nxt) / temp)) {
                        D = nD; w = nw; cur = nxt;
                        if (cur < global_min) {
                            global_min = cur; bestD = D; bestW = w;
                            if (global_min < 0.5 - 1e-9) {
                                cout << "  !!! COUNTEREXAMPLE FOUND in " << mname << " n=" << n
                                     << " best_lift=" << setprecision(6) << global_min << " !!!\n";
                                cout << "  w = [";
                                for (int i = 0; i < n; ++i) cout << (int)w[i] << (i+1<n?",":"");
                                cout << "]\n  arcs: ";
                                for (int i = 0; i < n; ++i)
                                    for (int j = 0; j < n; ++j)
                                        if (D.has_arc(i, j)) cout << "(" << i << "," << j << ") ";
                                cout << "\n";
                                goto next_mode;
                            }
                        }
                    }
                    temp *= 0.996;
                }
            }
        }
        next_mode:;
        cout << "Mode " << mname << ": evals=" << total_evals << ", global_min=" << fixed << setprecision(6) << global_min << "\n";
        if (global_min < 0.6) {
            cout << "  best n=" << bestD.n << " w=[";
            for (int i = 0; i < bestD.n; ++i) cout << (int)bestW[i] << (i+1<bestD.n?",":"");
            cout << "]\n";
        }
    }
    return 0;
}
