#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <random>
#include <string>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool source_free() const {
        for (int i = 0; i < n; ++i)
            if (in[i] == 0) return false;
        return true;
    }
};

struct QKEnum {
    int n;
    uint32_t full;
    const Digraph* D;
    vector<uint32_t> cov2;
    vector<uint32_t> adj;
    vector<uint32_t> qks;
    int cap;

    void init(const Digraph& g, int max_qks = 4096) {
        D = &g;
        n = g.n;
        full = (1u << n) - 1u;
        cap = max_qks;
        cov2.assign(n, 0);
        adj.assign(n, 0);
        for (int u = 0; u < n; ++u) {
            uint32_t c = (1u << u) | g.out[u];
            uint32_t m = g.out[u];
            while (m) {
                int v = __builtin_ctz(m);
                m &= m - 1;
                c |= g.out[v];
            }
            cov2[u] = c;
            adj[u] = (1u << u) | g.out[u] | g.in[u];
        }
        qks.clear();
        dfs(0, 0, full);
    }

    void dfs(uint32_t Q, uint32_t covered, uint32_t avail) {
        if ((int)qks.size() >= cap) return;
        uint32_t uncov = full & ~covered;
        if (uncov == 0) {
            qks.push_back(Q);
            return;
        }
        uint32_t best_cands = 0;
        int best_cnt = 100;
        uint32_t m = uncov;
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            uint32_t cands = 0;
            uint32_t a = avail;
            while (a) {
                int v = __builtin_ctz(a);
                a &= a - 1;
                if ((cov2[v] >> u) & 1u) cands |= (1u << v);
            }
            int cnt = __builtin_popcount(cands);
            if (cnt == 0) return;
            if (cnt < best_cnt) {
                best_cnt = cnt;
                best_cands = cands;
                if (cnt == 1) break;
            }
        }
        uint32_t c = best_cands;
        uint32_t cur_avail = avail;
        while (c) {
            int v = __builtin_ctz(c);
            c &= c - 1;
            dfs(Q | (1u << v), covered | cov2[v], cur_avail & ~adj[v]);
            cur_avail &= ~(1u << v);
            if ((int)qks.size() >= cap) return;
        }
    }
};

struct GammaRes {
    double lb;
    double ub;
    vector<double> best_w;
    int num_qks;
    bool capped;
};

GammaRes eval_gamma(const Digraph& D, int rounds = 120, int qk_cap = 2048) {
    QKEnum qe;
    qe.init(D, qk_cap);
    GammaRes res;
    res.num_qks = (int)qe.qks.size();
    res.capped = (res.num_qks >= qk_cap);
    res.lb = 0.0;
    res.ub = 1.0;
    if (qe.qks.empty()) return res;

    int n = D.n;
    vector<double> w(n, 1.0 / n);
    vector<double> avg_p(n, 0.0);
    res.best_w = w;

    double eta = sqrt(2.0 * log(max(2, n)) / max(1, rounds));
    for (int t = 1; t <= rounds; ++t) {
        double best_val = 1e9;
        uint32_t best_q = 0;
        for (uint32_t q : qe.qks) {
            double val = 0.0;
            uint32_t m = q;
            while (m) {
                int v = __builtin_ctz(m);
                m &= m - 1;
                val += w[v];
            }
            if (val < best_val) {
                best_val = val;
                best_q = q;
            }
        }
        if (best_val > res.lb) {
            res.lb = best_val;
            res.best_w = w;
        }
        double step_eta = eta * sqrt((double)rounds / max(10, t));
        if (step_eta > 1.5) step_eta = 1.5;
        double sumw = 0.0;
        for (int v = 0; v < n; ++v) {
            if ((best_q >> v) & 1u) {
                avg_p[v] += 1.0;
                w[v] *= exp(step_eta);
            }
            sumw += w[v];
        }
        for (int v = 0; v < n; ++v) w[v] /= sumw;
    }
    double max_p = 0.0;
    for (int v = 0; v < n; ++v) max_p = max(max_p, avg_p[v] / rounds);
    res.ub = max_p;
    return res;
}

void print_graph(const Digraph& D, const GammaRes& r, const string& tag) {
    cout << "[" << tag << "] n=" << D.n << " qks=" << r.num_qks
         << (r.capped ? "(CAP)" : "")
         << " gamma_lb=" << fixed << setprecision(5) << r.lb
         << " gamma_ub=" << r.ub << "\n  arcs=[";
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
    cout << "]\n  w=[";
    for (int u = 0; u < D.n; ++u) {
        if (u) cout << ",";
        cout << setprecision(4) << r.best_w[u];
    }
    cout << "]\n" << flush;
}

Digraph random_sf(int n, double p, bool oriented, int num_sinks, int max_indeg, mt19937& rng) {
    uniform_real_distribution<double> U(0.0, 1.0);
    Digraph D(n);
    int non_sinks = n - num_sinks;
    if (oriented) {
        for (int u = 0; u < n; ++u) {
            for (int v = u + 1; v < n; ++v) {
                if (U(rng) < p) {
                    bool u_sink = (u >= non_sinks);
                    bool v_sink = (v >= non_sinks);
                    if (u_sink && v_sink) continue;
                    if (u_sink) D.add_arc(v, u);
                    else if (v_sink) D.add_arc(u, v);
                    else if (U(rng) < 0.5) D.add_arc(u, v);
                    else D.add_arc(v, u);
                }
            }
        }
    } else {
        for (int u = 0; u < non_sinks; ++u) {
            for (int v = 0; v < n; ++v) {
                if (u != v && U(rng) < p) D.add_arc(u, v);
            }
        }
    }
    if (max_indeg > 0) {
        for (int v = 0; v < n; ++v) {
            while (__builtin_popcount(D.in[v]) > max_indeg) {
                vector<int> ins;
                for (int u = 0; u < n; ++u) if (D.has_arc(u, v)) ins.push_back(u);
                int u = ins[rng() % ins.size()];
                D.del_arc(u, v);
            }
        }
    }
    for (int v = 0; v < n; ++v) {
        if (D.in[v] == 0) {
            int u = rng() % non_sinks;
            if (u == v) u = (u + 1) % non_sinks;
            if (oriented && D.has_arc(v, u)) D.del_arc(v, u);
            D.add_arc(u, v);
        }
    }
    // Repair any sources created by deleting reverse arcs
    for (int iter = 0; iter < 50 && !D.source_free(); ++iter) {
        for (int v = 0; v < n; ++v) {
            if (D.in[v] == 0) {
                int u = -1;
                for (int tries = 0; tries < 30; ++tries) {
                    int cand = rng() % non_sinks;
                    if (cand == v) continue;
                    if (oriented && D.has_arc(v, cand) && __builtin_popcount(D.in[cand]) <= 1) continue;
                    u = cand;
                    break;
                }
                if (u == -1) {
                    // Add a cycle on non_sinks to guarantee source-free
                    for (int i = 0; i < non_sinks; ++i) {
                        int j = (i + 1) % non_sinks;
                        if (oriented && D.has_arc(j, i)) D.del_arc(j, i);
                        D.add_arc(i, j);
                    }
                    for (int i = non_sinks; i < n; ++i) {
                        if (D.in[i] == 0) D.add_arc(0, i);
                    }
                    break;
                }
                if (oriented && D.has_arc(v, u)) D.del_arc(v, u);
                D.add_arc(u, v);
            }
        }
    }
    return D;
}

void run_sa(const string& name, int n, bool oriented, int num_sinks, int max_indeg, int restarts, int steps, int seed) {
    mt19937 rng(seed);
    uniform_real_distribution<double> U(0.0, 1.0);
    double best_global = 0.0;
    Digraph best_D(n);
    GammaRes best_R;
    int non_sinks = n - num_sinks;

    for (int r = 0; r < restarts; ++r) {
        double p = 0.15 + 0.35 * U(rng);
        Digraph D = random_sf(n, p, oriented, num_sinks, max_indeg, rng);
        if (!D.source_free()) continue;
        GammaRes cur = eval_gamma(D, 80, 1500);
        double cur_score = cur.capped ? 0.0 : cur.lb;
        if (cur_score > best_global) {
            best_global = cur_score;
            best_D = D;
            best_R = cur;
        }
        for (int s = 0; s < steps; ++s) {
            double temp = 0.04 * pow(0.02, (double)s / steps);
            Digraph cand = D;
            int u = rng() % non_sinks;
            int v = rng() % n;
            if (u == v) v = (v + 1) % n;
            if (cand.has_arc(u, v)) {
                cand.del_arc(u, v);
                if (oriented && v < non_sinks && U(rng) < 0.5) cand.add_arc(v, u);
            } else {
                if (oriented && cand.has_arc(v, u)) cand.del_arc(v, u);
                cand.add_arc(u, v);
            }
            if (!cand.source_free()) continue;
            if (max_indeg > 0) {
                bool ok = true;
                for (int x = 0; x < n; ++x)
                    if (__builtin_popcount(cand.in[x]) > max_indeg) { ok = false; break; }
                if (!ok) continue;
            }
            GammaRes cr = eval_gamma(cand, 60, 1500);
            double cscore = cr.capped ? 0.0 : cr.lb;
            if (cscore >= cur_score || U(rng) < exp((cscore - cur_score) / temp)) {
                D = cand;
                cur = cr;
                cur_score = cscore;
                if (cur_score > best_global) {
                    GammaRes exactish = eval_gamma(D, 400, 8192);
                    if (!exactish.capped && exactish.lb > best_global) {
                        best_global = exactish.lb;
                        best_D = D;
                        best_R = exactish;
                        if (best_global > 0.5001) {
                            cout << "!!! WSQK VIOLATION FOUND !!!\n";
                            print_graph(best_D, best_R, name);
                            return;
                        }
                    }
                }
            }
        }
    }
    cout << "SUMMARY " << name << " (n=" << n << "): max_gamma_lb=" << fixed << setprecision(5)
         << best_global << " ub=" << best_R.ub << " qks=" << best_R.num_qks << "\n" << flush;
    if (best_global > 0.45) {
        print_graph(best_D, best_R, name);
    }
}

int main() {
    cout << "=== WSQK Adversarial SA Search ===\n" << flush;
    run_sa("gen_n9", 9, false, 0, 0, 20, 400, 101);
    run_sa("gen_n10", 10, false, 0, 0, 20, 400, 102);
    run_sa("gen_n11", 11, false, 0, 0, 20, 400, 103);
    run_sa("gen_n12", 12, false, 0, 0, 15, 350, 104);
    run_sa("ori_n9", 9, true, 0, 0, 25, 450, 201);
    run_sa("ori_n10", 10, true, 0, 0, 25, 450, 202);
    run_sa("ori_n11", 11, true, 0, 0, 20, 400, 203);
    run_sa("ori_n12", 12, true, 0, 0, 20, 400, 204);
    run_sa("ori_n14", 14, true, 0, 0, 15, 300, 205);
    run_sa("sink_n10_s4", 10, true, 4, 0, 25, 400, 301);
    run_sa("sink_n12_s5", 12, true, 5, 0, 25, 400, 302);
    run_sa("sink_n14_s6", 14, true, 6, 0, 20, 350, 303);
    run_sa("d3_n10", 10, true, 0, 3, 25, 450, 401);
    run_sa("d3_n12", 12, true, 0, 3, 25, 450, 402);
    run_sa("d3_n14", 14, true, 0, 3, 20, 350, 403);
    return 0;
}
