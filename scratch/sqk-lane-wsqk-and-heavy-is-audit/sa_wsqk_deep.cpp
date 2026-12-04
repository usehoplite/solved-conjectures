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
    bool alpha_le_2() const {
        for (int i = 0; i < n; ++i) {
            uint32_t non_i = ~((1u << i) | out[i] | in[i]) & ((1u << n) - 1u);
            non_i &= ~((1u << (i + 1)) - 1u); // j > i
            uint32_t mj = non_i;
            while (mj) {
                int j = __builtin_ctz(mj);
                mj &= mj - 1;
                uint32_t non_ij = non_i & ~((1u << j) | out[j] | in[j]);
                non_ij &= ~((1u << (j + 1)) - 1u);
                if (non_ij) return false;
            }
        }
        return true;
    }
};

struct QKEnum {
    int n;
    uint32_t full;
    vector<uint32_t> cov2, adj, qks;
    int cap;

    void init(const Digraph& g, int max_qks = 4096) {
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

struct Eval {
    double lb, ub;
    int num_qks;
    int disj_pairs;
    bool capped;
    vector<double> best_w;
};

Eval eval_graph(const Digraph& D, int rounds = 150, int qk_cap = 2048) {
    QKEnum qe;
    qe.init(D, qk_cap);
    Eval e;
    e.num_qks = (int)qe.qks.size();
    e.capped = (e.num_qks >= qk_cap);
    e.disj_pairs = 0;
    e.lb = 0.0;
    e.ub = 1.0;
    if (qe.qks.empty() || e.capped) return e;

    int m = (int)qe.qks.size();
    for (int i = 0; i < m; ++i) {
        for (int j = i + 1; j < m; ++j) {
            if ((qe.qks[i] & qe.qks[j]) == 0) e.disj_pairs++;
        }
    }

    int n = D.n;
    vector<double> w(n, 1.0 / n);
    vector<double> avg_p(n, 0.0);
    e.best_w = w;
    double eta = sqrt(2.0 * log(max(2, n)) / max(1, rounds));
    for (int t = 1; t <= rounds; ++t) {
        double best_val = 1e9;
        uint32_t best_q = 0;
        for (uint32_t q : qe.qks) {
            double val = 0.0;
            uint32_t b = q;
            while (b) {
                int v = __builtin_ctz(b);
                b &= b - 1;
                val += w[v];
            }
            if (val < best_val) {
                best_val = val;
                best_q = q;
            }
        }
        if (best_val > e.lb) {
            e.lb = best_val;
            e.best_w = w;
        }
        double step_eta = min(1.5, eta * sqrt((double)rounds / max(10, t)));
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
    e.ub = max_p;
    return e;
}

void print_graph(const Digraph& D, const Eval& e, const string& tag) {
    cout << "[" << tag << "] n=" << D.n << " qks=" << e.num_qks
         << " disj=" << e.disj_pairs
         << " lb=" << fixed << setprecision(5) << e.lb
         << " ub=" << e.ub << "\n  arcs=[";
    bool first = true;
    for (int u = 0; u < D.n; ++u)
        for (int v = 0; v < D.n; ++v)
            if (D.has_arc(u, v)) {
                if (!first) cout << ",";
                first = false;
                cout << "(" << u << "," << v << ")";
            }
    cout << "]\n" << flush;
}

// Construct P7^+ (n=14): standard 2-OKP-free digraph from Paley-7 (QR={1,2,4} mod 7).
// For each i in Z_7, two copies (i,0) and (i,1) with digon (i,0)<->(i,1)?
// Actually standard P7^+ has 7 vertices of Paley-7 plus 7 twin/gadget vertices:
// Let's test both standard P7-based 2-OKP-free constructions!
Digraph make_p7_plus() {
    // Standard Erdős-Székely / Kostochka-Luo-Shan P7^+ on 14 vertices:
    // Vertices 0..6 = A (Paley-7: i -> i+1, i+2, i+4 mod 7),
    // Vertices 7..13 = B: for each i in Z_7,
    // (i+7) -> i, and i -> (j+7) for j in {i+1, i+2, i+4}? No, let's check:
    // Standard P7^+ (14v): A={0..6} Paley-7, B={7..13} independent,
    // i -> (i+7) and (i+7) -> j for j in N^+_{P7}(i)?
    // Let's test several P7-gadget variants!
    Digraph D(14);
    int qr[3] = {1, 2, 4};
    for (int i = 0; i < 7; ++i) {
        for (int d : qr) {
            int j = (i + d) % 7;
            D.add_arc(i, j);
            D.add_arc(i + 7, j);
        }
        D.add_arc(i, i + 7);
        D.add_arc(i + 7, i);
    }
    return D;
}

Digraph make_p7_twin_no_digon() {
    // 14v oriented: A={0..6} Paley-7, B={7..13}:
    // i -> i+7, (i+7) -> j for j in N^+(i), j -> (i+7) for j in N^-(i)
    Digraph D(14);
    int qr[3] = {1, 2, 4};
    for (int i = 0; i < 7; ++i) {
        D.add_arc(i, i + 7);
        for (int d : qr) {
            int j = (i + d) % 7;
            D.add_arc(i, j);
            D.add_arc(i + 7, j);
            D.add_arc(i, j + 7);
        }
    }
    return D;
}

// SA specifically targeting 2-OKP-free (disj_pairs == 0) AND high gamma_lb!
void run_2okp_free_sa(const string& name, int n, bool oriented, bool alpha2_only, int restarts, int steps, int seed) {
    mt19937 rng(seed);
    uniform_real_distribution<double> U(0.0, 1.0);
    double best_gamma = 0.0;
    int best_disj = 1e9;
    int zero_disj_found = 0;
    Digraph best_D(n);
    Eval best_E;

    for (int r = 0; r < restarts; ++r) {
        Digraph D(n);
        // Start with a random tournament / dense graph for alpha2, or p=0.35 otherwise
        double p = alpha2_only ? 0.85 : (0.25 + 0.35 * U(rng));
        for (int u = 0; u < n; ++u) {
            for (int v = u + 1; v < n; ++v) {
                if (alpha2_only) {
                    if (U(rng) < p) {
                        if (U(rng) < 0.5) D.add_arc(u, v); else D.add_arc(v, u);
                        if (!oriented && U(rng) < 0.2) { D.add_arc(u, v); D.add_arc(v, u); }
                    }
                } else if (oriented) {
                    if (U(rng) < p) {
                        if (U(rng) < 0.5) D.add_arc(u, v); else D.add_arc(v, u);
                    }
                } else {
                    if (U(rng) < p) D.add_arc(u, v);
                    if (U(rng) < p) D.add_arc(v, u);
                }
            }
        }
        if (alpha2_only && !D.alpha_le_2()) {
            // Make it a tournament then delete a few edges
            D = Digraph(n);
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v)
                    if (U(rng) < 0.5) D.add_arc(u, v); else D.add_arc(v, u);
        }
        // Make source-free
        for (int i = 0; i < n; ++i) {
            if (D.in[i] == 0) {
                int u = (i + 1) % n;
                if (oriented && D.has_arc(i, u)) D.del_arc(i, u);
                D.add_arc(u, i);
            }
        }
        if (!D.source_free() || (alpha2_only && !D.alpha_le_2())) continue;

        Eval cur = eval_graph(D, 80, 1500);
        // Score: heavily reward minimizing disj_pairs, and maximizing lb!
        auto score_fn = [](const Eval& e) {
            if (e.capped || e.num_qks == 0) return -1e6;
            return e.lb * 10.0 - 0.5 * log(1.0 + e.disj_pairs) + (e.disj_pairs == 0 ? 5.0 : 0.0);
        };
        double cur_sc = score_fn(cur);

        for (int s = 0; s < steps; ++s) {
            double temp = 0.3 * pow(0.01, (double)s / steps);
            Digraph cand = D;
            int u = rng() % n, v = rng() % n;
            if (u == v) v = (v + 1) % n;
            if (cand.has_arc(u, v)) {
                cand.del_arc(u, v);
                if (oriented && U(rng) < 0.5) cand.add_arc(v, u);
            } else {
                if (oriented && cand.has_arc(v, u)) cand.del_arc(v, u);
                cand.add_arc(u, v);
            }
            if (!cand.source_free()) continue;
            if (alpha2_only && !cand.alpha_le_2()) continue;
            Eval ce = eval_graph(cand, 60, 1500);
            double csc = score_fn(ce);
            if (csc >= cur_sc || U(rng) < exp((csc - cur_sc) / temp)) {
                D = cand; cur = ce; cur_sc = csc;
                if (!cur.capped && cur.disj_pairs == 0) {
                    zero_disj_found++;
                    Eval hi = eval_graph(D, 500, 8192);
                    if (hi.lb > best_gamma) {
                        best_gamma = hi.lb;
                        best_disj = 0;
                        best_D = D;
                        best_E = hi;
                        if (hi.lb > 0.5005) {
                            cout << "!!! WSQK VIOLATION FOUND IN 2-OKP-FREE SEARCH !!!\n";
                            print_graph(best_D, best_E, name);
                            return;
                        }
                    }
                } else if (!cur.capped && best_disj > 0 && (cur.disj_pairs < best_disj || (cur.disj_pairs == best_disj && cur.lb > best_gamma))) {
                    best_disj = cur.disj_pairs;
                    best_gamma = cur.lb;
                    best_D = D;
                    best_E = cur;
                }
            }
        }
    }
    cout << "SUMMARY " << name << " (n=" << n << "): zero_disj_hits=" << zero_disj_found
         << " best_disj=" << best_disj << " best_gamma_lb=" << fixed << setprecision(5)
         << best_gamma << " ub=" << best_E.ub << " qks=" << best_E.num_qks << "\n" << flush;
    if (best_disj == 0 || best_gamma > 0.5001) {
        print_graph(best_D, best_E, name);
    }
}

int main() {
    cout << "=== Targeted 2-OKP-Free & Alpha<=2 WSQK Search ===\n" << flush;
    {
        auto D1 = make_p7_plus();
        auto e1 = eval_graph(D1, 600, 8192);
        print_graph(D1, e1, "P7_plus_14");
        auto D2 = make_p7_twin_no_digon();
        auto e2 = eval_graph(D2, 600, 8192);
        print_graph(D2, e2, "P7_twin_ori_14");
    }
    // Alpha<=2 2-OKP-free search!
    run_2okp_free_sa("a2_ori_n8", 8, true, true, 30, 500, 501);
    run_2okp_free_sa("a2_ori_n10", 10, true, true, 30, 500, 502);
    run_2okp_free_sa("a2_ori_n12", 12, true, true, 25, 450, 503);
    run_2okp_free_sa("a2_gen_n10", 10, false, true, 25, 450, 504);
    // General 2-OKP-free search!
    run_2okp_free_sa("gen_2okp_n10", 10, false, false, 30, 600, 601);
    run_2okp_free_sa("gen_2okp_n12", 12, false, false, 30, 600, 602);
    run_2okp_free_sa("ori_2okp_n10", 10, true, false, 30, 600, 603);
    run_2okp_free_sa("ori_2okp_n12", 12, true, false, 30, 600, 604);
    run_2okp_free_sa("ori_2okp_n14", 14, true, false, 25, 500, 605);
    run_2okp_free_sa("ori_2okp_n15", 15, true, false, 20, 450, 606);
    return 0;
}
