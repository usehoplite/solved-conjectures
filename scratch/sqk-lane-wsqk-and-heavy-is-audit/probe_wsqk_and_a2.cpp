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
    bool strongly_connected() const {
        if (n <= 1) return true;
        auto bfs = [&](const vector<uint32_t>& adj) {
            uint32_t vis = 1u;
            uint32_t front = 1u;
            while (front) {
                uint32_t nxt = 0;
                uint32_t m = front;
                while (m) {
                    int u = __builtin_ctz(m);
                    m &= m - 1;
                    nxt |= adj[u];
                }
                front = nxt & ~vis;
                vis |= front;
            }
            return vis == ((1u << n) - 1u);
        };
        return bfs(out) && bfs(in);
    }
    bool alpha_le_2() const {
        uint32_t full = (1u << n) - 1u;
        for (int i = 0; i < n; ++i) {
            uint32_t non_i = full & ~((1u << i) | out[i] | in[i]);
            non_i &= ~((1u << (i + 1)) - 1u);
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

vector<uint32_t> get_qks_alpha2(const Digraph& D) {
    int n = D.n;
    uint32_t full = (1u << n) - 1u;
    vector<uint32_t> cov2(n, 0);
    for (int u = 0; u < n; ++u) {
        uint32_t c = (1u << u) | D.out[u];
        uint32_t m = D.out[u];
        while (m) {
            int v = __builtin_ctz(m);
            m &= m - 1;
            c |= D.out[v];
        }
        cov2[u] = c;
    }
    vector<uint32_t> qks;
    for (int u = 0; u < n; ++u) {
        if (cov2[u] == full) qks.push_back(1u << u);
    }
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            if (!D.has_arc(u, v) && !D.has_arc(v, u)) {
                if ((cov2[u] | cov2[v]) == full) qks.push_back((1u << u) | (1u << v));
            }
        }
    }
    return qks;
}

// Compute min_w max_Q w(N^+[Q]) / W via MWU (for WLQK >= 1/2)
pair<double, vector<double>> eval_wlqk(const Digraph& D, const vector<uint32_t>& qks, int rounds = 300) {
    int n = D.n;
    vector<uint32_t> cov1(qks.size(), 0);
    for (size_t i = 0; i < qks.size(); ++i) {
        uint32_t c = qks[i];
        uint32_t m = qks[i];
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            c |= D.out[u];
        }
        cov1[i] = c;
    }
    vector<double> w(n, 1.0 / n);
    double best_ub = 1.0;
    vector<double> best_w = w;
    double eta = sqrt(2.0 * log(max(2, n)) / max(1, rounds));
    for (int t = 1; t <= rounds; ++t) {
        double best_cov = -1.0;
        uint32_t best_c = 0;
        for (size_t i = 0; i < qks.size(); ++i) {
            double val = 0.0;
            uint32_t c = cov1[i];
            while (c) {
                int v = __builtin_ctz(c);
                c &= c - 1;
                val += w[v];
            }
            if (val > best_cov) {
                best_cov = val;
                best_c = cov1[i];
            }
        }
        if (best_cov < best_ub) {
            best_ub = best_cov;
            best_w = w;
        }
        double step_eta = min(1.5, eta * sqrt((double)rounds / max(10, t)));
        double sumw = 0.0;
        for (int v = 0; v < n; ++v) {
            if (!((best_c >> v) & 1u)) w[v] *= exp(step_eta);
            sumw += w[v];
        }
        for (int v = 0; v < n; ++v) w[v] /= sumw;
    }
    return {best_ub, best_w};
}

// Compute max_w min_Q w(Q) / W via MWU (for WSQK <= 1/2)
double eval_wsqk_lb(int n, const vector<uint32_t>& qks, int rounds = 300) {
    vector<double> w(n, 1.0 / n);
    double best_lb = 0.0;
    double eta = sqrt(2.0 * log(max(2, n)) / max(1, rounds));
    for (int t = 1; t <= rounds; ++t) {
        double best_val = 1e9;
        uint32_t best_q = 0;
        for (uint32_t q : qks) {
            double val = 0.0;
            uint32_t m = q;
            while (m) {
                int v = __builtin_ctz(m);
                m &= m - 1;
                val += w[v];
            }
            if (val < best_val) { best_val = val; best_q = q; }
        }
        if (best_val > best_lb) best_lb = best_val;
        double step_eta = min(1.5, eta * sqrt((double)rounds / max(10, t)));
        double sumw = 0.0;
        for (int v = 0; v < n; ++v) {
            if ((best_q >> v) & 1u) w[v] *= exp(step_eta);
            sumw += w[v];
        }
        for (int v = 0; v < n; ++v) w[v] /= sumw;
    }
    return best_lb;
}

// Test 1: Search for ANY source-free alpha<=2 digraph with 0 disjoint QK pairs!
// Specifically test Case 3 structure: {0,1} is a QK, N^-(0) and N^-(1) disjoint,
// complete edges between N^-(0) and N^-(1), and no 1-QKs.
void search_a2_2okp_free(int n, bool oriented, int trials, int seed) {
    mt19937 rng(seed);
    uniform_real_distribution<double> U(0.0, 1.0);
    int tested = 0, no_1qk = 0, zero_disj = 0;
    double max_gamma = 0.0;
    int min_disj = 1e9;
    for (int t = 0; t < trials; ++t) {
        Digraph D(n);
        // Partition 2..n-1 into A (in-neighbors of 0) and B (in-neighbors of 1) and C (rest)
        int szA = 1 + rng() % max(1, (n - 2) / 2);
        int szB = 1 + rng() % max(1, n - 2 - szA);
        for (int i = 2; i < 2 + szA; ++i) D.add_arc(i, 0);
        for (int i = 2 + szA; i < 2 + szA + szB; ++i) D.add_arc(i, 1);
        // Complete edges between A and B
        for (int i = 2; i < 2 + szA; ++i) {
            for (int j = 2 + szA; j < 2 + szA + szB; ++j) {
                if (U(rng) < 0.5) D.add_arc(i, j); else D.add_arc(j, i);
                if (!oriented && U(rng) < 0.2) { D.add_arc(i, j); D.add_arc(j, i); }
            }
        }
        // Random edges elsewhere (keeping {0,1} independent)
        for (int u = 0; u < n; ++u) {
            for (int v = u + 1; v < n; ++v) {
                if (u == 0 && v == 1) continue;
                if (D.has_arc(u, v) || D.has_arc(v, u)) continue;
                if (U(rng) < 0.85) {
                    // Avoid adding in-arcs to 0 from B or to 1 from A
                    if (u == 0 && v >= 2 + szA && v < 2 + szA + szB) { D.add_arc(0, v); continue; }
                    if (u == 1 && v >= 2 && v < 2 + szA) { D.add_arc(1, v); continue; }
                    if (U(rng) < 0.5) D.add_arc(u, v); else D.add_arc(v, u);
                    if (!oriented && U(rng) < 0.15) { D.add_arc(u, v); D.add_arc(v, u); }
                }
            }
        }
        if (!D.source_free() || !D.alpha_le_2()) continue;
        tested++;
        auto qks = get_qks_alpha2(D);
        bool has1 = false;
        for (uint32_t q : qks) if (__builtin_popcount(q) == 1) has1 = true;
        if (!has1) no_1qk++;
        int disj = 0;
        for (size_t i = 0; i < qks.size(); ++i)
            for (size_t j = i + 1; j < qks.size(); ++j)
                if ((qks[i] & qks[j]) == 0) disj++;
        if (disj < min_disj) min_disj = disj;
        if (disj == 0) {
            zero_disj++;
            double g = eval_wsqk_lb(n, qks, 300);
            if (g > max_gamma) max_gamma = g;
            if (zero_disj <= 2) {
                cout << "FOUND 2-OKP-FREE alpha<=2! n=" << n << " ori=" << oriented
                     << " qks=" << qks.size() << " gamma_lb=" << g << "\n";
                cout << "  arcs=[";
                bool first = true;
                for (int u = 0; u < n; ++u)
                    for (int v = 0; v < n; ++v)
                        if (D.has_arc(u, v)) { if (!first) cout << ","; first = false; cout << "(" << u << "," << v << ")"; }
                cout << "]\n" << flush;
            }
        }
    }
    cout << "A2 Case3 search n=" << n << " ori=" << oriented
         << ": tested=" << tested << " no_1qk=" << no_1qk
         << " zero_disj=" << zero_disj << " min_disj=" << min_disj
         << " max_gamma_on_0disj=" << fixed << setprecision(5) << max_gamma << "\n" << flush;
}

// Test 2: SC alpha<=2 with S_ok = empty: find MINIMUM beta_WLQK(D) and test B(I*) hypotheses!
void search_a2_min_wlqk(int n, bool oriented, int restarts, int steps, int seed) {
    mt19937 rng(seed);
    uniform_real_distribution<double> U(0.0, 1.0);
    double min_beta = 1.0;
    int sok0_found = 0;
    Digraph best_D(n);
    vector<double> best_w;

    for (int r = 0; r < restarts; ++r) {
        Digraph D(n);
        for (int u = 0; u < n; ++u) {
            for (int v = u + 1; v < n; ++v) {
                if (U(rng) < 0.80) {
                    if (U(rng) < 0.5) D.add_arc(u, v); else D.add_arc(v, u);
                    if (!oriented && U(rng) < 0.15) { D.add_arc(u, v); D.add_arc(v, u); }
                }
            }
        }
        if (!D.strongly_connected() || !D.alpha_le_2()) continue;
        auto qks = get_qks_alpha2(D);
        if (qks.empty()) continue;
        auto [beta, w] = eval_wlqk(D, qks, 120);
        int n1 = 0;
        for (uint32_t q : qks) if (__builtin_popcount(q) == 1) n1++;
        double cur_sc = beta + 0.05 * n1;

        for (int s = 0; s < steps; ++s) {
            double temp = 0.04 * pow(0.02, (double)s / steps);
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
            if (!cand.strongly_connected() || !cand.alpha_le_2()) continue;
            auto cqks = get_qks_alpha2(cand);
            if (cqks.empty()) continue;
            auto [cbeta, cw] = eval_wlqk(cand, cqks, 100);
            int cn1 = 0;
            for (uint32_t q : cqks) if (__builtin_popcount(q) == 1) cn1++;
            double csc = cbeta + 0.05 * cn1;
            if (csc <= cur_sc || U(rng) < exp((cur_sc - csc) / temp)) {
                D = cand; cur_sc = csc;
                if (cn1 == 0) {
                    sok0_found++;
                    auto [hb, hw] = eval_wlqk(D, cqks, 500);
                    if (hb < min_beta) {
                        min_beta = hb;
                        best_D = D;
                        best_w = hw;
                    }
                }
            }
        }
    }
    cout << "A2 SC S_ok=empty WLQK n=" << n << " ori=" << oriented
         << ": sok0_hits=" << sok0_found << " min_beta_WLQK=" << fixed << setprecision(5)
         << min_beta << "\n" << flush;
    if (sok0_found > 0) {
        cout << "  best arcs=[";
        bool first = true;
        for (int u = 0; u < n; ++u)
            for (int v = 0; v < n; ++v)
                if (best_D.has_arc(u, v)) { if (!first) cout << ","; first = false; cout << "(" << u << "," << v << ")"; }
        cout << "]\n" << flush;
    }
}

int main() {
    cout << "=== Probe 1: True P7^+ (Paley-7 + 7 pendant sinks) ===\n";
    {
        Digraph D(14);
        int qr[3] = {1, 2, 4};
        for (int i = 0; i < 7; ++i) {
            for (int d : qr) D.add_arc(i, (i + d) % 7);
            D.add_arc(i, i + 7);
        }
        // Exact 7 QKs of P7^+
        vector<uint32_t> qks;
        for (int x = 0; x < 7; ++x) {
            uint32_t q = (1u << x);
            for (int d : {3, 5, 6}) q |= (1u << (((x + d) % 7) + 7));
            qks.push_back(q);
        }
        int disj = 0;
        for (int i = 0; i < 7; ++i)
            for (int j = i + 1; j < 7; ++j)
                if ((qks[i] & qks[j]) == 0) disj++;
        cout << "P7^+ n=14: sf=" << D.source_free() << " qks=7 disj=" << disj
             << " gamma_lb=" << fixed << setprecision(5) << eval_wsqk_lb(14, qks, 500) << " (exact 3/7=0.42857)\n";
    }

    cout << "\n=== Probe 2: Alpha<=2 2-OKP-Free Case 3 Search ===\n";
    search_a2_2okp_free(6, true, 20000, 701);
    search_a2_2okp_free(7, true, 20000, 702);
    search_a2_2okp_free(8, true, 20000, 703);
    search_a2_2okp_free(9, true, 20000, 704);
    search_a2_2okp_free(10, true, 20000, 705);
    search_a2_2okp_free(8, false, 20000, 706);
    search_a2_2okp_free(10, false, 20000, 707);

    cout << "\n=== Probe 3: SC Alpha<=2 S_ok=empty Minimum beta_WLQK ===\n";
    search_a2_min_wlqk(8, true, 40, 600, 801);
    search_a2_min_wlqk(9, true, 40, 600, 802);
    search_a2_min_wlqk(10, true, 40, 600, 803);
    search_a2_min_wlqk(12, true, 30, 500, 804);
    search_a2_min_wlqk(10, false, 30, 500, 805);
    return 0;
}
