#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
    bool is_source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
};

vector<uint32_t> get_qks(const Digraph& D) {
    int n = D.n;
    uint32_t full = (1U << n) - 1U;
    vector<uint32_t> qks;
    vector<uint32_t> adj(n, 0);
    for (int i = 0; i < n; i++) adj[i] = (uint32_t)(D.out[i] | D.in[i]);

    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t mask, uint32_t forbid) {
        if (idx == n) {
            if (mask == 0) return;
            uint32_t d1 = mask;
            for (int i = 0; i < n; i++) if ((mask >> i) & 1U) d1 |= (uint32_t)D.out[i];
            uint32_t d2 = d1;
            for (int i = 0; i < n; i++) if ((d1 >> i) & 1U) d2 |= (uint32_t)D.out[i];
            if ((d2 & full) == full) qks.push_back(mask);
            return;
        }
        dfs(idx + 1, mask, forbid);
        if (!((forbid >> idx) & 1U)) {
            dfs(idx + 1, mask | (1U << idx), forbid | adj[idx] | (1U << idx));
        }
    };
    dfs(0, 0, 0);
    return qks;
}

double solve_strongsim_beta(const Digraph& D, const vector<uint32_t>& qks) {
    int n = D.n;
    int m = (int)qks.size();
    if (m == 0) return 0.0;
    vector<uint32_t> np(m);
    for (int j = 0; j < m; j++) {
        uint32_t mask = qks[j], d1 = mask;
        for (int i = 0; i < n; i++) if ((mask >> i) & 1U) d1 |= (uint32_t)D.out[i];
        np[j] = d1;
    }
    vector<double> w(n, 1.0 / (2 * n)), c(n, 1.0 / (2 * n));
    vector<double> p(m, 0.0);
    int T = 500;
    for (int it = 1; it <= T; it++) {
        int best_j = 0;
        double best_val = -1e18;
        for (int j = 0; j < m; j++) {
            double val = 0.0;
            uint32_t q = qks[j], nq = np[j];
            for (int v = 0; v < n; v++) {
                if ((nq >> v) & 1U) val += c[v];
                if (!((q >> v) & 1U)) val += w[v];
            }
            if (val > best_val) { best_val = val; best_j = j; }
        }
        p[best_j] += 1.0;
        double eta = 0.5 / sqrt((double)it);
        double sum = 0.0;
        uint32_t q = qks[best_j], nq = np[best_j];
        for (int v = 0; v < n; v++) {
            double gw = ((q >> v) & 1U) ? 0.0 : 1.0;
            double gc = ((nq >> v) & 1U) ? 1.0 : 0.0;
            w[v] *= exp(-eta * gw);
            c[v] *= exp(-eta * gc);
            sum += w[v] + c[v];
        }
        for (int v = 0; v < n; v++) { w[v] /= sum; c[v] /= sum; }
    }
    double primal = 1.0;
    for (int v = 0; v < n; v++) {
        double pq = 0.0, pnp = 0.0;
        for (int j = 0; j < m; j++) if (p[j] > 0) {
            if ((qks[j] >> v) & 1U) pq += p[j];
            if ((np[j] >> v) & 1U) pnp += p[j];
        }
        primal = min(primal, 1.0 - pq / T);
        primal = min(primal, pnp / T);
    }
    return max(primal, 0.0);
}

Digraph random_complete_join(int n1, int n2, mt19937& rng, double p_in1, double p_in2, double p_digon) {
    int n = n1 + n2;
    Digraph D(n);
    uniform_real_distribution<double> U(0.0, 1.0);
    for (int i = 0; i < n1; i++)
        for (int j = 0; j < n1; j++) if (i != j && U(rng) < p_in1) D.add_arc(i, j);
    for (int i = n1; i < n; i++)
        for (int j = n1; j < n; j++) if (i != j && U(rng) < p_in2) D.add_arc(i, j);
    for (int i = 0; i < n1; i++) {
        for (int j = n1; j < n; j++) {
            double r = U(rng);
            if (r < p_digon) { D.add_arc(i, j); D.add_arc(j, i); }
            else if (r < p_digon + (1.0 - p_digon) * 0.5) D.add_arc(i, j);
            else D.add_arc(j, i);
        }
    }
    return D;
}

int main() {
    mt19937 rng(20261204);

    cout << "=== PROBE 1: StrongSim(C) on Arbitrary Complete Joins C = H1 bowtie H2 ===" << endl;
    int total_cj = 0, low_beta = 0;
    double min_primal = 1.0;
    for (int trial = 0; trial < 8000; trial++) {
        int n = 5 + (rng() % 7);
        int n1 = 1 + (rng() % (n - 1));
        int n2 = n - n1;
        double p1 = (rng() % 5) * 0.2;
        double p2 = (rng() % 5) * 0.2;
        double pd = (rng() % 3) * 0.15;
        Digraph D = random_complete_join(n1, n2, rng, p1, p2, pd);
        if (!D.is_source_free()) continue;
        total_cj++;
        auto qks = get_qks(D);
        double b = solve_strongsim_beta(D, qks);
        if (b < min_primal) min_primal = b;
        if (b < 0.48) {
            low_beta++;
            if (low_beta <= 3) {
                cout << "  LOW BETA: n=" << n << " (n1=" << n1 << ", n2=" << n2 << ") b_lb=" << b << " #qks=" << qks.size() << endl;
            }
        }
    }
    cout << "  Tested " << total_cj << " random source-free complete joins (n=5..11): low_beta(<0.48)=" << low_beta
         << ", min_primal_lb=" << fixed << setprecision(4) << min_primal << endl;

    cout << "\n=== PROBE 2: Integral SQK on Heavy-Side Source-Bearing Complete Joins C = H1 bowtie H2 ===" << endl;
    int total_h2 = 0, sqk_fail = 0, q2_exists = 0, q1_small = 0;
    int max_min_qk_ratio_num = 0, max_min_qk_ratio_den = 1;
    for (int trial = 0; trial < 10000; trial++) {
        int n2 = 2 + (rng() % 3);
        int n1 = n2 + 2 + (rng() % 6);
        int n = n1 + n2;
        if (n > 14) continue;
        Digraph D(n);
        uniform_real_distribution<double> U(0.0, 1.0);
        int dag_mode = rng() % 3;
        if (dag_mode == 0) {
            for (int i = 0; i < n1; i++)
                for (int j = i + 1; j < n1; j++)
                    if (U(rng) < 0.35) D.add_arc(i, j);
        } else if (dag_mode == 1) {
            for (int i = 0; i < n1 - 1; i++)
                if (U(rng) < 0.5) D.add_arc(i, n1 - 1);
        } else {
            int ns = 1 + (rng() % n1);
            for (int i = 0; i < n1; i++)
                for (int j = ns; j < n1; j++)
                    if (i != j && U(rng) < 0.3) D.add_arc(i, j);
        }
        for (int i = n1; i < n; i++)
            for (int j = n1; j < n; j++)
                if (i != j && U(rng) < 0.4) D.add_arc(i, j);
        for (int i = 0; i < n1; i++) {
            for (int j = n1; j < n; j++) {
                if (U(rng) < 0.5) D.add_arc(i, j);
                else D.add_arc(j, i);
            }
        }
        if (!D.is_source_free()) continue;
        total_h2++;
        auto qks = get_qks(D);
        int min_sz = n + 1;
        bool has_q_in_h2 = false;
        bool has_small_in_h1 = false;
        uint32_t h1_mask = (1U << n1) - 1U;
        for (uint32_t q : qks) {
            int sz = __builtin_popcount(q);
            min_sz = min(min_sz, sz);
            if ((q & h1_mask) == 0) has_q_in_h2 = true;
            else if (sz <= n / 2) has_small_in_h1 = true;
        }
        if (has_q_in_h2) q2_exists++;
        if (has_small_in_h1) q1_small++;
        if (min_sz > n / 2) sqk_fail++;
        if (min_sz * max_min_qk_ratio_den > max_min_qk_ratio_num * n) {
            max_min_qk_ratio_num = min_sz;
            max_min_qk_ratio_den = n;
        }
    }
    cout << "  Tested " << total_h2 << " heavy-side source-bearing complete joins: sqk_fail=" << sqk_fail
         << ", has_QK_in_H2=" << q2_exists << "/" << total_h2
         << ", has_small_QK_in_H1=" << q1_small << "/" << total_h2
         << ", max(min|Q|/n)=" << max_min_qk_ratio_num << "/" << max_min_qk_ratio_den << endl;

    return 0;
}
