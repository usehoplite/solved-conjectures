#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1U << v);
        in[v] |= (1U << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1U; }
    uint32_t n1(uint32_t mask) const {
        uint32_t res = mask;
        for (int i = 0; i < n; i++) if ((mask >> i) & 1U) res |= out[i];
        return res;
    }
    uint32_t n2(uint32_t mask) const { return n1(n1(mask)); }
};

vector<uint32_t> get_qks(const Digraph& D) {
    int n = D.n;
    uint32_t full = (1U << n) - 1U;
    vector<uint32_t> adj(n, 0), qks;
    for (int i = 0; i < n; i++) adj[i] = D.out[i] | D.in[i];
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t mask, uint32_t forbid) {
        if (idx == n) {
            if (mask && D.n2(mask) == full) qks.push_back(mask);
            return;
        }
        dfs(idx + 1, mask, forbid);
        if (!((forbid >> idx) & 1U))
            dfs(idx + 1, mask | (1U << idx), forbid | adj[idx] | (1U << idx));
    };
    dfs(0, 0, 0);
    return qks;
}

// Multiplicative Weights Update (fast feasibility check for StrongSim on a given family of QKs)
// StrongSim: forall i, Pr[i in Q] <= 1/2 AND Pr[i in N+[Q]] >= 1/2
// Equivalently: maximize min_i min(1 - Pr[i in Q], Pr[i in N+[Q]]) >= 1/2.
double mwu_strongsim(int n, const Digraph& D, const vector<uint32_t>& qks, int iters = 4000) {
    int m = qks.size();
    if (m == 0) return 0.0;
    vector<uint32_t> cov(m);
    for (int j = 0; j < m; j++) cov[j] = D.n1(qks[j]);
    vector<double> w(2 * n, 1.0 / (2 * n));
    vector<double> avg_in(n, 0.0), avg_cov(n, 0.0);
    double eta = 0.2;
    for (int t = 1; t <= iters; t++) {
        int best_j = 0;
        double best_score = -1e18;
        for (int j = 0; j < m; j++) {
            double sc = 0.0;
            uint32_t q = qks[j], c = cov[j];
            for (int i = 0; i < n; i++) {
                sc += w[i] * (((q >> i) & 1U) ? 0.0 : 1.0);
                sc += w[n + i] * (((c >> i) & 1U) ? 1.0 : 0.0);
            }
            if (sc > best_score) { best_score = sc; best_j = j; }
        }
        uint32_t q = qks[best_j], c = cov[best_j];
        double sumw = 0.0;
        for (int i = 0; i < n; i++) {
            double v1 = ((q >> i) & 1U) ? 0.0 : 1.0;
            double v2 = ((c >> i) & 1U) ? 1.0 : 0.0;
            avg_in[i] += (1.0 - v1);
            avg_cov[i] += v2;
            w[i] *= exp(-eta * v1);
            w[n + i] *= exp(-eta * v2);
            sumw += w[i] + w[n + i];
        }
        for (int i = 0; i < 2 * n; i++) w[i] /= sumw;
    }
    double beta = 1.0;
    for (int i = 0; i < n; i++) {
        beta = min(beta, 1.0 - avg_in[i] / iters);
        beta = min(beta, avg_cov[i] / iters);
    }
    return beta;
}

// Check if a digraph C (oriented, source-free) has a dominated vertex or transitive-out arc
bool is_reduced_oriented(const Digraph& C) {
    int n = C.n;
    for (int i = 0; i < n; i++) {
        if (C.in[i] == 0) return false;
        if (C.out[i] & C.in[i]) return false; // digon
    }
    // No transitive-out arc u -> v with d^-(v) >= 2 and N^+(v) <= N^+[u]
    for (int u = 0; u < n; u++) {
        for (int v = 0; v < n; v++) {
            if (C.has_arc(u, v) && __builtin_popcount(C.in[v]) >= 2) {
                if ((C.out[v] & ~(C.out[u] | (1U << u))) == 0) return false;
            }
        }
    }
    return true;
}

int main() {
    mt19937 rng(42);
    int din1_tested = 0, din1_restr_fail = 0, din1_plus_swap_fail = 0;
    int dout1_tested = 0, dout1_restr_fail = 0, dout1_plus_sub_fail = 0;

    // Test 1: d^-(v) = 1 (u = 0 -> v, d^+(v) >= 2, C - {v} source-free)
    for (int trial = 0; trial < 2000; trial++) {
        int n = 6 + (rng() % 4); // n=6..9
        Digraph C(n);
        for (int i = 0; i < n - 1; i++)
            for (int j = i + 1; j < n - 1; j++) {
                int r = rng() % 3;
                if (r == 0) C.add_arc(i, j);
                else if (r == 1) C.add_arc(j, i);
            }
        int v = n - 1;
        C.add_arc(0, v);
        for (int j = 1; j < n - 1; j++) if (rng() % 2 == 0) C.add_arc(v, j);
        if (__builtin_popcount(C.out[v]) < 2) continue;
        Digraph Cp(n - 1);
        for (int i = 0; i < n - 1; i++)
            for (int j = 0; j < n - 1; j++)
                if (C.has_arc(i, j)) Cp.add_arc(i, j);
        bool sf = true;
        for (int i = 0; i < n - 1; i++) if (Cp.in[i] == 0) sf = false;
        if (!sf) continue;

        din1_tested++;
        auto qks_C = get_qks(C);
        auto qks_Cp = get_qks(Cp);
        unordered_set<uint32_t> s_cp(qks_Cp.begin(), qks_Cp.end());
        vector<uint32_t> restr, plus_swap;
        for (auto q : qks_C) {
            uint32_t q_nov = q & ~(1U << v);
            if (s_cp.count(q_nov)) restr.push_back(q);
            // Also allow Q that contains v (from C - N^+[v] - {u})
            if (s_cp.count(q_nov) || ((q >> v) & 1U)) plus_swap.push_back(q);
        }
        double b1 = mwu_strongsim(n, C, restr);
        if (b1 < 0.495) {
            din1_restr_fail++;
            if (din1_restr_fail <= 3) cout << "d^-(v)=1 restr FAIL: n=" << n << " beta=" << b1 << "\n";
        }
        double b2 = mwu_strongsim(n, C, plus_swap);
        if (b2 < 0.495) {
            din1_plus_swap_fail++;
            if (din1_plus_swap_fail <= 3) cout << "d^-(v)=1 plus_v FAIL: n=" << n << " beta=" << b2 << "\n";
        }
    }
    cout << "d^-(v)=1: tested=" << din1_tested << " restr_fail=" << din1_restr_fail
         << " plus_v_fail=" << din1_plus_swap_fail << "\n";

    // Test 2: d^+(v) = 1 (v -> w = 0, N^+[w] cap N^-(v) = empty, d^-(v) >= 2, C-{v} sf)
    for (int trial = 0; trial < 2000; trial++) {
        int n = 6 + (rng() % 4);
        Digraph C(n);
        for (int i = 0; i < n - 1; i++)
            for (int j = i + 1; j < n - 1; j++) {
                int r = rng() % 3;
                if (r == 0) C.add_arc(i, j);
                else if (r == 1) C.add_arc(j, i);
            }
        int v = n - 1, w = 0;
        C.add_arc(v, w);
        uint32_t Nw = C.out[w] | (1U << w);
        for (int j = 1; j < n - 1; j++)
            if (!((Nw >> j) & 1U) && (rng() % 2 == 0)) C.add_arc(j, v);
        if (__builtin_popcount(C.in[v]) < 2) continue;
        Digraph Cp(n - 1);
        for (int i = 0; i < n - 1; i++)
            for (int j = 0; j < n - 1; j++)
                if (C.has_arc(i, j)) Cp.add_arc(i, j);
        bool sf = true;
        for (int i = 0; i < n - 1; i++) if (Cp.in[i] == 0) sf = false;
        if (!sf) continue;

        dout1_tested++;
        auto qks_C = get_qks(C);
        auto qks_Cp = get_qks(Cp);
        unordered_set<uint32_t> s_cp(qks_Cp.begin(), qks_Cp.end());
        vector<uint32_t> restr, plus_sub;
        for (auto q : qks_C) {
            uint32_t q_nov = q & ~(1U << v);
            if (s_cp.count(q_nov)) restr.push_back(q);
            if (s_cp.count(q_nov) || ((q >> v) & 1U)) plus_sub.push_back(q);
        }
        double b1 = mwu_strongsim(n, C, restr);
        if (b1 < 0.495) {
            dout1_restr_fail++;
            if (dout1_restr_fail <= 3) cout << "d^+(v)=1 restr FAIL: n=" << n << " beta=" << b1 << "\n";
        }
        double b2 = mwu_strongsim(n, C, plus_sub);
        if (b2 < 0.495) {
            dout1_plus_sub_fail++;
            if (dout1_plus_sub_fail <= 3) cout << "d^+(v)=1 plus_v FAIL: n=" << n << " beta=" << b2 << "\n";
        }
    }
    cout << "d^+(v)=1: tested=" << dout1_tested << " restr_fail=" << dout1_restr_fail
         << " plus_v_fail=" << dout1_plus_sub_fail << "\n";
    return 0;
}
