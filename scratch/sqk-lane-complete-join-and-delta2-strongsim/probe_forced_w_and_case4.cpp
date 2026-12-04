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

double mwu_strongsim(int n, const Digraph& D, const vector<uint32_t>& qks, int iters = 3000) {
    int m = qks.size();
    if (m == 0) return 0.0;
    vector<uint32_t> cov(m);
    for (int j = 0; j < m; j++) cov[j] = D.n1(qks[j]);
    vector<double> w(2 * n, 1.0 / (2 * n));
    vector<double> avg_in(n, 0.0), avg_cov(n, 0.0);
    double eta = 0.25;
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

int main() {
    mt19937 rng(20261204);
    int forced_w_found = 0, restr_fail_d2 = 0, restr_fail_d1 = 0;
    for (int trial = 0; trial < 3000; trial++) {
        int n0 = 5 + (rng() % 4); // n0 = 5..8
        Digraph Cp(n0);
        for (int i = 0; i < n0; i++)
            for (int j = i + 1; j < n0; j++) {
                int r = rng() % 4;
                if (r == 0) Cp.add_arc(i, j);
                else if (r == 1) Cp.add_arc(j, i);
            }
        bool sf = true;
        for (int i = 0; i < n0; i++) if (Cp.in[i] == 0) sf = false;
        if (!sf) continue;
        auto qks0 = get_qks(Cp);
        vector<uint32_t> qks_no0;
        for (auto q : qks0) if (!(q & 1U)) qks_no0.push_back(q);
        if (mwu_strongsim(n0, Cp, qks_no0, 1500) >= 0.49) continue;
        forced_w_found++;

        // Now try ALL subsets N_in subset V(Cp) \ N^+[0] as N^-(v)!
        uint32_t avail = ((1U << n0) - 1U) & ~(Cp.out[0] | 1U);
        for (uint32_t sub = avail; sub > 0; sub = (sub - 1U) & avail) {
            int din_v = __builtin_popcount(sub);
            if (din_v == 0) continue;
            // Check if C_bad-free QKs of Cp still support StrongSim(Cp)!
            vector<uint32_t> good_qks0;
            for (auto q : qks0) {
                bool bad = ((q & 1U) != 0) && ((Cp.n1(q) & sub) == 0);
                if (!bad) good_qks0.push_back(q);
            }
            double b0 = mwu_strongsim(n0, Cp, good_qks0, 1500);
            if (b0 < 0.485) {
                // Also check restricted support on C!
                Digraph C(n0 + 1);
                for (int i = 0; i < n0; i++)
                    for (int j = 0; j < n0; j++)
                        if (Cp.has_arc(i, j)) C.add_arc(i, j);
                C.add_arc(n0, 0);
                for (int i = 0; i < n0; i++) if ((sub >> i) & 1U) C.add_arc(i, n0);
                auto qksC = get_qks(C);
                unordered_set<uint32_t> s0(qks0.begin(), qks0.end());
                vector<uint32_t> restr;
                for (auto q : qksC) if (s0.count(q & ~(1U << n0))) restr.push_back(q);
                double bC = mwu_strongsim(n0 + 1, C, restr, 2000);
                if (bC < 0.485) {
                    if (din_v >= 2) {
                        restr_fail_d2++;
                        if (restr_fail_d2 <= 3) {
                            cout << "d^+(v)=1, d^-(v)=" << din_v << " RESTR FAIL! n=" << (n0+1)
                                 << " b0=" << b0 << " bC=" << bC << " arcs:";
                            for (int i = 0; i < n0 + 1; i++)
                                for (int j = 0; j < n0 + 1; j++)
                                    if (C.has_arc(i, j)) cout << " " << i << "->" << j;
                            cout << "\n";
                        }
                    } else {
                        restr_fail_d1++;
                        if (restr_fail_d1 <= 2) {
                            cout << "d^+(v)=1, d^-(v)=1 RESTR FAIL! n=" << (n0+1)
                                 << " b0=" << b0 << " bC=" << bC << "\n";
                        }
                    }
                    break;
                }
            }
        }
    }
    cout << "forced_w_found=" << forced_w_found
         << " restr_fail_d2=" << restr_fail_d2
         << " restr_fail_d1=" << restr_fail_d1 << "\n";
    return 0;
}
