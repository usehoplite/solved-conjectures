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
                sc += w[n + i] * (((c >> i) & 1U) ? 0.0 : 1.0);
            }
            if (sc > best_score) { best_score = sc; best_j = j; }
        }
        uint32_t q = qks[best_j], c = cov[best_j];
        double sumw = 0.0;
        for (int i = 0; i < n; i++) {
            double v1 = ((q >> i) & 1U) ? 0.0 : 1.0;
            double v2 = ((c >> i) & 1U) ? 0.0 : 1.0;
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
    mt19937 rng(999);
    // Test 1: Does EVERY oriented source-free digraph C' with a vertex w (d^-(w) >= 1)
    // have a StrongSim(C') distribution with Pr[w in Q'] = 0?!
    int avoid_w_tested = 0, avoid_w_fail = 0;
    for (int trial = 0; trial < 3000; trial++) {
        int n = 4 + (rng() % 6); // n = 4..9
        Digraph D(n);
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++) {
                int r = rng() % 4;
                if (r == 0) D.add_arc(i, j);
                else if (r == 1) D.add_arc(j, i);
            }
        bool sf = true;
        for (int i = 0; i < n; i++) if (D.in[i] == 0) sf = false;
        if (!sf) continue;
        avoid_w_tested++;
        auto qks = get_qks(D);
        vector<uint32_t> qks_no0;
        for (auto q : qks) if (!(q & 1U)) qks_no0.push_back(q);
        double b = mwu_strongsim(n, D, qks_no0, 2000);
        if (b < 0.49) {
            avoid_w_fail++;
            if (avoid_w_fail <= 5) {
                cout << "avoid_w FAIL: n=" << n << " d-(0)=" << __builtin_popcount(D.in[0])
                     << " d+(0)=" << __builtin_popcount(D.out[0]) << " beta=" << b
                     << " #qks=" << qks.size() << " #qks_no0=" << qks_no0.size() << "\n";
            }
        }
    }
    cout << "avoid_w (Pr[w in Q']=0): tested=" << avoid_w_tested << " fail=" << avoid_w_fail << "\n";

    // Test 2: For d^+(v)=1 (v -> w=0, d^-(w) in C' is >= 1, N^+[w] cap N^-(v) = 0, d^-(v) >= 2),
    // test harder sparse graphs where d^-(w) in C' is 1 (so d^-_C(w) = 2)!
    int dout1_hard_tested = 0, dout1_hard_restr_fail = 0;
    for (int trial = 0; trial < 4000; trial++) {
        int n = 6 + (rng() % 4);
        Digraph C(n);
        int v = n - 1, w = 0;
        // Give w ONLY 1 in-neighbor in C' (vertex 1 -> 0)
        C.add_arc(1, 0);
        for (int i = 1; i < n - 1; i++)
            for (int j = i + 1; j < n - 1; j++) {
                int r = rng() % 3;
                if (r == 0) C.add_arc(i, j);
                else if (r == 1) C.add_arc(j, i);
            }
        // w=0 can have out-arcs to 2..n-2
        for (int j = 2; j < n - 1; j++) if (rng() % 3 == 0) C.add_arc(0, j);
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

        dout1_hard_tested++;
        auto qks_C = get_qks(C);
        auto qks_Cp = get_qks(Cp);
        unordered_set<uint32_t> s_cp(qks_Cp.begin(), qks_Cp.end());
        vector<uint32_t> restr;
        for (auto q : qks_C) if (s_cp.count(q & ~(1U << v))) restr.push_back(q);
        double b = mwu_strongsim(n, C, restr, 2000);
        if (b < 0.49) {
            dout1_hard_restr_fail++;
            if (dout1_hard_restr_fail <= 5) {
                cout << "dout1_hard restr FAIL: n=" << n << " beta=" << b << "\n";
            }
        }
    }
    cout << "dout1_hard (d^-_{C'}(w)=1): tested=" << dout1_hard_tested
         << " restr_fail=" << dout1_hard_restr_fail << "\n";
    return 0;
}
