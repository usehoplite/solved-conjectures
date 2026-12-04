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

double mwu_strongsim(int n, const Digraph& D, const vector<uint32_t>& qks, int iters = 2000) {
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
                sc += w[n + i] * (((c >> i) & 1U) ? 0.0 : 1.0); // wait fixed below
            }
        }
        break;
    }
    // Clean implementation:
    fill(w.begin(), w.end(), 1.0 / (2 * n));
    fill(avg_in.begin(), avg_in.end(), 0.0);
    fill(avg_cov.begin(), avg_cov.end(), 0.0);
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
    // 1. Find smallest n=6 witness for d^+(v)=1, d^-(v)=1 (deg-(1,1)) restricted failure
    bool got_dout = false, got_din = false;
    for (int trial = 0; trial < 5000 && (!got_dout || !got_din); trial++) {
        int n = 6;
        Digraph C(n);
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++) {
                int r = rng() % 4;
                if (r == 0) C.add_arc(i, j);
                else if (r == 1) C.add_arc(j, i);
            }
        bool sf = true;
        for (int i = 0; i < n; i++) if (C.in[i] == 0) sf = false;
        if (!sf) continue;
        auto qksC = get_qks(C);
        for (int v = 0; v < n; v++) {
            int din = __builtin_popcount(C.in[v]);
            int dout = __builtin_popcount(C.out[v]);
            if (!got_dout && dout == 1 && din == 1) {
                int w = __builtin_ctz(C.out[v]);
                int u = __builtin_ctz(C.in[v]);
                if (__builtin_popcount(C.in[w]) < 2) continue;
                if (C.has_arc(w, u)) continue;
                // Build C - {v}
                Digraph Cp(n - 1);
                auto mapv = [&](int x) { return x < v ? x : x - 1; };
                for (int i = 0; i < n; i++) if (i != v)
                    for (int j = 0; j < n; j++) if (j != v && C.has_arc(i, j))
                        Cp.add_arc(mapv(i), mapv(j));
                auto qksCp = get_qks(Cp);
                unordered_set<uint32_t> s0;
                for (auto q : qksCp) {
                    uint32_t orig = 0;
                    for (int i = 0; i < n; i++) if (i != v && ((q >> mapv(i)) & 1U)) orig |= (1U << i);
                    s0.insert(orig);
                }
                vector<uint32_t> restr;
                for (auto q : qksC) if (s0.count(q & ~(1U << v))) restr.push_back(q);
                double b = mwu_strongsim(n, C, restr, 1500);
                if (b < 0.45) {
                    got_dout = true;
                    cout << "WITNESS_DOUT1_DIN1 n=" << n << " v=" << v << " u=" << u << " w=" << w << " beta=" << b << " arcs=[";
                    bool first = true;
                    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (C.has_arc(i, j)) {
                        if (!first) cout << ","; first = false;
                        cout << "(" << i << "," << j << ")";
                    }
                    cout << "]\n";
                }
            }
            if (!got_din && din == 1 && dout >= 2) {
                // Check C - {v} is source-free
                Digraph Cp(n - 1);
                auto mapv = [&](int x) { return x < v ? x : x - 1; };
                for (int i = 0; i < n; i++) if (i != v)
                    for (int j = 0; j < n; j++) if (j != v && C.has_arc(i, j))
                        Cp.add_arc(mapv(i), mapv(j));
                bool sf2 = true;
                for (int i = 0; i < n - 1; i++) if (Cp.in[i] == 0) sf2 = false;
                if (!sf2) continue;
                auto qksCp = get_qks(Cp);
                unordered_set<uint32_t> s0;
                for (auto q : qksCp) {
                    uint32_t orig = 0;
                    for (int i = 0; i < n; i++) if (i != v && ((q >> mapv(i)) & 1U)) orig |= (1U << i);
                    s0.insert(orig);
                }
                vector<uint32_t> restr;
                for (auto q : qksC) if (s0.count(q & ~(1U << v))) restr.push_back(q);
                double b = mwu_strongsim(n, C, restr, 1500);
                if (b < 0.45) {
                    got_din = true;
                    cout << "WITNESS_DIN1_DOUT2 n=" << n << " v=" << v << " u=" << __builtin_ctz(C.in[v]) << " beta=" << b << " arcs=[";
                    bool first = true;
                    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (C.has_arc(i, j)) {
                        if (!first) cout << ","; first = false;
                        cout << "(" << i << "," << j << ")";
                    }
                    cout << "]\n";
                }
            }
        }
    }
    return 0;
}
