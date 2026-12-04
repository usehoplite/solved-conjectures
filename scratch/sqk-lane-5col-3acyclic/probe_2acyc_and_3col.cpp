#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[24], in[24];
    int col[24];
    uint32_t full;
    Digraph(int n_ = 0) : n(n_), full((1u << n_) - 1u) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
        memset(col, 0, sizeof(col));
    }
    inline void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    inline bool source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    inline uint32_t closed_out(uint32_t S) const {
        uint32_t r = S, m = S;
        while (m) { int v = __builtin_ctz(m); r |= out[v]; m &= m - 1; }
        return r;
    }
    void enum_qks(vector<uint32_t>& qks, int cap = 15000) const {
        qks.clear();
        auto dfs = [&](auto&& self, int idx, uint32_t cur, uint32_t forbid) -> void {
            if ((int)qks.size() >= cap) return;
            if (idx == n) {
                uint32_t n1 = closed_out(cur);
                uint32_t n2 = closed_out(n1);
                if (n2 == full) qks.push_back(cur);
                return;
            }
            self(self, idx + 1, cur, forbid);
            if (!((forbid >> idx) & 1u))
                self(self, idx + 1, cur | (1u << idx), forbid | out[idx] | in[idx] | (1u << idx));
        };
        dfs(dfs, 0, 0, 0);
    }
};

void enum_out_kernels(const Digraph& D, uint32_t mask, vector<uint32_t>& ks, int cap = 500) {
    ks.clear();
    vector<int> vs;
    for (int i = 0; i < D.n; i++) if ((mask >> i) & 1u) vs.push_back(i);
    int k = (int)vs.size();
    auto dfs = [&](auto&& self, int idx, uint32_t cur, uint32_t forbid) -> void {
        if ((int)ks.size() >= cap) return;
        if (idx == k) {
            if ((D.closed_out(cur) & mask) == mask) ks.push_back(cur);
            return;
        }
        int v = vs[idx];
        self(self, idx + 1, cur, forbid);
        if (!((forbid >> v) & 1u))
            self(self, idx + 1, cur | (1u << v), forbid | D.out[v] | D.in[v] | (1u << v));
    };
    dfs(dfs, 0, 0, 0);
}

int main() {
    mt19937 rng(98765);

    // 1. Test 2-acyclic Two Disjoint QKs AND 2-acyclic H^+!
    cout << "=== 1. SA for 2-acyclic Two Disjoint QKs & 2-acyclic H^+ ===\n";
    for (int test_hplus : {0, 1}) {
        for (int digons : {0, 1}) {
            for (int n : {8, 10, 12}) {
                int found = 0, min_good = 1e9;
                for (int trial = 0; trial < 30 && !found; trial++) {
                    Digraph D(n);
                    for (int i = 0; i < n; i++) D.col[i] = i % 2;
                    for (int u = 0; u < n; u++)
                        for (int v = u + 1; v < n; v++) {
                            if (D.col[u] == D.col[v]) {
                                if (rng() % 2) D.add_arc(u, v); // acyclic inside each class!
                            } else {
                                int r = rng() % (digons ? 4 : 3);
                                if (r == 0) D.add_arc(u, v);
                                else if (r == 1) D.add_arc(v, u);
                                else if (digons && r == 2) { D.add_arc(u, v); D.add_arc(v, u); }
                            }
                        }
                    for (int v = 0; v < n; v++) if (D.in[v] == 0) {
                        // Add arc from another vertex (preserving acyclicity if same class)
                        int u = rng() % n;
                        while (u == v || (D.col[u] == D.col[v] && u > v)) u = rng() % n;
                        D.add_arc(u, v);
                    }
                    auto eval = [&](const Digraph& G) -> double {
                        if (!G.source_free()) return 1e9;
                        vector<uint32_t> qks; G.enum_qks(qks, 5000);
                        if (qks.empty() || (int)qks.size() >= 5000) return 1e8;
                        int m = (int)qks.size();
                        vector<uint32_t> cov(m);
                        if (test_hplus) for (int i = 0; i < m; i++) cov[i] = G.closed_out(qks[i]);
                        int good = 0;
                        for (int i = 0; i < m; i++)
                            for (int j = i + 1; j < m; j++)
                                if ((qks[i] & qks[j]) == 0) {
                                    if (!test_hplus || (cov[i] | cov[j]) == G.full) good++;
                                }
                        if (good == 0) return -1000.0;
                        return (double)good;
                    };
                    double cur = eval(D);
                    for (int s = 0; s < 700; s++) {
                        if (cur < 0) {
                            found = 1;
                            cout << "!!! 2-ACYCLIC CE !!! hplus=" << test_hplus << " digons=" << digons
                                 << " n=" << n << "\nArcs:";
                            for (int u = 0; u < n; u++)
                                for (int v = 0; v < n; v++)
                                    if ((D.out[u] >> v) & 1u) cout << " (" << u << "," << v << ")";
                            cout << "\n" << flush;
                            break;
                        }
                        Digraph cand = D;
                        int u = rng() % n, v = rng() % n;
                        if (u == v) continue;
                        if (u > v) swap(u, v);
                        if (cand.col[u] == cand.col[v]) {
                            if ((cand.out[u] >> v) & 1u) { cand.out[u] &= ~(1u << v); cand.in[v] &= ~(1u << u); }
                            else cand.add_arc(u, v);
                        } else {
                            cand.out[u] &= ~(1u << v); cand.in[v] &= ~(1u << u);
                            cand.out[v] &= ~(1u << u); cand.in[u] &= ~(1u << v);
                            int op = rng() % (digons ? 4 : 3);
                            if (op == 0) cand.add_arc(u, v);
                            else if (op == 1) cand.add_arc(v, u);
                            else if (digons && op == 2) { cand.add_arc(u, v); cand.add_arc(v, u); }
                        }
                        double ns = eval(cand);
                        if (ns < 1e7) {
                            double temp = 1.5 * (1.0 - (double)s / 700.0) + 0.04;
                            if (ns <= cur || exp((cur - ns) / temp) > (double)rng() / rng.max()) {
                                D = cand; cur = ns;
                            }
                        }
                    }
                    if (cur >= 0 && (int)cur < min_good) min_good = (int)cur;
                }
                if (!found) cout << "2-acyclic hplus=" << test_hplus << " digons=" << digons
                                 << " n=" << n << " no CE (min_good=" << min_good << ")\n" << flush;
            }
        }
    }

    // 2. SA for 3-colorable sf: can an out-kernel K1 of C0 U C1 have NO disjoint QK Q2?
    cout << "\n=== 2. SA for 3-col sf: out-kernel K1 of C0 U C1 with NO disjoint QK ===\n";
    for (int digons : {0, 1}) {
        for (int n : {8, 10, 12}) {
            int found = 0;
            for (int trial = 0; trial < 30 && !found; trial++) {
                Digraph D(n);
                uint32_t C[3] = {0,0,0};
                for (int i = 0; i < n; i++) { D.col[i] = i % 3; C[D.col[i]] |= (1u << i); }
                for (int u = 0; u < n; u++)
                    for (int v = u + 1; v < n; v++) {
                        if (D.col[u] == D.col[v]) continue;
                        int r = rng() % (digons ? 4 : 3);
                        if (r == 0) D.add_arc(u, v);
                        else if (r == 1) D.add_arc(v, u);
                        else if (digons && r == 2) { D.add_arc(u, v); D.add_arc(v, u); }
                    }
                for (int v = 0; v < n; v++) if (D.in[v] == 0) {
                    int u = rng() % n; while (D.col[u] == D.col[v]) u = rng() % n;
                    D.add_arc(u, v);
                }
                auto eval = [&](const Digraph& G) -> double {
                    if (!G.source_free()) return 1e9;
                    vector<uint32_t> qks; G.enum_qks(qks, 5000);
                    if (qks.empty() || (int)qks.size() >= 5000) return 1e8;
                    vector<uint32_t> ks; enum_out_kernels(G, C[0] | C[1], ks, 200);
                    int min_disj = 1e9;
                    for (uint32_t k1 : ks) {
                        int cnt = 0;
                        for (uint32_t q : qks) if ((q & k1) == 0) cnt++;
                        if (cnt < min_disj) min_disj = cnt;
                    }
                    if (min_disj == 0) return -1000.0;
                    return (double)min_disj;
                };
                double cur = eval(D);
                for (int s = 0; s < 600; s++) {
                    if (cur < 0) {
                        found = 1;
                        cout << "!!! 3-COL K1 NO DISJOINT QK !!! digons=" << digons << " n=" << n << "\nArcs:";
                        for (int u = 0; u < n; u++)
                            for (int v = 0; v < n; v++)
                                if ((D.out[u] >> v) & 1u) cout << " (" << u << "," << v << ")";
                        cout << "\n" << flush;
                        break;
                    }
                    Digraph cand = D;
                    int u = rng() % n, v = rng() % n;
                    if (u == v || cand.col[u] == cand.col[v]) continue;
                    cand.out[u] &= ~(1u << v); cand.in[v] &= ~(1u << u);
                    cand.out[v] &= ~(1u << u); cand.in[u] &= ~(1u << v);
                    int op = rng() % (digons ? 4 : 3);
                    if (op == 0) cand.add_arc(u, v);
                    else if (op == 1) cand.add_arc(v, u);
                    else if (digons && op == 2) { cand.add_arc(u, v); cand.add_arc(v, u); }
                    double ns = eval(cand);
                    if (ns < 1e7) {
                        double temp = 1.5 * (1.0 - (double)s / 600.0) + 0.04;
                        if (ns <= cur || exp((cur - ns) / temp) > (double)rng() / rng.max()) {
                            D = cand; cur = ns;
                        }
                    }
                }
            }
            if (!found) cout << "3-col K1-disj digons=" << digons << " n=" << n << " no CE\n" << flush;
        }
    }
    return 0;
}
