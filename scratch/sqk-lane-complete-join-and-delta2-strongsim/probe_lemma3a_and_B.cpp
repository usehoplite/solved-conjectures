#include <bits/stdc++.h>
using namespace std;

int min_qk(int n, const vector<uint32_t>& out, uint32_t sub) {
    vector<int> verts;
    for (int i = 0; i < n; i++) if ((sub >> i) & 1U) verts.push_back(i);
    int k = verts.size();
    if (k == 0) return 0;
    vector<uint32_t> out_sub(k, 0), adj(k, 0);
    for (int i = 0; i < k; i++) {
        int u = verts[i];
        for (int j = 0; j < k; j++) {
            int v = verts[j];
            if ((out[u] >> v) & 1U) {
                out_sub[i] |= (1U << j);
                adj[i] |= (1U << j);
                adj[j] |= (1U << i);
            }
        }
    }
    uint32_t full = (1U << k) - 1U;
    int best = k + 1;
    function<void(int, uint32_t, uint32_t, int)> dfs = [&](int idx, uint32_t mask, uint32_t forbid, int sz) {
        if (sz >= best) return;
        if (idx == k) {
            uint32_t d1 = mask;
            for (int i = 0; i < k; i++) if ((mask >> i) & 1U) d1 |= out_sub[i];
            uint32_t d2 = d1;
            for (int i = 0; i < k; i++) if ((d1 >> i) & 1U) d2 |= out_sub[i];
            if (d2 == full) best = sz;
            return;
        }
        dfs(idx + 1, mask, forbid, sz);
        if (!((forbid >> idx) & 1U))
            dfs(idx + 1, mask | (1U << idx), forbid | adj[idx] | (1U << idx), sz + 1);
    };
    dfs(0, 0, 0, 0);
    return best;
}

int main() {
    mt19937 rng(777);
    int l3a_trials = 0, l3a_fails = 0;
    int genB_trials = 0, genB_fails = 0;
    int dag_trials = 0, dag_fails = 0;

    for (int t = 0; t < 5000; t++) {
        int n = 3 + (rng() % 10);
        double p = uniform_real_distribution<double>(0.1, 0.7)(rng);
        vector<uint32_t> out(n, 0), in(n, 0);
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if (uniform_real_distribution<double>(0, 1)(rng) < p) {
                    out[i] |= (1U << j);
                    in[j] |= (1U << i);
                }
        uint32_t S = 0;
        for (int i = 0; i < n; i++) if (in[i] == 0) S |= (1U << i);
        uint32_t full = (1U << n) - 1U;
        int qA = min_qk(n, out, full);
        int qB = min_qk(n, out, full ^ S);
        dag_trials++;
        if (qA + qB > n) {
            dag_fails++;
            if (dag_fails <= 3) cout << "DAG L3A FAIL n=" << n << " qA=" << qA << " qB=" << qB << "\n";
        }
        uint32_t B = (full ^ S) & rng();
        int qB2 = min_qk(n, out, B);
        genB_trials++;
        if (qA + qB2 > n) {
            genB_fails++;
            if (genB_fails <= 5) {
                cout << "DAG genB FAIL n=" << n << " qA=" << qA << " qB2=" << qB2
                     << " |B|=" << __builtin_popcount(B) << " |S|=" << __builtin_popcount(S) << "\n";
            }
        }
    }

    for (int t = 0; t < 5000; t++) {
        int n = 4 + (rng() % 9);
        double p = uniform_real_distribution<double>(0.1, 0.6)(rng);
        vector<uint32_t> out(n, 0), in(n, 0);
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++)
                if (i != j && uniform_real_distribution<double>(0, 1)(rng) < p) {
                    out[i] |= (1U << j);
                    in[j] |= (1U << i);
                }
        uint32_t S = 0;
        for (int i = 0; i < n; i++) if (in[i] == 0) S |= (1U << i);
        uint32_t full = (1U << n) - 1U;
        int qA = min_qk(n, out, full);
        int qB = min_qk(n, out, full ^ S);
        l3a_trials++;
        if (qA + qB > n) {
            l3a_fails++;
            if (l3a_fails <= 3) cout << "GEN L3A FAIL n=" << n << " qA=" << qA << " qB=" << qB << "\n";
        }
        uint32_t B = (full ^ S) & rng();
        int qB2 = min_qk(n, out, B);
        genB_trials++;
        if (qA + qB2 > n) {
            genB_fails++;
            if (genB_fails <= 5) {
                cout << "GEN genB FAIL n=" << n << " qA=" << qA << " qB2=" << qB2
                     << " |B|=" << __builtin_popcount(B) << " |S|=" << __builtin_popcount(S) << "\n";
            }
        }
    }

    cout << "DAG L3A: " << dag_trials << " fails=" << dag_fails << "\n";
    cout << "GEN L3A: " << l3a_trials << " fails=" << l3a_fails << "\n";
    cout << "genB (B disjoint from S): " << genB_trials << " fails=" << genB_fails << "\n";
    return 0;
}
