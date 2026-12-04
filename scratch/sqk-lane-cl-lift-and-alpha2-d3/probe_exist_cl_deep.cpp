#include <bits/stdc++.h>
using namespace std;

// Test EXISTENTIAL-over-Q' Best-Pivot CL Safe Lift on larger & structured graphs!
// Also test: for a given (D, w), does there exist v s.t. SOME >=1/2 QK Q' of D-N+[v] lifts to >=1/2 QK of D?
// WAIT: Think about this mathematically!
// If Q is ANY QK of D with w(N+[Q]) >= 1/2 w(V), when is Q the CL lift of some Q' in D-N+[v]?
// Case 1: Pick v in Q. Then Q' = Q \ {v} is an independent set in H = D - N+[v].
//   When is Q' a QK of H? Whenever every z in H is 2-reached in H by Q'!
// Case 2: Pick v in N+(Q). Then Q' = Q is a subset of H = D - N+[v] ONLY IF N+[v] cap Q = empty,
//   which means v has NO out-arc to Q! (i.e., v in N+(Q) \ N-(Q)).
//   If Q is ALSO a QK of H = D - N+[v] AND w(N+_H[Q]) >= 1/2 w(H), then Q lifts to Q itself!
// WAIT A SECOND! Could EVERY QK Q of D with w(N+[Q]) >= 1/2 fail to be a CL lift from ANY v?!
// Let's test THIS directly by checking: on a digraph D, which QKs Q in Q(D) are CL-liftable from SOME v?!

struct Digraph {
    int n;
    uint32_t out[16], in[16];
    Digraph(int n=0): n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u<<v); in[v] |= (1u<<u); } }
    void del_arc(int u, int v) { out[u] &= ~(1u<<v); in[v] &= ~(1u<<u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1; }
};

vector<uint32_t> get_qks(const Digraph& D, uint32_t submask) {
    int verts[16], k = 0;
    for (int i = 0; i < D.n; ++i) if ((submask >> i) & 1) verts[k++] = i;
    vector<uint32_t> qks;
    if (k == 0) { qks.push_back(0); return qks; }
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forb) {
        if (idx == k) {
            if (cur == 0) return;
            uint32_t n1 = cur;
            for (int i = 0; i < k; ++i) if ((cur >> verts[i]) & 1) n1 |= (D.out[verts[i]] & submask);
            uint32_t n2 = n1;
            for (int i = 0; i < k; ++i) if ((n1 >> verts[i]) & 1) n2 |= (D.out[verts[i]] & submask);
            if ((n2 & submask) == submask) qks.push_back(cur);
            return;
        }
        int v = verts[idx];
        dfs(idx + 1, cur, forb);
        if (!((forb >> v) & 1)) dfs(idx + 1, cur | (1u<<v), forb | D.out[v] | D.in[v] | (1u<<v));
    };
    dfs(0, 0, 0);
    return qks;
}

uint32_t closed_out(const Digraph& D, uint32_t S, uint32_t submask) {
    uint32_t res = S;
    for (int i = 0; i < D.n; ++i) if ((S >> i) & 1) res |= D.out[i];
    return res & submask;
}

// Check if ALL QKs of D are CL-liftable, or what fraction are CL-liftable (ignoring weights first)
int main() {
    mt19937 rng(42);
    uniform_real_distribution<double> U(0, 1);
    int total = 0, has_unliftable_qk = 0, all_qks_unliftable = 0;
    for (int n : {6, 7, 8, 9}) {
        int unlift_cnt = 0, graphs = 500;
        for (int g = 0; g < graphs; ++g) {
            Digraph D(n);
            bool dig = (g % 2 == 1);
            double p = 0.4 + 0.4 * U(rng);
            for (int i = 0; i < n; ++i) for (int j = i+1; j < n; ++j) {
                if (dig) { if (U(rng)<p) D.add_arc(i,j); if (U(rng)<p) D.add_arc(j,i); }
                else if (U(rng)<p) { if (U(rng)<0.5) D.add_arc(i,j); else D.add_arc(j,i); }
            }
            uint32_t full = (1u << n) - 1;
            auto qksD = get_qks(D, full);
            set<uint32_t> liftable;
            for (int v = 0; v < n; ++v) {
                uint32_t H = full & ~((1u<<v) | D.out[v]);
                auto qksH = get_qks(D, H);
                for (uint32_t qp : qksH) {
                    uint32_t cov = closed_out(D, qp, full);
                    uint32_t Q = ((cov >> v) & 1) ? qp : (qp | (1u<<v));
                    liftable.insert(Q);
                }
            }
            int miss = 0;
            for (uint32_t Q : qksD) if (!liftable.count(Q)) miss++;
            if (miss > 0) unlift_cnt++;
            if (liftable.empty()) all_qks_unliftable++;
            total++;
        }
        cout << "n=" << n << " graphs_with_some_unliftable_QK=" << unlift_cnt << "/" << graphs << endl;
    }
    cout << "all_qks_unliftable=" << all_qks_unliftable << "/" << total << endl;
    return 0;
}
