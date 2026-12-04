#include <bits/stdc++.h>
using namespace std;

// Search for minimal oriented 2-vertex-connected / SC 3-acyclic digraphs that:
// 1) Fail Case-1 (no 3-acyclic partition with H=D[A1 u A2] sf and A3 <= N^+(H))
// 2) Fail Weak-Case-1 (no 3-acyclic partition with H=D[A1 u A2] sf)
// 3) Have 0 disjoint QK pairs (like P7^{ori} at n=15 -- can it happen at n <= 14 oriented?)
// 4) Also test StrongSim(D) and min |Q| / n across thousands of 3-acyclic SC digraphs!

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0) : n(n), out(n,0), in(n,0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool is_sc() const {
        for (int s = 0; s < n; s++) {
            uint32_t vis = (1u << s), q = (1u << s);
            while (q) {
                int u = __builtin_ctz(q); q &= q - 1;
                uint32_t nxt = out[u] & ~vis;
                vis |= nxt; q |= nxt;
            }
            if (vis != ((1u << n) - 1)) return false;
        }
        return true;
    }
    bool is_2vc() const {
        if (!is_sc()) return false;
        uint32_t allm = (1u << n) - 1;
        for (int rem = 0; rem < n; rem++) {
            int start = (rem == 0 ? 1 : 0);
            uint32_t vis = (1u << start), q = (1u << start);
            while (q) {
                int u = __builtin_ctz(q); q &= q - 1;
                uint32_t nxt = (out[u] | in[u]) & ~(1u << rem) & ~vis;
                vis |= nxt; q |= nxt;
            }
            if ((vis | (1u << rem)) != allm) return false;
        }
        return true;
    }
    vector<uint32_t> all_qks(int limit = 2000) const {
        uint32_t allm = (1u << n) - 1;
        vector<uint32_t> undir(n, 0), reach2(n, 0);
        for (int u = 0; u < n; u++) {
            undir[u] = out[u] | in[u];
            uint32_t r = (1u << u) | out[u];
            uint32_t o = out[u];
            while (o) { int v = __builtin_ctz(o); o &= o - 1; r |= out[v]; }
            reach2[u] = r;
        }
        vector<uint32_t> res;
        function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forb, uint32_t cov) {
            if ((int)res.size() >= limit) return;
            if (cov == allm) { res.push_back(cur); return; }
            uint32_t rem_cov = cov;
            for (int v = idx; v < n; v++)
                if (!((forb >> v) & 1)) rem_cov |= reach2[v];
            if (rem_cov != allm) return;
            for (int v = idx; v < n; v++) {
                if ((forb >> v) & 1) continue;
                dfs(v + 1, cur | (1u << v), forb | (1u << v) | undir[v], cov | reach2[v]);
            }
        };
        dfs(0, 0, 0, 0);
        return res;
    }
    // Check exact Case-1 and Weak-Case-1 for n <= 12
    pair<bool, bool> check_partitions() const {
        int N = 1 << n;
        vector<uint8_t> is_dag(N, 0);
        is_dag[0] = 1;
        for (int m = 1; m < N; m++) {
            uint32_t x = m;
            while (x) {
                int u = __builtin_ctz(x); x &= x - 1;
                if ((in[u] & m) == 0 && is_dag[m ^ (1 << u)]) { is_dag[m] = 1; break; }
            }
        }
        int allm = N - 1;
        bool has_case1 = false, has_weak1 = false;
        for (int A3 = 0; A3 < N; A3++) {
            if (!is_dag[A3]) continue;
            int H = allm ^ A3;
            if (H == 0) continue;
            // Check if H is source-free
            bool h_sf = true;
            uint32_t m = H;
            while (m) {
                int u = __builtin_ctz(m); m &= m - 1;
                if ((in[u] & H) == 0) { h_sf = false; break; }
            }
            if (!h_sf) continue;
            bool a3_cov = true;
            uint32_t nph = 0;
            m = H;
            while (m) { int u = __builtin_ctz(m); m &= m - 1; nph |= out[u]; }
            if ((A3 & ~nph) != 0) a3_cov = false;
            if (has_weak1 && (!a3_cov || has_case1)) continue;
            bool h_2acyc = false;
            for (int A1 = H; ; A1 = (A1 - 1) & H) {
                if (is_dag[A1] && is_dag[H ^ A1]) { h_2acyc = true; break; }
                if (A1 == 0) break;
            }
            if (!h_2acyc) continue;
            has_weak1 = true;
            if (a3_cov) { has_case1 = true; break; }
        }
        return {has_case1, has_weak1};
    }
};

int main() {
    mt19937 rng(12345);
    // SA searching for oriented SC 3-acyclic digraphs (n=8..14) minimizing #disjoint QK pairs
    // and checking Case-1 / Weak-Case-1 for n=8..11!
    for (int n : {8, 9, 10, 11, 12, 13, 14}) {
        int best_disj = 1e9;
        int best_min_qk = 0;
        int no_case1 = 0, no_weak1 = 0, evals = 0;
        Digraph best_D(n);
        for (int restart = 0; restart < 30; restart++) {
            // Fix a 3-acyclic partition part[0..n-1] in {0,1,2} (within same part only i->j allowed)
            vector<int> part(n);
            for (int i = 0; i < n; i++) part[i] = i % 3;
            Digraph D(n);
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++)
                    if (rng() % 100 < 40) {
                        if (part[i] == part[j]) D.add_arc(i, j);
                        else if (rng() & 1) D.add_arc(i, j);
                        else D.add_arc(j, i);
                    }
            // Make SC by adding a Hamiltonian cycle respecting part? Or just random flips until SC
            auto score = [&](const Digraph& G) -> int {
                if (!G.is_sc()) return 1000000;
                auto qks = G.all_qks(400);
                if (qks.empty()) return -1000000;
                int disj = 0;
                for (size_t i = 0; i < qks.size(); i++)
                    for (size_t j = i + 1; j < qks.size(); j++)
                        if ((qks[i] & qks[j]) == 0) disj++;
                return disj;
            };
            int cur_sc = score(D);
            for (int step = 0; step < 300; step++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if (u > v) swap(u, v);
                Digraph D2 = D;
                if (part[u] == part[v]) {
                    // toggle u -> v
                    if ((D2.out[u] >> v) & 1) D2.del_arc(u, v);
                    else D2.add_arc(u, v);
                } else {
                    // cycle: none -> u->v -> v->u -> none
                    int st = ((D2.out[u] >> v) & 1) ? 1 : (((D2.out[v] >> u) & 1) ? 2 : 0);
                    D2.del_arc(u, v); D2.del_arc(v, u);
                    int nst = (st + 1 + (rng() & 1)) % 3;
                    if (nst == 1) D2.add_arc(u, v);
                    else if (nst == 2) D2.add_arc(v, u);
                }
                int ns = score(D2);
                evals++;
                if (ns <= cur_sc || (ns < 1000000 && (rng() % 100 < 5))) {
                    D = D2; cur_sc = ns;
                    if (cur_sc < 1000000) {
                        if (cur_sc < best_disj) {
                            best_disj = cur_sc;
                            best_D = D;
                        }
                        auto qks = D.all_qks(400);
                        int mq = n;
                        for (auto q : qks) mq = min(mq, __builtin_popcount(q));
                        best_min_qk = max(best_min_qk, mq);
                    }
                }
            }
            if (n <= 11 && cur_sc < 1000000) {
                auto [c1, w1] = D.check_partitions();
                if (!c1) no_case1++;
                if (!w1) no_weak1++;
            }
        }
        cout << "n=" << n << ": evals=" << evals << ", min_disj_pairs=" << best_disj
             << ", max_min_QK_sz=" << best_min_qk << " (floor(n/2)=" << n/2 << ")";
        if (n <= 11) cout << ", no_case1=" << no_case1 << ", no_weak1=" << no_weak1;
        cout << "\n";
    }
    return 0;
}
