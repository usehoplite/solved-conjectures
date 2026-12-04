#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[32], in[32];
    Digraph(int n_=0) : n(n_) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
    }
    inline void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    inline void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    inline bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_sc() const {
        uint32_t all = (n == 32 ? ~0u : ((1u << n) - 1u));
        uint32_t vis = 1u, q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = out[u] & ~vis; vis |= nxt; q |= nxt; }
        if (vis != all) return false;
        vis = 1u; q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = in[u] & ~vis; vis |= nxt; q |= nxt; }
        return vis == all;
    }
    bool is_acyclic(uint32_t mask) const {
        uint32_t rem = mask;
        while (rem) {
            uint32_t src = 0, m = rem;
            while (m) { int u = __builtin_ctz(m); m &= m - 1; if ((in[u] & rem) == 0) src |= (1u << u); }
            if (!src) return false;
            rem &= ~src;
        }
        return true;
    }
    bool is_2acyclic() const {
        uint32_t all = (1u << n) - 1u;
        int half = 1 << (n - 1);
        for (int s = 0; s < half; s++) {
            uint32_t a1 = (s << 1) | 1u, a2 = all ^ a1;
            if (is_acyclic(a1) && is_acyclic(a2)) return true;
        }
        return false;
    }
    void get_all_qks(vector<pair<uint32_t, uint32_t>>& qks, int limit = 50000) const {
        qks.clear();
        uint32_t all = (n == 32 ? ~0u : ((1u << n) - 1u));
        uint32_t reach2[32], rev2[32];
        memset(rev2, 0, sizeof(rev2));
        for (int i = 0; i < n; i++) {
            uint32_t r = (1u << i) | out[i];
            uint32_t m = out[i];
            while (m) { int u = __builtin_ctz(m); m &= m - 1; r |= out[u]; }
            reach2[i] = r;
            uint32_t mm = r;
            while (mm) { int v = __builtin_ctz(mm); mm &= mm - 1; rev2[v] |= (1u << i); }
        }
        function<void(uint32_t, uint32_t, uint32_t)> enum_indep =
            [&](uint32_t Q, uint32_t cov1, uint32_t avail) {
            if ((int)qks.size() >= limit) return;
            qks.push_back({Q, cov1});
            while (avail) {
                int v = __builtin_ctz(avail); avail &= avail - 1;
                enum_indep(Q | (1u << v), cov1 | (1u << v) | out[v], avail & ~(out[v] | in[v]));
            }
        };
        function<void(uint32_t, uint32_t, uint32_t, uint32_t)> dfs =
            [&](uint32_t Q, uint32_t cov1, uint32_t cov2, uint32_t avail) {
            if ((int)qks.size() >= limit) return;
            uint32_t uncov = all & ~cov2;
            if (!uncov) { enum_indep(Q, cov1, avail); return; }
            int best_cnt = 100; uint32_t best_cands = 0, m = uncov;
            while (m) {
                int u = __builtin_ctz(m); m &= m - 1;
                uint32_t cands = avail & rev2[u];
                int cnt = __builtin_popcount(cands);
                if (cnt == 0) return;
                if (cnt < best_cnt) { best_cnt = cnt; best_cands = cands; if (cnt == 1) break; }
            }
            uint32_t rem_avail = avail;
            while (best_cands) {
                int v = __builtin_ctz(best_cands); best_cands &= best_cands - 1;
                dfs(Q | (1u << v), cov1 | (1u << v) | out[v], cov2 | reach2[v],
                    rem_avail & ~((1u << v) | out[v] | in[v]));
                rem_avail &= ~(1u << v);
            }
        };
        dfs(0, 0, 0, all);
    }
    int count_2covers(const vector<pair<uint32_t, uint32_t>>& qks) const {
        uint32_t all = (n == 32 ? ~0u : ((1u << n) - 1u));
        int cnt = 0, m = (int)qks.size();
        for (int i = 0; i < m; i++)
            for (int j = i + 1; j < m; j++)
                if ((qks[i].first & qks[j].first) == 0 && ((qks[i].second | qks[j].second) == all)) cnt++;
        return cnt;
    }
    // Canonical form for n=7 (brute force over 7! = 5040 permutations)
    uint64_t canonical7() const {
        int p[7] = {0,1,2,3,4,5,6};
        uint64_t best = ~0ULL;
        do {
            uint64_t code = 0;
            for (int i = 0; i < 7; i++) {
                uint64_t row = 0;
                for (int j = 0; j < 7; j++) if (has_arc(p[i], p[j])) row |= (1ULL << j);
                code = (code << 7) | row;
            }
            if (code < best) best = code;
        } while (next_permutation(p, p + 7));
        return best;
    }
};

// Exhaustively enumerate ALL non-2-acyclic oriented digraphs on n=7 with Delta^- <= 3!
// Note: every non-2-acyclic oriented digraph on n=7 must have delta^- >= 2 and delta^+ >= 2
// (since n=6 is always 2-acyclic!). Also any subdigraph of a 2-acyclic digraph is 2-acyclic.
// Better: enumerate ALL 2^21 orientations of K_7 with Delta^- <= 4? Even faster:
// Every 7-vertex oriented digraph with Delta^- <= 3 and delta^-, delta^+ >= 2 has:
// in-degrees in {2, 3}, sum of in-degrees in [14, 21]!
// In fact, build vertex-by-vertex choosing in-neighborhoods of size 2 or 3 (pruning oriented & outdeg)!
// Actually, just enumerate ALL 7-vertex tournaments (2^21 = 2,097,152) — wait:
// Every oriented digraph with Delta^- <= 3 on 7 vertices has at most 21 arcs.
// Wait: if we fix vertex 0's out-neighbors (size 2,3,4,5) by symmetry, even simpler:
// Enumerate all 2^21 tournaments? That only covers |A|=21. To cover |A| <= 21:
// Since adding arcs can only destroy 2-acyclicity, ANY non-2-acyclic oriented digraph D on 7v
// with Delta^- <= 3 is a subdigraph of some 7v tournament T with Delta^-(T) <= ... wait, T might have Delta^- = 4!
// So instead, directly backtrack on the 21 unordered pairs {i, j}: 3 choices (i->j, j->i, none),
// pruning: indeg[x] <= 3, and indeg[x] + rem_inc[x] >= 2, outdeg[x] + rem_inc[x] >= 2,
// AND symmetry breaking on vertex 0: 0 has out-neighbors {1..d+}, in-neighbors {d++1..d++d-}!
void exhaustive_n7() {
    cout << "=== 1. EXHAUSTIVE CLASSIFICATION OF NON-2-ACYCLIC ORIENTED Delta^-<=3 ON n=7 ===" << endl;
    // Pairs of vertices
    vector<pair<int,int>> pairs;
    for (int i = 0; i < 7; i++)
        for (int j = i + 1; j < 7; j++) pairs.push_back({i, j});
    // Wait: Fix vertex 0's degree type (d+, d-) with d+ >= 2, d- in {2, 3}, d+ + d- <= 6!
    // Without loss of generality, 0 -> {1..d+}, {d+1..d++d-} -> 0, and remaining vertices non-adj to 0!
    // That fixes all 6 pairs involving 0! Only 15 pairs remain (3^15 = 14.3M, with pruning < 0.2s)!
    set<uint64_t> seen_non2;
    vector<Digraph> classes;
    long long leaves = 0;
    for (int d_in0 = 2; d_in0 <= 3; d_in0++) {
        for (int d_out0 = 2; d_out0 <= 6 - d_in0; d_out0++) {
            Digraph D(7);
            int indeg[7] = {0}, outdeg[7] = {0}, rem[7];
            for (int i = 0; i < 7; i++) rem[i] = 6;
            for (int j = 1; j <= 6; j++) { rem[0]--; rem[j]--; }
            for (int j = 1; j <= d_out0; j++) { D.add_arc(0, j); outdeg[0]++; indeg[j]++; }
            for (int j = d_out0 + 1; j <= d_out0 + d_in0; j++) { D.add_arc(j, 0); outdeg[j]++; indeg[0]++; }
            vector<pair<int,int>> rp;
            for (int i = 1; i < 7; i++)
                for (int j = i + 1; j < 7; j++) rp.push_back({i, j});
            // Precompute remaining incident count after index idx
            int rem_after[16][7];
            memset(rem_after, 0, sizeof(rem_after));
            for (int idx = 14; idx >= 0; idx--) {
                for (int v = 0; v < 7; v++) rem_after[idx][v] = rem_after[idx + 1][v];
                rem_after[idx][rp[idx].first]++;
                rem_after[idx][rp[idx].second]++;
            }
            function<void(int)> dfs = [&](int idx) {
                if (idx == 15) {
                    leaves++;
                    if (!D.is_2acyclic()) {
                        uint64_t c = D.canonical7();
                        if (seen_non2.insert(c).second) {
                            classes.push_back(D);
                        }
                    }
                    return;
                }
                int u = rp[idx].first, v = rp[idx].second;
                int ru = rem_after[idx + 1][u], rv = rem_after[idx + 1][v];
                // Option 1: u -> v
                if (indeg[v] + 1 <= 3 && indeg[u] + ru >= 2 && outdeg[v] + rv >= 2) {
                    D.add_arc(u, v); outdeg[u]++; indeg[v]++;
                    dfs(idx + 1);
                    D.del_arc(u, v); outdeg[u]--; indeg[v]--;
                }
                // Option 2: v -> u
                if (indeg[u] + 1 <= 3 && indeg[v] + rv >= 2 && outdeg[u] + ru >= 2) {
                    D.add_arc(v, u); outdeg[v]++; indeg[u]++;
                    dfs(idx + 1);
                    D.del_arc(v, u); outdeg[v]--; indeg[u]--;
                }
                // Option 3: no arc
                if (indeg[u] + ru >= 2 && outdeg[u] + ru >= 2 && indeg[v] + rv >= 2 && outdeg[v] + rv >= 2) {
                    dfs(idx + 1);
                }
            };
            dfs(0);
        }
    }
    cout << "  Exhaustive search leaves checked (d-,d+>=2, D-<=3): " << leaves << endl;
    cout << "  Total non-isomorphic non-2-acyclic oriented Delta^-<=3 digraphs on n=7: " << classes.size() << endl;
    for (size_t i = 0; i < classes.size(); i++) {
        const auto& D = classes[i];
        int arcs = 0;
        for (int v = 0; v < 7; v++) arcs += __builtin_popcount(D.out[v]);
        vector<pair<uint32_t, uint32_t>> qks;
        D.get_all_qks(qks);
        int c2 = D.count_2covers(qks);
        cout << "  Class #" << (i+1) << ": |A|=" << arcs << ", sc=" << D.is_sc()
             << ", #QKs=" << qks.size() << ", #2covers=" << c2 << ", in_degs=[";
        for (int v = 0; v < 7; v++) cout << __builtin_popcount(D.in[v]) << (v<6?",":"");
        cout << "], out_degs=[";
        for (int v = 0; v < 7; v++) cout << __builtin_popcount(D.out[v]) << (v<6?",":"");
        cout << "]" << endl;
    }
}

int main() {
    exhaustive_n7();

    cout << "\n=== 2. DEEP ADVERSARIAL SA FOR 0 2-DISJOINT-QK N^+-COVERS (n=8..18) ===" << endl;
    mt19937 rng(314159);
    long long grand_total = 0;
    for (int n = 8; n <= 18; n++) {
        int best_c2 = 1e9;
        int evals = 0;
        int restarts = (n <= 12 ? 80 : (n <= 15 ? 30 : 15));
        int steps = (n <= 12 ? 600 : (n <= 15 ? 250 : 100));
        for (int r = 0; r < restarts; r++) {
            Digraph D(n);
            bool init_ok = false;
            for (int tries = 0; tries < 200; tries++) {
                D = Digraph(n);
                vector<int> perm(n); iota(perm.begin(), perm.end(), 0);
                bool okb = true;
                for (int v = 0; v < n; v++) {
                    shuffle(perm.begin(), perm.end(), rng);
                    int target = (r % 3 != 0) ? 3 : (2 + (rng() % 2));
                    int deg = 0;
                    for (int u : perm) {
                        if (u == v || D.has_arc(v, u) || D.has_arc(u, v)) continue;
                        D.add_arc(u, v);
                        if (++deg == target) break;
                    }
                    if (deg < 1) { okb = false; break; }
                }
                if (okb && D.is_sc()) { init_ok = true; break; }
            }
            if (!init_ok) continue;
            auto eval = [&](const Digraph& G) -> int {
                vector<pair<uint32_t, uint32_t>> qks;
                G.get_all_qks(qks, 3000);
                if (qks.size() >= 3000) return 100000;
                return G.count_2covers(qks);
            };
            int cur = eval(D); evals++;
            if (cur < best_c2) best_c2 = cur;
            if (cur == 0) break;
            for (int s = 0; s < steps; s++) {
                Digraph cand = D;
                int op = rng() % 3;
                int v = rng() % n, u = rng() % n;
                if (u == v) continue;
                if (op == 0 && !cand.has_arc(u, v) && !cand.has_arc(v, u) && __builtin_popcount(cand.in[v]) < 3) {
                    cand.add_arc(u, v);
                } else if (op == 1 && cand.has_arc(u, v) && __builtin_popcount(cand.in[v]) > 1) {
                    cand.del_arc(u, v);
                } else {
                    if (cand.in[v] == 0 || cand.has_arc(u, v) || cand.has_arc(v, u)) continue;
                    vector<int> ins; uint32_t m = cand.in[v];
                    while (m) { ins.push_back(__builtin_ctz(m)); m &= m - 1; }
                    int w = ins[rng() % ins.size()];
                    cand.del_arc(w, v); cand.add_arc(u, v);
                }
                if (!cand.is_sc()) continue;
                int nc = eval(cand); evals++;
                if (nc < best_c2) best_c2 = nc;
                if (nc == 0) {
                    cout << "  [!!! SA FOUND 0 2-COVER at n=" << n << " !!!]" << endl;
                    cur = 0; break;
                }
                double temp = max(0.3, 4.0 * (1.0 - (double)s / steps));
                if (nc <= cur || exp((cur - nc) / temp) > (double)(rng() % 10000) / 10000.0) {
                    D = cand; cur = nc;
                }
            }
            if (best_c2 == 0) break;
        }
        grand_total += evals;
        cout << "  n=" << n << ": evals=" << evals << ", min_#2covers=" << best_c2 << endl;
    }
    cout << "Grand total SA evals=" << grand_total << endl;
    return 0;
}
