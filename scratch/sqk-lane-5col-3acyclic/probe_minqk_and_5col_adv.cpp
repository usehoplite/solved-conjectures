#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[24], in[24];
    int col[24];
    uint32_t full;
    Digraph(int n_ = 0) : n(n_), full((n_ == 32 ? ~0u : ((1u << n_) - 1u))) {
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
    void enum_qks(vector<uint32_t>& qks, int cap = 20000) const {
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

// Build Mycielski(Grotzsch) (n=23, chi=5, triangle-free!)
vector<pair<int,int>> mycielski_edges(int n, const vector<pair<int,int>>& edges) {
    // 0..n-1 original, n..2n-1 shadows, 2n apex
    vector<pair<int,int>> res = edges;
    for (auto [u, v] : edges) {
        res.push_back({u, n + v});
        res.push_back({v, n + u});
    }
    for (int i = 0; i < n; i++) res.push_back({n + i, 2 * n});
    return res;
}

int main() {
    mt19937 rng(202604);

    // 1. Test whether EVERY minimal QK in a 3-colorable sf digraph has a disjoint QK!
    cout << "=== 1. SA: 3-col sf digraph with a MINIMAL QK having NO disjoint QK ===\n";
    for (int digons : {0, 1}) {
        for (int n : {8, 10, 12}) {
            int found = 0;
            for (int trial = 0; trial < 30 && !found; trial++) {
                Digraph D(n);
                for (int i = 0; i < n; i++) D.col[i] = i % 3;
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
                    // Find minimal QKs
                    int m = (int)qks.size();
                    int min_disj = 1e9;
                    for (int i = 0; i < m; i++) {
                        bool is_min = true;
                        for (int j = 0; j < m; j++) {
                            if (i != j && (qks[j] & qks[i]) == qks[j]) { is_min = false; break; }
                        }
                        if (!is_min) continue;
                        int cnt = 0;
                        for (int j = 0; j < m; j++) if ((qks[i] & qks[j]) == 0) cnt++;
                        if (cnt < min_disj) min_disj = cnt;
                    }
                    if (min_disj == 0) return -1000.0;
                    return (double)min_disj;
                };
                double cur = eval(D);
                for (int s = 0; s < 600; s++) {
                    if (cur < 0) {
                        found = 1;
                        cout << "!!! 3-COL MINIMAL QK NO DISJOINT QK !!! digons=" << digons << " n=" << n << "\nArcs:";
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
            if (!found) cout << "3-col min-QK disj digons=" << digons << " n=" << n << " no CE\n" << flush;
        }
    }

    // 2. Test 50 random source-free orientations of Mycielski(Grotzsch) (n=23, chi=5, triangle-free!)
    cout << "\n=== 2. Mycielski(Grotzsch) (n=23, chi=5, triangle-free) Two Disjoint QKs & H^+ ===\n";
    vector<pair<int,int>> c5 = {{0,1},{1,2},{2,3},{3,4},{4,0}};
    auto grotzsch = mycielski_edges(5, c5);       // 11 vertices, chi=4
    auto mycg = mycielski_edges(11, grotzsch);    // 23 vertices, chi=5
    int tested = 0, disj_fail = 0, hplus_fail = 0;
    for (int t = 0; t < 100 && tested < 40; t++) {
        Digraph M(23);
        for (auto [u, v] : mycg) {
            if (rng() % 2) M.add_arc(u, v);
            else M.add_arc(v, u);
        }
        if (!M.source_free()) continue;
        tested++;
        // Sample QKs via fast randomized greedy CL to find disjoint pair and H^+ pair!
        vector<uint32_t> qks;
        vector<int> ord(23);
        iota(ord.begin(), ord.end(), 0);
        for (int r = 0; r < 400; r++) {
            shuffle(ord.begin(), ord.end(), rng);
            // Chvatal-Lovasz greedy QK
            uint32_t rem = M.full, Q = 0;
            // Recursive CL via iterative peeling
            vector<uint32_t> stack_u;
            uint32_t cur = M.full;
            while (cur) {
                int chosen = -1;
                for (int v : ord) if ((cur >> v) & 1u) { chosen = v; break; }
                stack_u.push_back(chosen);
                cur &= ~((1u << chosen) | M.out[chosen]);
            }
            for (int idx = (int)stack_u.size() - 1; idx >= 0; idx--) {
                int v = stack_u[idx];
                if ((M.out[v] & Q) == 0 && (M.in[v] & Q) == 0) Q |= (1u << v);
            }
            qks.push_back(Q);
        }
        sort(qks.begin(), qks.end());
        qks.erase(unique(qks.begin(), qks.end()), qks.end());
        bool has_disj = false, has_hp = false;
        int m = (int)qks.size();
        vector<uint32_t> cov(m);
        for (int i = 0; i < m; i++) cov[i] = M.closed_out(qks[i]);
        for (int i = 0; i < m && !has_hp; i++)
            for (int j = i + 1; j < m; j++)
                if ((qks[i] & qks[j]) == 0) {
                    has_disj = true;
                    if ((cov[i] | cov[j]) == M.full) { has_hp = true; break; }
                }
        if (!has_disj) disj_fail++;
        if (!has_hp) hplus_fail++;
    }
    cout << "Mycielski(Grotzsch) n=23 tested=" << tested << " disj_fail=" << disj_fail
         << " H^+_fail=" << hplus_fail << "\n" << flush;
    return 0;
}
