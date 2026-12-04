#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint16_t out[16] = {};
    uint16_t in[16] = {};
    uint16_t all_mask = 0;

    Digraph(int n_ = 0) : n(n_), all_mask(n_ ? (uint16_t)((1u << n_) - 1) : 0) {}
    inline void add_arc(int u, int v) { if (u == v) return; out[u] |= (1u << v); in[v] |= (1u << u); }
    inline void rem_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    inline bool has_arc(int u, int v) const { return (out[u] >> v) & 1; }

    uint16_t closed_out(uint16_t S) const {
        uint16_t res = S, tmp = S;
        while (tmp) { int v = __builtin_ctz(tmp); tmp &= tmp - 1; res |= out[v]; }
        return res;
    }
    uint16_t open_out(uint16_t S) const {
        uint16_t res = 0, tmp = S;
        while (tmp) { int v = __builtin_ctz(tmp); tmp &= tmp - 1; res |= out[v]; }
        return res;
    }
    vector<uint16_t> maximal_qk_cov() const {
        uint16_t npp[16];
        for (int v = 0; v < n; v++) {
            uint16_t s = out[v] | (1u << v), tmp = out[v];
            while (tmp) { int w = __builtin_ctz(tmp); tmp &= tmp - 1; s |= out[w]; }
            npp[v] = s;
        }
        vector<uint16_t> covs;
        auto dfs = [&](auto& self, int idx, uint16_t forb, uint16_t n1, uint16_t n2) -> void {
            if (n2 == all_mask) covs.push_back(n1);
            for (int v = idx; v < n; v++) {
                if ((forb >> v) & 1) continue;
                self(self, v + 1, forb | out[v] | in[v] | (1u << v), n1 | out[v] | (1u << v), n2 | npp[v]);
            }
        };
        dfs(dfs, 0, 0, 0, 0);
        sort(covs.begin(), covs.end(), [](uint16_t a, uint16_t b) {
            int pa = __builtin_popcount(a), pb = __builtin_popcount(b);
            return pa != pb ? pa > pb : a > b;
        });
        covs.erase(unique(covs.begin(), covs.end()), covs.end());
        vector<uint16_t> mc;
        for (uint16_t m : covs) {
            bool sub = false;
            for (uint16_t mm : mc) if ((m & mm) == m) { sub = true; break; }
            if (!sub) mc.push_back(m);
        }
        return mc;
    }
};

struct DHRes { bool ok; int sols; int nodes; bool has_1kernel; };

DHRes solve_dh_strict(const Digraph& D, int cap = 50) {
    auto mc = D.maximal_qk_cov();
    if (mc.empty()) return {false, 0, 0, false};
    if (mc[0] == D.all_mask) return {true, 1, 1, true};
    int n = D.n, m = (int)mc.size();
    vector<vector<int>> dom(n);
    for (int x = 0; x < n; x++) {
        for (int i = 0; i < m; i++) if ((mc[i] >> x) & 1) dom[x].push_back(i);
        if (dom[x].empty()) return {false, 0, 0, false};
    }
    vector<int> chosen(n, -1);
    int sols = 0, nodes = 0;
    auto bt = [&](auto& self, vector<vector<int>>& cur_dom, int cnt) -> bool {
        nodes++;
        if (cnt == n) { sols++; return sols >= cap; }
        int bx = -1, bsz = 1e9;
        for (int x = 0; x < n; x++) if (chosen[x] == -1) {
            if ((int)cur_dom[x].size() < bsz) { bsz = (int)cur_dom[x].size(); bx = x; }
        }
        if (bsz == 0) return false;
        for (int cid : cur_dom[bx]) {
            chosen[bx] = cid;
            vector<vector<int>> nd = cur_dom;
            bool ok = true;
            for (int y = 0; y < n; y++) if (chosen[y] == -1) {
                if ((mc[cid] >> y) & 1) continue;
                auto& dy = nd[y];
                int w = 0;
                for (int j : dy) if ((mc[j] >> bx) & 1) dy[w++] = j;
                dy.resize(w);
                if (w == 0) { ok = false; break; }
            }
            if (ok && self(self, nd, cnt + 1)) { chosen[bx] = -1; return true; }
            chosen[bx] = -1;
        }
        return false;
    };
    bt(bt, dom, 0);
    return {sols > 0, sols, nodes, false};
}

int main() {
    mt19937_64 rng(20261204);

    // 1-kernel-free SA attack on DH for n = 8, 9, 10, 11, 12!
    for (int n : {8, 9, 10, 11, 12}) {
        int tested = 0, no1k_tested = 0, fail = 0;
        int min_sols = 1e9, max_nodes = 0;
        int restarts = (n <= 10 ? 30 : (n == 11 ? 20 : 10));
        int steps = (n <= 10 ? 300 : (n == 11 ? 200 : 120));
        for (int r = 0; r < restarts && !fail; r++) {
            Digraph D(n);
            int dens = 60 + (r % 4) * 10; // 60%, 70%, 80%, 90% (high density -> fewer 1-kernels!)
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++)
                    if ((int)(rng() % 100) < dens) {
                        if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                    }
            auto eval = [&](const Digraph& G) -> double {
                auto res = solve_dh_strict(G, 50);
                tested++;
                if (!res.ok) {
                    fail++;
                    cout << "!!! DH COUNTEREXAMPLE ON n=" << G.n << " !!!\n";
                    for (int a = 0; a < G.n; a++) {
                        cout << a << ":";
                        for (int b = 0; b < G.n; b++) if (G.has_arc(a, b)) cout << " " << b;
                        cout << "\n";
                    }
                    return -1e9;
                }
                if (res.has_1kernel) return 1000.0; // strongly penalize 1-kernels!
                no1k_tested++;
                if (res.sols < min_sols) min_sols = res.sols;
                if (res.nodes > max_nodes) max_nodes = res.nodes;
                // Drive down sols and drive up backtrack nodes!
                return (double)res.sols - 0.05 * min(res.nodes, 500);
            };
            double cur = eval(D);
            if (fail) break;
            for (int st = 0; st < steps; st++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                Digraph D2 = D;
                int op = rng() % 3;
                D2.rem_arc(u, v); D2.rem_arc(v, u);
                if (op == 1) D2.add_arc(u, v);
                else if (op == 2) D2.add_arc(v, u);
                double ns = eval(D2);
                if (fail) break;
                if (ns <= cur || (rng() % 100) < 8) { D = D2; cur = ns; }
            }
        }
        cout << "1-kernel-free DH SA n=" << n << ": tested=" << tested
             << " (1k-free=" << no1k_tested << ") fail=" << fail
             << " min_sols=" << min_sols << " max_nodes=" << max_nodes << "\n";
    }
    return 0;
}
