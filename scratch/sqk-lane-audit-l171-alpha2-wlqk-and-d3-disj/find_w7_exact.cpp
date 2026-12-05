#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add(int u, int v) { if (u != v) { out[u] |= 1u << v; in[v] |= 1u << u; } }
    void del(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has(int u, int v) const { return (out[u] >> v) & 1u; }
    bool source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    uint32_t np(uint32_t S) const {
        uint32_t r = S;
        for (uint32_t m = S; m; m &= m - 1) r |= out[__builtin_ctz(m)];
        return r;
    }
    uint32_t npp(uint32_t S) const { return np(np(S)); }
    bool is_alpha_le_2() const {
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++) {
                if (has(i, j) || has(j, i)) continue;
                for (int k = j + 1; k < n; k++)
                    if (!has(i, k) && !has(k, i) && !has(j, k) && !has(k, j)) return false;
            }
        return true;
    }
    vector<uint32_t> all_is_a2() const {
        vector<uint32_t> res;
        for (int i = 0; i < n; i++) {
            res.push_back(1u << i);
            for (int j = i + 1; j < n; j++)
                if (!has(i, j) && !has(j, i)) res.push_back((1u << i) | (1u << j));
        }
        return res;
    }
};

int wmask(const vector<int>& w, uint32_t mask) {
    int s = 0;
    for (uint32_t m = mask; m; m &= m - 1) s += w[__builtin_ctz(m)];
    return s;
}

struct EvalRes {
    int W, max_2phi, max_bistar, max_b2, max_b12, max_qk;
    uint32_t I_star, B_star, v_qk;
};

EvalRes evaluate(const Digraph& G, const vector<int>& wt) {
    int n = G.n;
    uint32_t all = (1u << n) - 1;
    int W = accumulate(wt.begin(), wt.end(), 0);
    auto iss = G.all_is_a2();
    vector<uint32_t> qks;
    uint32_t v_qk = 0;
    for (auto S : iss) if (G.npp(S) == all) { qks.push_back(S); v_qk |= S; }
    uint32_t I_star = 0;
    pair<int, int> best_lex = {-1, -1};
    for (auto S : iss) {
        uint32_t c = G.np(S);
        pair<int, int> val = {wmask(wt, c), __builtin_popcount(c)};
        if (val > best_lex) { best_lex = val; I_star = S; }
    }
    uint32_t B_star = all ^ G.npp(I_star);
    int max_2phi = 0;
    for (int v = 0; v < n; v++) {
        if (!((v_qk >> v) & 1u)) continue;
        int npv = wmask(wt, G.np(1u << v));
        uint32_t mqk = 0;
        for (int u = 0; u < n; u++)
            if (u != v && !G.has(v, u) && !G.has(u, v) && G.npp((1u << v) | (1u << u)) == all)
                mqk |= 1u << u;
        max_2phi = max(max_2phi, 2 * npv + wmask(wt, mqk));
    }
    int max_bistar = 0, max_b2 = 0, max_b12 = 0, max_qk = 0;
    for (auto q : qks) {
        int val = wmask(wt, G.np(q));
        max_qk = max(max_qk, val);
        if ((q & B_star) == q) max_bistar = max(max_bistar, val);
    }
    for (auto S : iss) {
        if (2 * wmask(wt, G.np(S)) <= W) continue;
        uint32_t BS = all ^ G.npp(S);
        if (!BS) continue;
        for (auto q : qks) {
            if ((q & BS) == q) {
                int val = wmask(wt, G.np(q));
                max_b12 = max(max_b12, val);
                if (__builtin_popcount(S) == 2) max_b2 = max(max_b2, val);
            }
        }
    }
    return {W, max_2phi, max_bistar, max_b2, max_b12, max_qk, I_star, B_star, v_qk};
}

int main() {
    mt19937 rng(2026001);
    int n = 7;
    bool got_bistar = false, got_b2 = false;
    for (int restart = 0; restart < 4000 && (!got_bistar || !got_b2); restart++) {
        // Start with a digraph where vertex 0 is NOT in V_QK: e.g. 0->1,2; 1,2->3; 4,5,6->0 and 4,5,6 semicomplete
        Digraph D(n);
        D.add(0, 1); D.add(0, 2); D.add(1, 3); D.add(2, 3);
        // 4,5,6 -> 0 (not reached by 0 in 2 steps!)
        D.add(4, 0); D.add(5, 0); D.add(6, 0);
        D.add(4, 5); D.add(5, 6); D.add(6, 4);
        // random extra arcs among {1,2,3} and from {4,5,6} to {1,2,3} and from {3} to {4,5,6}
        for (int u = 1; u <= 3; u++)
            for (int v = u + 1; v <= 3; v++)
                if (rng() % 2) D.add(u, v); else D.add(v, u);
        for (int b = 4; b <= 6; b++) {
            for (int u = 1; u <= 3; u++) {
                int r = rng() % 3;
                if (r == 0) D.add(b, u);
                else if (r == 1 && u == 3) D.add(u, b);
            }
        }
        // Ensure alpha<=2
        int tries = 0;
        while (!D.is_alpha_le_2() && tries++ < 30) {
            int u = rng() % n, v = rng() % n;
            if (u != v) D.add(u, v);
        }
        if (!D.source_free() || !D.is_alpha_le_2()) continue;
        vector<int> w = {10, 10, 10, 5, 1, 1, 1};
        for (int i = 0; i < n; i++) w[i] = max(1, w[i] + (int)(rng() % 5) - 2);

        auto cur = evaluate(D, w);
        auto score = [](const EvalRes& e, bool mode_b2) {
            double p = e.max_2phi / (2.0 * e.W);
            double b = (mode_b2 ? e.max_b2 : e.max_bistar) / (double)e.W;
            return max(p, b);
        };
        bool mode_b2 = (restart % 2 == 1);
        double cur_sc = score(cur, mode_b2);

        for (int step = 0; step < 200; step++) {
            Digraph D2 = D;
            vector<int> w2 = w;
            if (rng() % 2 == 0) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if (D2.has(u, v)) D2.del(u, v); else D2.add(u, v);
                if (!D2.source_free() || !D2.is_alpha_le_2()) continue;
            } else {
                int u = rng() % n;
                w2[u] = max(1, w2[u] + (int)(rng() % 9) - 4);
            }
            auto nx = evaluate(D2, w2);
            double nx_sc = score(nx, mode_b2);
            if (nx_sc < cur_sc || (nx_sc <= cur_sc + 0.01 && rng() % 100 < 5)) {
                D = D2; w = w2; cur = nx; cur_sc = nx_sc;
            }
            if (!got_bistar && cur.max_2phi < cur.W && 2 * cur.max_bistar < cur.W) {
                got_bistar = true;
                cout << "FOUND W7_break_BIstar (w>0): W=" << cur.W << " 2Phi_QK=" << cur.max_2phi
                     << " BI*=" << cur.max_bistar << " B12=" << cur.max_b12 << " maxQK=" << cur.max_qk << "\n";
                cout << "  w = ["; for (int i=0;i<n;i++) cout << w[i] << (i+1<n?",":""); cout << "]\n";
                cout << "  arcs = [";
                for (int u=0;u<n;u++) for (int v=0;v<n;v++) if (D.has(u,v)) cout << "(" << u << "," << v << "),";
                cout << "]\n";
            }
            if (!got_b2 && cur.max_2phi < cur.W && 2 * cur.max_b2 < cur.W) {
                got_b2 = true;
                cout << "FOUND W7_break_B2 (w>0): W=" << cur.W << " 2Phi_QK=" << cur.max_2phi
                     << " B2=" << cur.max_b2 << " B12=" << cur.max_b12 << " maxQK=" << cur.max_qk << "\n";
                cout << "  w = ["; for (int i=0;i<n;i++) cout << w[i] << (i+1<n?",":""); cout << "]\n";
                cout << "  arcs = [";
                for (int u=0;u<n;u++) for (int v=0;v<n;v++) if (D.has(u,v)) cout << "(" << u << "," << v << "),";
                cout << "]\n";
            }
            if (got_bistar && got_b2) break;
        }
    }
    cout << "Done: got_bistar=" << got_bistar << " got_b2=" << got_b2 << "\n";
    return 0;
}
