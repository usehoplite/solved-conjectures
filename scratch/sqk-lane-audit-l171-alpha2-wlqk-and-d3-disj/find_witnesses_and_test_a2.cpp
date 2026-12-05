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
    int alpha() const {
        int best = 0;
        function<void(int, int, uint32_t)> dfs = [&](int idx, int sz, uint32_t forbid) {
            if (sz + (n - idx) <= best) return;
            if (idx == n) { best = max(best, sz); return; }
            if (!((forbid >> idx) & 1u)) dfs(idx + 1, sz + 1, forbid | out[idx] | in[idx] | (1u << idx));
            dfs(idx + 1, sz, forbid);
        };
        dfs(0, 0, 0);
        return best;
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
    vector<uint32_t> all_qks() const {
        vector<uint32_t> res;
        uint32_t all = (1u << n) - 1;
        function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forbid) {
            if (idx == n) {
                if (cur && npp(cur) == all) res.push_back(cur);
                return;
            }
            dfs(idx + 1, cur, forbid);
            if (!((forbid >> idx) & 1u))
                dfs(idx + 1, cur | (1u << idx), forbid | out[idx] | in[idx] | (1u << idx));
        };
        dfs(0, 0, 0);
        return res;
    }
};

int wmask(const vector<int>& w, uint32_t mask) {
    int s = 0;
    for (uint32_t m = mask; m; m &= m - 1) s += w[__builtin_ctz(m)];
    return s;
}

// 1. Find W7_break_BIstar (w>0) and W7_break_B2 via SA on (D, w)
void find_w7_breaks() {
    mt19937 rng(314159);
    int n = 7;
    uint32_t all = (1u << n) - 1;
    bool got_bistar = false, got_b2 = false;
    for (int restart = 0; restart < 2000 && (!got_bistar || !got_b2); restart++) {
        Digraph D(n);
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++) {
                int r = rng() % 10;
                if (r < 4) D.add(i, j);
                else if (r < 8) D.add(j, i);
            }
        int tries = 0;
        while (!D.is_alpha_le_2() && tries++ < 40) D.add(rng() % n, rng() % n);
        if (!D.source_free() || !D.is_alpha_le_2()) continue;
        vector<int> w(n);
        for (int i = 0; i < n; i++) w[i] = 1 + rng() % 20;

        auto eval = [&](const Digraph& G, const vector<int>& wt) -> tuple<double, double, int, int, int, int, int> {
            int W = accumulate(wt.begin(), wt.end(), 0);
            auto iss = G.all_is_a2();
            vector<uint32_t> qks;
            uint32_t v_qk = 0;
            for (auto S : iss) if (G.npp(S) == all) { qks.push_back(S); v_qk |= S; }
            // lex-max IS
            uint32_t I_star = 0;
            pair<int, int> best_lex = {-1, -1};
            for (auto S : iss) {
                uint32_t c = G.np(S);
                pair<int, int> val = {wmask(wt, c), __builtin_popcount(c)};
                if (val > best_lex) { best_lex = val; I_star = S; }
            }
            uint32_t B_star = all ^ G.npp(I_star);
            // B2 union: union of B(I) for 2-element heavy ISs I with 2*w(N^+[I]) > W
            // B12 union: union of B(I) for 1- or 2-element heavy ISs I with 2*w(N^+[I]) > W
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
            int max_bistar = 0, max_b2 = 0, max_b12 = 0;
            for (auto q : qks) {
                int val = wmask(wt, G.np(q));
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
            double r_bistar = max(max_2phi / (2.0 * W), max_bistar / (double)W);
            double r_b2 = max(max_2phi / (2.0 * W), max_b2 / (double)W);
            return {r_bistar, r_b2, max_2phi, max_bistar, max_b2, max_b12, W};
        };

        auto cur = eval(D, w);
        for (int step = 0; step < 250; step++) {
            Digraph D2 = D;
            vector<int> w2 = w;
            if (rng() % 2 == 0) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if (D2.has(u, v)) D2.del(u, v); else D2.add(u, v);
                if (!D2.source_free() || !D2.is_alpha_le_2()) continue;
            } else {
                int u = rng() % n;
                w2[u] = max(1, w2[u] + (int)(rng() % 7) - 3);
            }
            auto nx = eval(D2, w2);
            double sc_cur = min(get<0>(cur), get<1>(cur));
            double sc_nx = min(get<0>(nx), get<1>(nx));
            if (sc_nx < sc_cur || (sc_nx <= sc_cur + 0.02 && rng() % 100 < 5)) {
                D = D2; w = w2; cur = nx;
            }
            auto [rb, rb2, m2p, mbi, mb2, mb12, W] = cur;
            if (!got_bistar && m2p < W && 2 * mbi < W) {
                got_bistar = true;
                cout << "FOUND W7_break_BIstar: W=" << W << " 2Phi=" << m2p << " BI*=" << mbi
                     << " B12=" << mb12 << "\n  w=[";
                for (int i = 0; i < n; i++) cout << w[i] << (i+1<n?",":"");
                cout << "]\n  arcs=[";
                for (int u = 0; u < n; u++) for (int v = 0; v < n; v++) if (D.has(u, v)) cout << "(" << u << "," << v << "),";
                cout << "]\n";
            }
            if (!got_b2 && m2p < W && 2 * mb2 < W) {
                got_b2 = true;
                cout << "FOUND W7_break_B2: W=" << W << " 2Phi=" << m2p << " B2=" << mb2
                     << " B12=" << mb12 << "\n  w=[";
                for (int i = 0; i < n; i++) cout << w[i] << (i+1<n?",":"");
                cout << "]\n  arcs=[";
                for (int u = 0; u < n; u++) for (int v = 0; v < n; v++) if (D.has(u, v)) cout << "(" << u << "," << v << "),";
                cout << "]\n";
            }
            if (got_bistar && got_b2) break;
        }
    }
}

// 2. Find W11_a3_noStrongP (non-semicomplete alpha=3 with 0 Strong P pairs)
void find_a3_nostrongp() {
    mt19937 rng(271828);
    int n = 10;
    uint32_t all = (1u << n) - 1;
    for (int restart = 0; restart < 500; restart++) {
        Digraph D(n);
        // Start from P7 on {0..6} + 3 extra vertices
        for (int i = 0; i < 7; i++) {
            D.add(i, (i+1)%7); D.add(i, (i+2)%7); D.add(i, (i+4)%7);
        }
        // Connect 7,8,9 with alpha<=3
        for (int s = 7; s < n; s++) {
            for (int u = 0; u < 7; u++) {
                int r = rng() % 3;
                if (r == 0) D.add(u, s);
                else if (r == 1) D.add(s, u);
            }
        }
        if (!D.source_free() || D.alpha() != 3) continue;
        auto qks = D.all_qks();
        int disj = 0, sp = 0;
        for (size_t i = 0; i < qks.size(); i++)
            for (size_t j = i + 1; j < qks.size(); j++)
                if ((qks[i] & qks[j]) == 0) {
                    disj++;
                    if ((D.np(qks[i]) | D.np(qks[j])) == all) sp++;
                }
        if (sp == 0 && disj > 0) {
            cout << "FOUND alpha=3 noStrongP (n=" << n << "): #QKs=" << qks.size()
                 << " disj=" << disj << " strongP=0\n  arcs=[";
            for (int u = 0; u < n; u++) for (int v = 0; v < n; v++) if (D.has(u, v)) cout << "(" << u << "," << v << "),";
            cout << "]\n";
            return;
        }
    }
}

int main() {
    find_w7_breaks();
    find_a3_nostrongp();
    return 0;
}
