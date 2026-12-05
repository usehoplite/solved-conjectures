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

// Check if we can break max(Phi_QK, B(I*)-QK) >= W/2 and inspect what QK wins!
void probe_nonqk_istar() {
    mt19937 rng(20261205);
    int n = 7;
    uint32_t all = (1u << n) - 1;
    int found_nonqk = 0, found_break_BIstar = 0, found_break_B2 = 0, found_break_B12 = 0;
    int min_qk_num = 1000, min_qk_den = 1;
    bool printed_bistar = false;

    for (int trial = 0; trial < 200000; trial++) {
        // Plant I0 = {0, 1} or {0}, B0 = {5, 6} (or {6})
        Digraph D(n);
        bool two_is = (trial % 2 == 0);
        // Partition: I0, N1 (out of I0), R (dist 2), B0 (unreached)
        // Let B0 = {6} or {5, 6}, I0 = {0} or {0, 1}
        int b_start = (rng() % 2 == 0) ? 6 : 5;
        int i_end = two_is ? 2 : 1;
        // N1 = {i_end, ..., b_start-2}, R = {b_start-1} (or similar)
        int r_start = b_start - 1;
        if (r_start <= i_end) continue;
        // Add arcs I0 -> N1
        for (int u = 0; u < i_end; u++)
            for (int v = i_end; v < r_start; v++)
                if (rng() % 3 != 0) D.add(u, v);
        // Ensure every v in N1 has in-neighbor in I0
        for (int v = i_end; v < r_start; v++)
            if ((D.in[v] & ((1u << i_end) - 1)) == 0) D.add(rng() % i_end, v);
        // Add arcs N1 -> R
        for (int v = r_start; v < b_start; v++) {
            int u = i_end + rng() % (r_start - i_end);
            D.add(u, v);
            for (int u2 = i_end; u2 < r_start; u2++) if (rng() % 3 == 0) D.add(u2, v);
        }
        // Random arcs inside N1, R -> I0/N1/B0, B0 -> I0/N1/R (NO arcs from I0 u N1 to B0!)
        for (int u = i_end; u < r_start; u++)
            for (int v = u + 1; v < r_start; v++) {
                int r = rng() % 3;
                if (r == 0) D.add(u, v);
                else if (r == 1) D.add(v, u);
            }
        for (int r = r_start; r < b_start; r++) {
            for (int u = 0; u < r_start; u++) if (rng() % 2) D.add(r, u);
            for (int b = b_start; b < n; b++) {
                if (rng() % 2) D.add(r, b); else D.add(b, r);
            }
        }
        // B0 semicomplete, B0 -> I0, B0 -> N1 randomly
        for (int b = b_start; b < n; b++) {
            D.add(b, rng() % i_end);
            for (int u = 0; u < r_start; u++) if (rng() % 3 == 0) D.add(b, u);
            for (int b2 = b + 1; b2 < n; b2++) {
                if (rng() % 2) D.add(b, b2); else D.add(b2, b);
            }
        }
        if (!D.source_free() || !D.is_alpha_le_2()) continue;

        // Assign weights favoring I0 u N1
        vector<int> w(n, 1);
        for (int u = 0; u < r_start; u++) w[u] = 2 + rng() % 15;
        for (int u = r_start; u < n; u++) w[u] = 1 + rng() % 8;
        int W = accumulate(w.begin(), w.end(), 0);

        auto iss = D.all_is_a2();
        vector<uint32_t> qks;
        uint32_t v_qk = 0;
        for (auto S : iss) if (D.npp(S) == all) { qks.push_back(S); v_qk |= S; }

        // lex-max IS
        uint32_t I_star = 0;
        pair<int, int> best_lex = {-1, -1};
        for (auto S : iss) {
            uint32_t c = D.np(S);
            pair<int, int> val = {wmask(w, c), __builtin_popcount(c)};
            if (val > best_lex) { best_lex = val; I_star = S; }
        }
        uint32_t B_star = all ^ D.npp(I_star);
        if (B_star == 0) continue;
        found_nonqk++;

        // Compute 2*Phi_QK(v) for v in V_QK
        int max_2phi_qk = 0;
        for (int v = 0; v < n; v++) {
            if (!((v_qk >> v) & 1u)) continue;
            int npv = wmask(w, D.np(1u << v));
            uint32_t mqk = 0;
            for (int u = 0; u < n; u++) {
                if (u != v && !D.has(v, u) && !D.has(u, v)) {
                    if (D.npp((1u << v) | (1u << u)) == all) mqk |= 1u << u;
                }
            }
            max_2phi_qk = max(max_2phi_qk, 2 * npv + wmask(w, mqk));
        }
        int max_in_B = 0, max_hit_B = 0, max_qk = 0;
        for (auto q : qks) {
            int val = wmask(w, D.np(q));
            max_qk = max(max_qk, val);
            if ((q & B_star) == q) max_in_B = max(max_in_B, val);
            if ((q & B_star) != 0) max_hit_B = max(max_hit_B, val);
        }
        if (max_qk * min_qk_den < min_qk_num * W) {
            min_qk_num = max_qk; min_qk_den = W;
        }
        if (max_2phi_qk < W && 2 * max_in_B < W) {
            found_break_BIstar++;
            if (!printed_bistar) {
                printed_bistar = true;
                cout << "FOUND W7_break_BIstar (w>0):\n  w = [";
                for (int i = 0; i < n; i++) cout << w[i] << (i+1<n?",":"");
                cout << "] W=" << W << " 2*Phi_QK=" << max_2phi_qk << " in_B=" << max_in_B
                     << " hit_B=" << max_hit_B << " max_QK=" << max_qk << "\n  arcs = [";
                for (int u = 0; u < n; u++)
                    for (int v = 0; v < n; v++)
                        if (D.has(u, v)) cout << "(" << u << "," << v << "),";
                cout << "]\n";
            }
        }
        if (max_2phi_qk < W && 2 * max_hit_B < W) {
            found_break_B12++;
        }
    }
    cout << "Summary: non-QK I*=" << found_nonqk
         << ", break max(Phi_QK, in_B)=" << found_break_BIstar
         << ", break max(Phi_QK, hit_B)=" << found_break_B12
         << ", min max_QK/W=" << min_qk_num << "/" << min_qk_den << "\n";
}

int main() {
    probe_nonqk_istar();
    return 0;
}
