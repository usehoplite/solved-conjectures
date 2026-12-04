#include <bits/stdc++.h>
using namespace std;

struct Digraph64 {
    int n;
    vector<uint64_t> out, in;
    Digraph64(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add(int u, int v) { if (u != v) { out[u] |= (1ULL << v); in[v] |= (1ULL << u); } }
    uint64_t nonadj(int v) const {
        uint64_t all = (1ULL << n) - 1;
        return all & ~(out[v] | in[v] | (1ULL << v));
    }
    uint64_t nplus(uint64_t m) const {
        uint64_t r = m;
        uint64_t t = m;
        while (t) { int u = __builtin_ctzll(t); r |= out[u]; t &= t - 1; }
        return r;
    }
    bool is_qk_sub(uint64_t m, uint64_t sub) const {
        if ((m & sub) != m) return false;
        uint64_t t = m;
        while (t) { int u = __builtin_ctzll(t); if (out[u] & m) return false; t &= t - 1; }
        uint64_t d1 = m | (nplus(m) & sub);
        uint64_t d2 = d1 | (nplus(d1) & sub);
        return d2 == sub;
    }
    vector<uint64_t> qks_sub(uint64_t sub, int max_verts = 12) const {
        vector<int> verts;
        uint64_t t = sub;
        while (t) { verts.push_back(__builtin_ctzll(t)); t &= t - 1; }
        if ((int)verts.size() > max_verts) return {~0ULL};
        if (verts.empty()) return {0ULL};
        vector<uint64_t> res;
        function<void(int, uint64_t, uint64_t)> dfs = [&](int idx, uint64_t cur, uint64_t forb) {
            if (idx == (int)verts.size()) {
                if (cur && is_qk_sub(cur, sub)) res.push_back(cur);
                return;
            }
            int v = verts[idx];
            dfs(idx + 1, cur, forb);
            if (!(forb & (1ULL << v))) dfs(idx + 1, cur | (1ULL << v), forb | out[v] | in[v]);
        };
        dfs(0, 0, 0);
        return res;
    }
};

int main() {
    // 35-vertex Z_5-symmetric digraph:
    // H = {0..4} (T_5: k -> k+1, k+2 mod 5)
    // W_k = {5+3k..7+3k} (C_3), C_k = {20+3k..22+3k} (C_3)
    // Fixed:
    //   H: k -> k+1, k+2
    //   W_k -> h_k; W_k -> h_{k-1} (optional: 0=none, 1=W_k->h_{k-1})
    //   W_k -> h_{k-2} (optional: 0=none, 1=W_k->h_{k-2})
    //   W_k non-adj h_{k+1}, h_{k+2} (so h_k -> h_{k+1},h_{k+2} NEVER hits W_k!)
    //   C_k non-adj h_k; C_k -> W_k matching, W_k -> C_k non-matching
    //   C_k -> W_{k-1}, W_{k-2} (so C_k dominates M(h_k)!)
    //   C_k -> h_{k-1}, h_{k-2} (so h_k has NO arc to C_{k+1}, C_{k+2}!)
    //   h_k -> C_{k-1}, C_{k-2} (so C_k only beats h_{k-1}, h_{k-2} = 2/5!)
    // Free Z_5-symmetric block relations:
    //   r_WW1 (W_k vs W_{k+1}), r_WW2 (W_k vs W_{k+2}) in {0:none, 1:+, 2:-}
    //   r_CC1 (C_k vs C_{k+1}), r_CC2 (C_k vs C_{k+2}) in {0:none, 1:+, 2:-}
    //   r_CW1 (C_k vs W_{k+1}), r_CW2 (C_k vs W_{k+2}) in {0:none, 2:W->C} (note: C_k->W_{k+1} would allow h_{k+1}->C_k->W_{k+1}!)
    mt19937 rng(555);
    int tested = 0, blocked_all_h = 0;
    int best_max_h = 5;
    for (int trial = 0; trial < 4000; trial++) {
        int w_h1 = rng() % 2; // W_k -> h_{k-1}?
        int w_h2 = (w_h1 == 0) ? (rng() % 2) : 0; // keep W_k beating <= 2 vertices of H!
        int r_WW1 = rng() % 3, r_WW2 = rng() % 3;
        int r_CC1 = rng() % 3, r_CC2 = rng() % 3;
        int r_CW1 = (rng() % 2) ? 2 : 0; // W_{k+1} -> C_k or none
        int r_CW2 = (rng() % 2) ? 2 : 0; // W_{k+2} -> C_k or none
        // Note: if w_h1 == 0, then h_{k-1} is non-adj to W_k, so W_{k+1} is in M(h_k)!
        // To keep M(h_k) small and dominated by C_k, set w_h1 = 1 and w_h2 = 0 (or w_h1=1, w_h2=1 -> W_k beats 3/5).
        // Wait: if w_h1=1, W_k -> h_k, h_{k-1} (beats 2/5!). And h_{k-2} non-adj W_k => W_{k+2} in M(h_k)!
        // If W_{k+2} is in M(h_k), we need C_k -> W_{k+2}? Wait: h_k -> C_{k-2} -> W_k if C_k -> W_{k+2}!
        // YES! So ONLY w_h1=1, w_h2=1 makes M(h_k) = C_k U W_{k-1} U W_{k-2} (no W_{k+1}, W_{k+2} in M(h_k))!
        // WAIT: if we use W_k -> h_k, h_{k-1} (2/5) AND h_{k-2} -> W_k? If h_{k-2} -> W_k, then C_k -> h_{k-2} -> W_k breaks h_k!
        // Unless C_k does NOT beat h_{k-2}! Instead h_{k-2} -> C_k? No, then h_{k-2} -> C_k -> W_{k-2} breaks h_{k-2}!
        // So make C_k NON-ADJ to h_{k-2}? Let's just let the loop test w_h1, w_h2 in {0, 1}!
        int n = 35;
        Digraph64 D(n);
        auto W = [&](int k, int i) { return 5 + 3 * ((k + 5) % 5) + i; };
        auto C = [&](int k, int i) { return 20 + 3 * ((k + 5) % 5) + i; };
        for (int k = 0; k < 5; k++) {
            D.add(k, (k + 1) % 5);
            D.add(k, (k + 2) % 5);
            for (int i = 0; i < 3; i++) {
                D.add(W(k, i), W(k, (i + 1) % 3));
                D.add(C(k, i), C(k, (i + 1) % 3));
                D.add(W(k, i), k);
                if (w_h1) D.add(W(k, i), (k + 4) % 5);
                if (w_h2) D.add(W(k, i), (k + 3) % 5);
                D.add(C(k, i), W(k, i));
                for (int j = 0; j < 3; j++) {
                    if (i != j) D.add(W(k, i), C(k, j));
                    D.add(C(k, i), W(k + 4, j));
                    D.add(C(k, i), W(k + 3, j));
                }
                D.add(C(k, i), (k + 4) % 5);
                D.add(C(k, i), (k + 3) % 5);
                D.add(k, C(k + 4, i));
                D.add(k, C(k + 3, i));
            }
            for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) {
                if (r_WW1 == 1) D.add(W(k, i), W(k + 1, j));
                else if (r_WW1 == 2) D.add(W(k + 1, j), W(k, i));
                if (r_WW2 == 1) D.add(W(k, i), W(k + 2, j));
                else if (r_WW2 == 2) D.add(W(k + 2, j), W(k, i));
                if (r_CC1 == 1) D.add(C(k, i), C(k + 1, j));
                else if (r_CC1 == 2) D.add(C(k + 1, j), C(k, i));
                if (r_CC2 == 1) D.add(C(k, i), C(k + 2, j));
                else if (r_CC2 == 2) D.add(C(k + 2, j), C(k, i));
                if (r_CW1 == 2) D.add(W(k + 1, j), C(k, i));
                if (r_CW2 == 2) D.add(W(k + 2, j), C(k, i));
            }
        }
        // By Z_5 x Z_3 symmetry, check reps v = 0 (H), v = 5 (W_0[0]), v = 20 (C_0[0])!
        uint64_t all = (1ULL << n) - 1;
        bool skip = false;
        int max_h = 0, total_lifts = 0, h_lifts = 0;
        for (int rep_v : {0, 5, 20}) {
            uint64_t mv = D.nonadj(rep_v);
            auto qm = D.qks_sub(mv, 12);
            if (!qm.empty() && qm[0] == ~0ULL) { skip = true; break; }
            for (uint64_t q : qm) {
                uint64_t cand = (1ULL << rep_v) | q;
                if (D.is_qk_sub(cand, all)) {
                    total_lifts++;
                    if (rep_v == 0) h_lifts++;
                    int pc = __builtin_popcountll(D.nplus(cand) & 31ULL);
                    max_h = max(max_h, pc);
                }
            }
        }
        if (skip) continue;
        tested++;
        if (h_lifts == 0) blocked_all_h++;
        if (max_h < best_max_h) {
            best_max_h = max_h;
            cout << "NEW BEST max_H=" << max_h << "/5! total_rep_lifts=" << total_lifts
                 << " h_lifts=" << h_lifts << " params=(" << w_h1 << "," << w_h2 << ","
                 << r_WW1 << "," << r_WW2 << "," << r_CC1 << "," << r_CC2 << "," << r_CW1 << "," << r_CW2 << ")\n";
            if (total_lifts == 0) {
                cout << "!!! FOUND EMPTY F1M(D) ON 35 VERTICES !!!\n";
                return 0;
            }
            if (max_h <= 2) {
                cout << "!!! REFUTED F1M(D) WEIGHTED LQK (<1/2) AND QUADRATIC LQK ON 35 VERTICES (max=" << max_h << "/5 < 1/2 < 3/5) !!!\n";
                return 0;
            }
        }
    }
    cout << "Z_5 35v sweep: tested=" << tested << " blocked_all_h=" << blocked_all_h << " best_max_h=" << best_max_h << "/5\n";
    return 0;
}
