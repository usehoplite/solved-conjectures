#include <iostream>
#include <vector>
#include <random>
#include <algorithm>
#include <cstdint>
#include <chrono>

using namespace std;

struct Digraph {
    int n;
    uint32_t out[20], in[20];
    uint32_t full;
    Digraph(int n_ = 0) : n(n_), full(n_ ? ((1u << n_) - 1) : 0) {
        for (int i = 0; i < 20; i++) out[i] = in[i] = 0;
    }
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
};

bool is_sc(const Digraph &D) {
    uint32_t vis = 1u, q = 1u;
    while (q) { uint32_t nxt = 0, cur = q; while (cur) { int u = __builtin_ctz(cur); cur &= cur - 1; nxt |= D.out[u]; } q = nxt & ~vis; vis |= q; }
    if (vis != D.full) return false;
    vis = 1u; q = 1u;
    while (q) { uint32_t nxt = 0, cur = q; while (cur) { int u = __builtin_ctz(cur); cur &= cur - 1; nxt |= D.in[u]; } q = nxt & ~vis; vis |= q; }
    return vis == D.full;
}
inline bool is_indep(const Digraph &D, uint32_t mask) {
    uint32_t cur = mask;
    while (cur) { int u = __builtin_ctz(cur); cur &= cur - 1; if (D.out[u] & mask) return false; }
    return true;
}
inline uint32_t nplus_closed(const Digraph &D, uint32_t mask) {
    uint32_t res = mask, cur = mask;
    while (cur) { int u = __builtin_ctz(cur); cur &= cur - 1; res |= D.out[u]; }
    return res;
}
pair<uint32_t, uint32_t> peel_sources(const Digraph &D, uint32_t A) {
    uint32_t rem = D.full & ~nplus_closed(D, A), S = 0;
    while (true) {
        uint32_t srcs = 0, cur = rem;
        while (cur) { int u = __builtin_ctz(cur); cur &= cur - 1; if ((D.in[u] & rem) == 0) srcs |= (1u << u); }
        if (!srcs) break;
        S |= srcs; rem &= ~srcs;
    }
    return {S, rem};
}
struct Branch { uint32_t A, Dm, cov1, cov_half; };

bool make_br(const Digraph &D, uint32_t A, Branch &out) {
    if (!A || !is_indep(D, A)) return false;
    auto [S, Dm] = peel_sources(D, A);
    uint32_t A_safe = 0, A_le1 = 0, cur = A;
    while (cur) {
        int a = __builtin_ctz(cur); cur &= cur - 1;
        int cnt = __builtin_popcount(D.in[a] & Dm);
        if (cnt == 0) A_safe |= (1u << a);
        if (cnt <= 1) A_le1 |= (1u << a);
    }
    if (S) {
        uint32_t r2 = nplus_closed(D, nplus_closed(D, A_safe));
        if (S & ~r2) return false;
    }
    uint32_t cov1 = A | nplus_closed(D, A_safe);
    uint32_t cov_half = cov1 | Dm | nplus_closed(D, A_le1);
    out = {A, Dm, cov1, cov_half};
    return true;
}

// Fast check for n <= 16: enumerate all valid branches up to cap (or sampled for n>=13)
bool check_2D_smart(const Digraph &D, mt19937 &rng) {
    int n = D.n;
    if (n <= 12) {
        vector<Branch> brs;
        for (uint32_t A = 1; A < (1u << n); A++) {
            Branch b;
            if (make_br(D, A, b)) brs.push_back(b);
        }
        int B = (int)brs.size();
        for (int i = 0; i < B; i++) {
            for (int j = i + 1; j < B; j++) {
                if (brs[i].A & (brs[j].A | brs[j].Dm)) continue;
                if (brs[j].A & (brs[i].A | brs[i].Dm)) continue;
                if (((brs[i].cov1 | brs[j].cov1) | (brs[i].cov_half & brs[j].cov_half)) == D.full) return true;
            }
        }
        return false;
    } else {
        // For n=13..16: try all |A0|<=3 and sample maximal/random indep sets A0, and for each A0 search subsets of cand = D.full & ~(A0 | D0)
        auto try_A0 = [&](uint32_t A0) -> bool {
            Branch b0;
            if (!make_br(D, A0, b0)) return false;
            uint32_t cand = D.full & ~(b0.A | b0.Dm);
            vector<int> vs;
            uint32_t cur = cand;
            while (cur) { vs.push_back(__builtin_ctz(cur)); cur &= cur - 1; }
            int m = (int)vs.size();
            if (m == 0) return false;
            if (m <= 10) {
                for (int mask = 1; mask < (1 << m); mask++) {
                    uint32_t A1 = 0;
                    for (int i = 0; i < m; i++) if ((mask >> i) & 1) A1 |= (1u << vs[i]);
                    Branch b1;
                    if (!make_br(D, A1, b1)) continue;
                    if (b0.A & (b1.A | b1.Dm)) continue;
                    if (b1.A & (b0.A | b0.Dm)) continue;
                    if (((b0.cov1 | b1.cov1) | (b0.cov_half & b1.cov_half)) == D.full) return true;
                }
            } else {
                // Sample 200 random independent subsets of vs
                for (int s = 0; s < 200; s++) {
                    uint32_t A1 = 0;
                    for (int idx : vs) {
                        if ((rng() & 1) && is_indep(D, A1 | (1u << idx))) A1 |= (1u << idx);
                    }
                    Branch b1;
                    if (!make_br(D, A1, b1)) continue;
                    if (b0.A & (b1.A | b1.Dm)) continue;
                    if (b1.A & (b0.A | b0.Dm)) continue;
                    if (((b0.cov1 | b1.cov1) | (b0.cov_half & b1.cov_half)) == D.full) return true;
                }
            }
            return false;
        };
        for (int a = 0; a < n; a++) if (try_A0(1u << a)) return true;
        for (int a = 0; a < n; a++)
            for (int b = a + 1; b < n; b++)
                if (is_indep(D, (1u << a) | (1u << b)) && try_A0((1u << a) | (1u << b))) return true;
        // Sample 300 random indep sets of size 3..6
        for (int s = 0; s < 300; s++) {
            uint32_t A0 = 0;
            int target = 3 + (rng() % 4);
            for (int k = 0; k < target * 3 && __builtin_popcount(A0) < target; k++) {
                int v = rng() % n;
                if (is_indep(D, A0 | (1u << v))) A0 |= (1u << v);
            }
            if (A0 && try_A0(A0)) return true;
        }
        return false;
    }
}

Digraph gen_random_din2_sc(int n, mt19937 &rng, bool oriented) {
    while (true) {
        Digraph D(n);
        vector<int> perm(n);
        for (int i = 0; i < n; i++) perm[i] = i;
        shuffle(perm.begin(), perm.end(), rng);
        for (int i = 0; i < n; i++) D.add_arc(perm[i], perm[(i + 1) % n]);
        for (int v = 0; v < n; v++) {
            if (rng() % 100 < 95) {
                vector<int> cands;
                for (int u = 0; u < n; u++) {
                    if (u == v || ((D.in[v] >> u) & 1)) continue;
                    if (oriented && ((D.out[v] >> u) & 1)) continue;
                    cands.push_back(u);
                }
                if (!cands.empty()) D.add_arc(cands[rng() % cands.size()], v);
            }
        }
        if (is_sc(D)) return D;
    }
}

int main() {
    mt19937 rng(20261205);
    auto t0 = chrono::steady_clock::now();
    cout << "n | mode | total | hit_2D_smart | esc\n";
    int tot_all = 0, esc_all = 0;
    for (int n : {7, 8, 9, 10, 11, 12, 13, 14, 15, 16}) {
        for (int mode = 0; mode < 2; mode++) {
            bool ori = (mode == 0);
            int trials = (n <= 12) ? 200 : 150;
            int hit = 0, esc = 0;
            for (int t = 0; t < trials; t++) {
                Digraph D = gen_random_din2_sc(n, rng, ori);
                if (check_2D_smart(D, rng)) hit++;
                else esc++;
            }
            tot_all += trials; esc_all += esc;
            cout << n << " | " << (ori ? "ori" : "gen") << " | " << trials << " | " << hit << " | " << esc << "\n";
        }
    }
    // Unrestricted SA for n=7..10 (100 restarts x 50 steps)
    cout << "\nUnrestricted 2-branch Thm 2.D SA (ori 2-in-reg SC, n=7..10):\n";
    int sa_esc = 0;
    for (int n : {7, 8, 9, 10}) {
        int esc_n = 0;
        for (int r = 0; r < 40; r++) {
            Digraph D = gen_random_din2_sc(n, rng, true);
            for (int st = 0; st < 40; st++) {
                int v = rng() % n;
                vector<int> ins, cands;
                for (int u = 0; u < n; u++) if ((D.in[v] >> u) & 1) ins.push_back(u);
                if (ins.empty()) continue;
                int old_u = ins[rng() % ins.size()];
                for (int u = 0; u < n; u++)
                    if (u != v && !((D.in[v] >> u) & 1) && !((D.out[v] >> u) & 1)) cands.push_back(u);
                if (cands.empty()) continue;
                Digraph D2 = D;
                D2.del_arc(old_u, v);
                D2.add_arc(cands[rng() % cands.size()], v);
                if (!is_sc(D2)) continue;
                D = D2;
                if (!check_2D_smart(D, rng)) { esc_n++; sa_esc++; }
            }
        }
        cout << "  n=" << n << " (1600 SC mutations): escapers=" << esc_n << "\n";
    }
    auto t1 = chrono::steady_clock::now();
    cout << "Grand random: " << tot_all << ", esc=" << esc_all << "; SA esc=" << sa_esc
         << ", elapsed ms=" << chrono::duration_cast<chrono::milliseconds>(t1 - t0).count() << "\n";
    return 0;
}
