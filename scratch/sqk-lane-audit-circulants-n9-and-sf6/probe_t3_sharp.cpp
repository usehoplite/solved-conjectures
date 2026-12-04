#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add(int u, int v) { out[u] |= (1ULL << v); in[v] |= (1ULL << u); }
    void rem(int u, int v) { out[u] &= ~(1ULL << v); in[v] &= ~(1ULL << u); }
};

// Evaluate Weak 2.1 (|S_v| >= d^+(v) + 2), V0/V1 (|S_v| >= d^+(v) + 2 + is_V1), and sibling leaves
struct Metrics {
    int weak_def;
    int v0v1_def;
    int v0v1_sum;
    int thm21p_def;
    int sib_leaves;
    int cdom_iso_fails; // using full iso (S_iso u I_cov)
};

Metrics eval_D(const Digraph& D) {
    int n = D.n;
    int e = (n % 2 == 0) ? 1 : 0;
    uint64_t ALL = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    Metrics m = {0, 0, 0, 0, 0, 0};

    for (int u = 0; u < n; ++u) {
        if (__builtin_popcountll(D.in[u]) == 1 && __builtin_popcountll(D.out[u]) == 1) {
            for (int v = u + 1; v < n; ++v)
                if (D.in[v] == D.in[u] && D.out[v] == D.out[u]) m.sib_leaves++;
        }
    }

    for (int v = 0; v < n; ++v) {
        uint64_t H = ALL & ~(D.out[v] | (1ULL << v));
        uint64_t Sv = 0;
        for (int u = 0; u < n; ++u)
            if (((H >> u) & 1) && (D.in[u] & H) == 0) Sv |= (1ULL << u);
        uint64_t rem = H;
        int q0 = 0, r0 = 0;
        while (true) {
            int pick = -1;
            for (int u = 0; u < n; ++u)
                if (((rem >> u) & 1) && (D.in[u] & rem) == 0 && (D.out[u] & rem) != 0) { pick = u; break; }
            if (pick == -1) break;
            q0++;
            uint64_t del = (rem & D.out[pick]) | (1ULL << pick);
            r0 += __builtin_popcountll(del);
            rem &= ~del;
        }
        uint64_t iso = 0;
        for (int u = 0; u < n; ++u)
            if (((rem >> u) & 1) && (D.in[u] & rem) == 0 && (D.out[u] & rem) == 0) iso |= (1ULL << u);
        uint64_t S_iso = iso & Sv;
        uint64_t I_cov = iso & ~Sv;
        int dp = __builtin_popcountll(D.out[v]);
        int sv = __builtin_popcountll(Sv);
        int is_V1 = (q0 > 0) ? 1 : 0;
        if (sv < dp + 2 + e) m.weak_def += (dp + 2 + e - sv);
        int mv = sv - dp - 2 - e - is_V1;
        m.v0v1_sum += mv;
        if (mv < 0) m.v0v1_def += -mv;
        int req21 = dp + 2 + e + (r0 - 2 * q0) + __builtin_popcountll(I_cov);
        int siso_cnt = __builtin_popcountll(S_iso);
        if (siso_cnt < req21) m.thm21p_def += (req21 - siso_cnt);
        uint64_t out_iso = 0, cur = iso;
        while (cur) { int u = __builtin_ctzll(cur); cur &= cur - 1; out_iso |= D.out[u]; }
        if ((D.out[v] & ~out_iso) == 0) m.cdom_iso_fails++;
    }
    return m;
}

int main() {
    // 1. Verify C5_2_hub_4leaves_prev with full iso Clean-Dom!
    Digraph C5(25);
    for (int i = 0; i < 5; ++i) {
        C5.add(i, (i + 1) % 5);
        C5.add(i, (i + 2) % 5);
        for (int j = 0; j < 4; ++j) {
            int leaf = 5 + 4 * i + j;
            C5.add(i, leaf);
            C5.add(leaf, (i + 4) % 5);
        }
    }
    auto r5 = eval_D(C5);
    cout << "C5_2_hub_4leaves_prev: weak_def=" << r5.weak_def << " v0v1_def=" << r5.v0v1_def
         << " v0v1_sum=" << r5.v0v1_sum << " thm21p_def=" << r5.thm21p_def
         << " cdom_iso_fails=" << r5.cdom_iso_fails << "\n";

    // 2. Test odd oriented SF Delta^+ <= 3 on Weak 2.1 (|S_v| >= d^+(v) + 2)
    mt19937 rng(1337);
    int best_weak_d3 = 1e9;
    for (int n : {13, 17, 21, 25, 31}) {
        for (int run = 0; run < 25; ++run) {
            Digraph D(n);
            for (int u = 0; u < n; ++u) {
                int t = 2 + (rng() % 2);
                for (int tr = 0; tr < 40 && __builtin_popcountll(D.out[u]) < t; ++tr) {
                    int v = rng() % n;
                    if (v != u && !((D.out[u] >> v) & 1) && !((D.out[v] >> u) & 1)) D.add(u, v);
                }
            }
            for (int v = 0; v < n; ++v) if (D.in[v] == 0) {
                for (int u = 0; u < n; ++u)
                    if (u != v && !((D.out[v] >> u) & 1) && __builtin_popcountll(D.out[u]) < 3) { D.add(u, v); break; }
            }
            int sc = eval_D(D).weak_def;
            for (int step = 0; step < 600; ++step) {
                int u = rng() % n;
                int outs[64], oc = 0;
                for (int v = 0; v < n; ++v) if ((D.out[u] >> v) & 1) outs[oc++] = v;
                if (oc == 0) continue;
                int vo = outs[rng() % oc];
                if (__builtin_popcountll(D.in[vo]) <= 1) continue;
                int cands[64], cc = 0;
                for (int v = 0; v < n; ++v)
                    if (v != u && !((D.out[u] >> v) & 1) && !((D.out[v] >> u) & 1)) cands[cc++] = v;
                if (cc == 0) continue;
                int vn = cands[rng() % cc];
                D.rem(u, vo); D.add(u, vn);
                int ns = eval_D(D).weak_def;
                double temp = max(0.2, 4.0 * (1.0 - (double)step / 600.0));
                if (ns <= sc || ((double)(rng() % 10000) / 10000.0) < exp((sc - ns) / temp)) {
                    sc = ns;
                    best_weak_d3 = min(best_weak_d3, sc);
                } else {
                    D.rem(u, vn); D.add(u, vo);
                }
            }
        }
    }
    cout << "Oriented SF Delta^+ <= 3 SA best Weak 2.1 deficit: " << best_weak_d3 << "\n";

    // 3. Test odd oriented SF Delta^- <= 6: try to get v0v1_def == 0 with v0v1_sum > 0 OR sib_leaves == 0!
    // Start from C5_2_hub_4leaves_prev and perturb, plus random odd n in {15, 19, 25, 29}
    int best_nosib_v0v1 = 1e9;
    int max_sum_at_def0 = -1e9;
    for (int n : {15, 19, 25, 29}) {
        for (int run = 0; run < 20; ++run) {
            Digraph D(n);
            if (n == 25 && run < 10) {
                D = C5;
            } else {
                for (int v = 0; v < n; ++v) {
                    int t = 1 + (rng() % 6);
                    for (int tr = 0; tr < 40 && __builtin_popcountll(D.in[v]) < t; ++tr) {
                        int u = rng() % n;
                        if (u != v && !((D.out[u] >> v) & 1) && !((D.out[v] >> u) & 1)) D.add(u, v);
                    }
                }
                for (int u = 0; u < n; ++u) if (D.out[u] == 0) {
                    for (int v = 0; v < n; ++v)
                        if (v != u && !((D.out[v] >> u) & 1) && __builtin_popcountll(D.in[v]) < 6) { D.add(u, v); break; }
                }
            }
            auto cur = eval_D(D);
            int sc = cur.v0v1_def * 10 + (cur.sib_leaves > 0 ? 1 : 0) * 5;
            for (int step = 0; step < 800; ++step) {
                int v = rng() % n;
                // Rewire one in-arc of v (keeping indeg in [1,6], outdeg >= 1, oriented)
                int ins[64], ic = 0;
                for (int u = 0; u < n; ++u) if ((D.out[u] >> v) & 1) ins[ic++] = u;
                if (ic == 0) continue;
                int uo = ins[rng() % ic];
                if (__builtin_popcountll(D.out[uo]) <= 1) continue;
                int cands[64], cc = 0;
                for (int u = 0; u < n; ++u)
                    if (u != v && !((D.out[u] >> v) & 1) && !((D.out[v] >> u) & 1)) cands[cc++] = u;
                if (cc == 0) continue;
                int un = cands[rng() % cc];
                D.rem(uo, v); D.add(un, v);
                auto nxt = eval_D(D);
                if (nxt.v0v1_def == 0) max_sum_at_def0 = max(max_sum_at_def0, nxt.v0v1_sum);
                if (nxt.sib_leaves == 0) best_nosib_v0v1 = min(best_nosib_v0v1, nxt.v0v1_def);
                int ns = nxt.v0v1_def * 10 + (nxt.sib_leaves > 0 ? 1 : 0) * 5;
                double temp = max(0.3, 6.0 * (1.0 - (double)step / 800.0));
                if (ns <= sc || ((double)(rng() % 10000) / 10000.0) < exp((sc - ns) / temp)) {
                    sc = ns;
                } else {
                    D.rem(un, v); D.add(uo, v);
                }
            }
        }
    }
    cout << "Odd SF Delta^- <= 6: max v0v1_sum at def=0 is " << max_sum_at_def0
         << ", best v0v1_def with 0 sibling leaves is " << best_nosib_v0v1 << "\n";
    return 0;
}
