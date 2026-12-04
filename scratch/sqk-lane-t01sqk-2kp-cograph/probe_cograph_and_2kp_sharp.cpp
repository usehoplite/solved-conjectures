#include <bits/stdc++.h>
using namespace std;
using Mask = uint64_t;

struct Digraph {
    int n;
    vector<Mask> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    bool source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    bool is_indep(Mask S) const {
        Mask tmp = S;
        while (tmp) {
            int u = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            if (out[u] & S) return false;
        }
        return true;
    }
    Mask out_closed(Mask S) const {
        Mask res = S, tmp = S;
        while (tmp) {
            int u = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            res |= out[u];
        }
        return res;
    }
    Mask reach2(Mask S) const { return out_closed(out_closed(S)); }
    bool is_qk(Mask S) const { return is_indep(S) && reach2(S) == ((1ULL << n) - 1); }
    bool is_t01_qk(Mask S, int v) const { return is_qk(S) && ((out_closed(S) >> v) & 1ULL); }
};

void gen_cograph_rec(Digraph& D, int l, int r, double p_digon, mt19937_64& rng) {
    int len = r - l;
    if (len <= 1) return;
    int op = rng() % 2;
    int split = l + 1 + (rng() % (len - 1));
    gen_cograph_rec(D, l, split, p_digon, rng);
    gen_cograph_rec(D, split, r, p_digon, rng);
    if (op == 1) {
        uniform_real_distribution<double> U(0.0, 1.0);
        for (int i = l; i < split; ++i) {
            for (int j = split; j < r; ++j) {
                double x = U(rng);
                if (x < p_digon) { D.add_arc(i, j); D.add_arc(j, i); }
                else if (x < p_digon + (1.0 - p_digon) * 0.5) D.add_arc(i, j);
                else D.add_arc(j, i);
            }
        }
    }
}

// Check: in Cograph Join H = L join S (|L| > half, |S| <= half):
// If v in S AND S has NO T01-QK of H for v:
//   Does H[L] ALWAYS have |Src(H[L])| == 0 (i.e. source-free)? Or how many sources?
//   And does EVERY w in L have w -> v?
//   Wait: what if some s in S has s -> L? Let's check!
void test_cograph_noS(mt19937_64& rng) {
    int vS_noS = 0, vS_noS_L_has_src = 0, vS_noS_L_src_big = 0;
    int vL_noS = 0, vL_noS_L_has_src = 0, vL_noS_L_src_big = 0;
    // Also test: for ANY v in H, when S has NO T01-QK of H for v,
    // let L_0 = L \ {sources of H[L] that are 2-dominated by ...}?
    // Let's print the first 2 cases of vS_noS_L_has_src!
    for (int m = 5; m <= 11; ++m) {
        int half = m / 2;
        for (int trial = 0; trial < 8000; ++trial) {
            int szL = half + 1 + (rng() % (m - half - 1));
            Digraph D(m);
            double pd = (trial % 3 == 0) ? 0.0 : 0.2;
            if (trial % 5 == 0) {
                // L is independent set
            } else {
                int splitL = 1 + (rng() % (szL - 1));
                gen_cograph_rec(D, 0, splitL, pd, rng);
                gen_cograph_rec(D, splitL, szL, pd, rng);
            }
            gen_cograph_rec(D, szL, m, pd, rng);
            uniform_real_distribution<double> U(0.0, 1.0);
            double p_LtoS = (trial % 4 == 0) ? 0.15 : ((trial % 4 == 1) ? 0.85 : 0.5);
            for (int i = 0; i < szL; ++i) {
                for (int j = szL; j < m; ++j) {
                    double x = U(rng);
                    if (x < pd) { D.add_arc(i, j); D.add_arc(j, i); }
                    else if (x < pd + (1.0 - pd) * p_LtoS) D.add_arc(i, j);
                    else D.add_arc(j, i);
                }
            }
            if (!D.source_free()) continue;
            Mask L = (1ULL << szL) - 1;
            Mask S = ((1ULL << m) - 1) ^ L;
            Mask srcL = 0;
            for (int i = 0; i < szL; ++i) if ((D.in[i] & L) == 0) srcL |= (1ULL << i);

            int v = rng() % m;
            bool okS = false;
            for (Mask sub = S; sub > 0; sub = (sub - 1) & S) {
                if (D.is_t01_qk(sub, v)) { okS = true; break; }
            }
            if (okS) continue;
            if (v >= szL) {
                vS_noS++;
                if (srcL != 0) {
                    vS_noS_L_has_src++;
                    if (__builtin_popcountll(srcL) > half) vS_noS_L_src_big++;
                }
            } else {
                vL_noS++;
                if (srcL != 0) {
                    vL_noS_L_has_src++;
                    if (__builtin_popcountll(srcL) > half) vL_noS_L_src_big++;
                }
            }
        }
    }
    cout << "=== Cograph Join: When S has NO T01-QK of H ===\n";
    cout << "v in S: noS=" << vS_noS << " | L_has_src=" << vS_noS_L_has_src
         << " | |Src(L)|>half=" << vS_noS_L_src_big << "\n";
    cout << "v in L: noS=" << vL_noS << " | L_has_src=" << vL_noS_L_has_src
         << " | |Src(L)|>half=" << vL_noS_L_src_big << "\n";
}

// Test 2-KP: check how often N^+[w]-deletion Covered-Source Completion works across w in N^-[v] U {v}!
// Specifically: for a source-free 2-KP digraph H and v in V(H),
// does there ALWAYS exist w in N^-[v] U {v} such that H - N^+[w] has a Covered-Source Completion T
// with T & N^-(w) == 0 (so T U {w} is a T01-SQK of H)?
// Wait: in fact, check for ARBITRARY source-free digraphs H too!
bool has_valid_csc_avoiding(const Digraph& D, Mask R, Mask forbid, int limit) {
    // Does D[R] have an independent set T <= R \ forbid of size <= limit that 2-dominates R \ Src(D[R])?
    Mask srcR = 0;
    for (int i = 0; i < D.n; ++i)
        if (((R >> i) & 1ULL) && ((D.in[i] & R) == 0)) srcR |= (1ULL << i);
    Mask target = R & ~srcR;
    Mask allow = R & ~forbid;
    vector<int> verts;
    for (int i = 0; i < D.n; ++i) if ((allow >> i) & 1ULL) verts.push_back(i);
    int k = verts.size();
    bool found = false;
    function<void(int, Mask, int)> dfs = [&](int idx, Mask cur, int sz) {
        if (found) return;
        // Check if cur 2-dominates target inside R
        Mask r1 = cur;
        Mask tmp = cur;
        while (tmp) { int u = __builtin_ctzll(tmp); tmp &= tmp - 1; r1 |= (D.out[u] & R); }
        Mask r2 = r1;
        tmp = r1;
        while (tmp) { int u = __builtin_ctzll(tmp); tmp &= tmp - 1; r2 |= (D.out[u] & R); }
        if ((target & ~r2) == 0) { found = true; return; }
        if (sz == limit || idx == k) return;
        for (int i = idx; i < k && !found; ++i) {
            int u = verts[i];
            if ((D.out[u] & cur) == 0 && (D.in[u] & cur) == 0)
                dfs(i + 1, cur | (1ULL << u), sz + 1);
        }
    };
    dfs(0, 0, 0);
    return found;
}

void test_csc_anchor(mt19937_64& rng) {
    int total = 0, pass_v_only = 0, pass_some_w = 0, fail_all_w = 0;
    for (int n = 5; n <= 10; ++n) {
        int half = n / 2;
        for (int trial = 0; trial < 1500; ++trial) {
            Digraph D(n);
            double p = 0.2 + 0.5 * (trial % 3) / 2.0;
            uniform_real_distribution<double> U(0.0, 1.0);
            for (int i = 0; i < n; ++i)
                for (int j = 0; j < n; ++j)
                    if (i != j && U(rng) < p) D.add_arc(i, j);
            for (int i = 0; i < n; ++i) if (D.in[i] == 0) D.add_arc((i + 1) % n, i);
            int v = 0;
            total++;
            Mask cands = (1ULL << v) | D.in[v];
            bool ok_v = false, ok_any = false;
            Mask tmp = cands;
            while (tmp) {
                int w = __builtin_ctzll(tmp);
                tmp &= tmp - 1;
                Mask R = ((1ULL << n) - 1) & ~((1ULL << w) | D.out[w]);
                if (has_valid_csc_avoiding(D, R, D.in[w], half - 1)) {
                    ok_any = true;
                    if (w == v) ok_v = true;
                }
            }
            if (ok_v) pass_v_only++;
            if (ok_any) pass_some_w++;
            else fail_all_w++;
        }
    }
    cout << "\n=== General Digraphs: Anchor w in N^-[v] U {v} CSC avoiding N^-(w) ===\n";
    cout << "total=" << total << " | pass_v_only=" << pass_v_only
         << " | pass_some_w=" << pass_some_w << " | fail_all_w=" << fail_all_w << "\n";
}

int main() {
    mt19937_64 rng(7777);
    test_cograph_noS(rng);
    test_csc_anchor(rng);
    return 0;
}
