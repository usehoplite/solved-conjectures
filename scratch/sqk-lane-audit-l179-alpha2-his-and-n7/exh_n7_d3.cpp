#include <bits/stdc++.h>
using namespace std;

// Exhaustively enumerate ALL non-isomorphic oriented SC digraphs on n=7 with Delta^- <= 3 AND Delta^+ <= 3!
// Also enumerate ALL oriented SC digraphs on n=7 with m >= 19 (all 1-arc and 2-arc deletions from all 353 SC tournaments)!

static inline uint32_t closed_out(const uint32_t* outm, uint32_t S) {
    uint32_t r = S;
    for (uint32_t m = S; m; m &= m - 1) r |= outm[__builtin_ctz(m)];
    return r;
}
static inline uint32_t reach2(const uint32_t* outm, uint32_t S) {
    return closed_out(outm, closed_out(outm, S));
}
bool is_sc(const uint32_t* outm, const uint32_t* inm) {
    uint32_t vis = 1, q = 1;
    while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = outm[u] & ~vis; vis |= nxt; q |= nxt; }
    if (vis != 127) return false;
    vis = 1; q = 1;
    while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = inm[u] & ~vis; vis |= nxt; q |= nxt; }
    return vis == 127;
}
bool has_strong_p(const uint32_t* outm, const uint32_t* inm) {
    uint32_t adj[7];
    for (int i = 0; i < 7; ++i) adj[i] = outm[i] | inm[i] | (1u << i);
    uint32_t qks[128], cl[128];
    int nq = 0;
    // Fast iterative / recursive IS enumeration
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forb) {
        if (cur && reach2(outm, cur) == 127) {
            qks[nq] = cur;
            cl[nq] = closed_out(outm, cur);
            nq++;
        }
        for (int v = idx; v < 7; ++v)
            if (!((forb >> v) & 1)) dfs(v + 1, cur | (1u << v), forb | adj[v]);
    };
    dfs(0, 0, 0);
    for (int i = 0; i < nq; ++i)
        for (int j = i + 1; j < nq; ++j)
            if ((qks[i] & qks[j]) == 0 && (cl[i] | cl[j]) == 127) return true;
    return false;
}

uint64_t canon_k(int k, const uint32_t* outm, const uint32_t* inm) {
    int score[7];
    for (int i = 0; i < k; ++i) score[i] = (__builtin_popcount(outm[i]) << 4) | __builtin_popcount(inm[i]);
    int ord[7] = {0,1,2,3,4,5,6};
    sort(ord, ord + k, [&](int a, int b) { return score[a] < score[b]; });
    int r_l[7], r_h[7], nr = 0;
    for (int i = 0; i < k; ) {
        int j = i;
        while (j < k && score[ord[j]] == score[ord[i]]) ++j;
        r_l[nr] = i; r_h[nr] = j; nr++;
        i = j;
    }
    uint64_t best = ~0ULL;
    function<void(int)> gen = [&](int r) {
        if (r == nr) {
            uint64_t code = 0;
            for (int i = 0; i < k; ++i) {
                uint32_t om = outm[ord[i]];
                for (int j = 0; j < k; ++j) {
                    if (i == j) continue;
                    code = (code << 1) | ((om >> ord[j]) & 1);
                }
            }
            if (code < best) best = code;
            return;
        }
        sort(ord + r_l[r], ord + r_h[r]);
        do { gen(r + 1); } while (next_permutation(ord + r_l[r], ord + r_h[r]));
    };
    gen(0);
    return best;
}

int main() {
    auto t0 = chrono::steady_clock::now();
    // Incremental generation of ALL non-isomorphic oriented digraphs on k=1..7 with Delta^- <= 3 AND Delta^+ <= 3!
    struct Graph { uint32_t outm[7], inm[7]; };
    vector<Graph> cur;
    Graph g0; memset(&g0, 0, sizeof(g0));
    cur.push_back(g0);

    for (int k = 1; k < 7; ++k) {
        unordered_set<uint64_t> seen;
        vector<Graph> nxt;
        // 3^k choices for edges between vertex k and {0..k-1}
        int pow3 = 1;
        for (int i = 0; i < k; ++i) pow3 *= 3;
        for (const auto& g : cur) {
            int rem_verts = 6 - k; // vertices to be added AFTER k
            for (int mask = 0; mask < pow3; ++mask) {
                int tmp = mask;
                int dk_in = 0, dk_out = 0;
                uint32_t k_out = 0, k_in = 0;
                bool ok = true;
                for (int i = 0; i < k; ++i) {
                    int s = tmp % 3; tmp /= 3;
                    if (s == 1) { // k -> i
                        dk_out++;
                        if (dk_out > 3 || __builtin_popcount(g.inm[i]) + 1 > 3) { ok = false; break; }
                        k_out |= (1u << i);
                    } else if (s == 2) { // i -> k
                        dk_in++;
                        if (dk_in > 3 || __builtin_popcount(g.outm[i]) + 1 > 3) { ok = false; break; }
                        k_in |= (1u << i);
                    }
                }
                if (!ok) continue;
                // Prune if k==6 (final step) and any vertex has d_in == 0 or d_out == 0
                Graph h = g;
                h.outm[k] = k_out; h.inm[k] = k_in;
                for (int i = 0; i < k; ++i) {
                    if ((k_out >> i) & 1) h.inm[i] |= (1u << k);
                    if ((k_in >> i) & 1) h.outm[i] |= (1u << k);
                }
                if (k == 6) {
                    if (!is_sc(h.outm, h.inm)) continue;
                } else {
                    // Any vertex with d_in + rem_verts < 1 cannot be SC, already satisfied for rem_verts>=1
                    if (rem_verts == 0) {
                        if (!is_sc(h.outm, h.inm)) continue;
                    }
                }
                uint64_t code = canon_k(k + 1, h.outm, h.inm);
                if (seen.insert(code).second) {
                    nxt.push_back(h);
                }
            }
        }
        cur.swap(nxt);
        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        cout << "k=" << (k + 1) << ": " << cur.size() << " iso classes (" << fixed << setprecision(2) << dt << "s)\n" << flush;
    }

    int non_sp = 0;
    for (const auto& g : cur) {
        if (!has_strong_p(g.outm, g.inm)) {
            non_sp++;
            int m = 0; for (int i = 0; i < 7; ++i) m += __builtin_popcount(g.outm[i]);
            cout << "  NON-STRONG-P #" << non_sp << " m=" << m << " arcs=[";
            bool f = true;
            for (int i = 0; i < 7; ++i) for (int j = 0; j < 7; ++j) if ((g.outm[i] >> j) & 1) { if (!f) cout << ","; cout << "(" << i << "," << j << ")"; f = false; }
            cout << "]\n";
        }
    }
    cout << "EXHAUSTIVE n=7 oriented SC with Delta^-<=3 AND Delta^+<=3: total=" << cur.size() << " non-Strong-P=" << non_sp << "\n";
    return 0;
}
