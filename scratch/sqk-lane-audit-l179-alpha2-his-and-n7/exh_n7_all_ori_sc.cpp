#include <bits/stdc++.h>
using namespace std;

// Exhaustive certification of ALL non-isomorphic oriented strongly connected digraphs on n=7!
// Uses exact recursive DFS over ALL independent sets (sizes 1..6), NO shortcuts!

static inline uint32_t closed_out(const uint32_t* outm, uint32_t S) {
    uint32_t r = S;
    for (uint32_t m = S; m; m &= m - 1) r |= outm[__builtin_ctz(m)];
    return r;
}
static inline bool is_sc(const uint32_t* outm, const uint32_t* inm) {
    uint32_t vis = 1, q = 1;
    while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = outm[u] & ~vis; vis |= nxt; q |= nxt; }
    if (vis != 127) return false;
    vis = 1; q = 1;
    while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = inm[u] & ~vis; vis |= nxt; q |= nxt; }
    return vis == 127;
}

static inline bool has_strong_p(const uint32_t* outm, const uint32_t* inm) {
    uint32_t adj[7];
    for (int i = 0; i < 7; ++i) adj[i] = outm[i] | inm[i] | (1u << i);
    uint32_t qks[128], cl[128];
    int nq = 0;
    bool found = false;
    auto dfs = [&](auto&& self, int idx, uint32_t cur, uint32_t cur_cl, uint32_t forb) -> void {
        if (found) return;
        if (cur && closed_out(outm, cur_cl) == 127) {
            for (int p = 0; p < nq; ++p) {
                if ((qks[p] & cur) == 0 && (cl[p] | cur_cl) == 127) {
                    found = true;
                    return;
                }
            }
            qks[nq] = cur;
            cl[nq] = cur_cl;
            nq++;
        }
        for (int v = idx; v < 7; ++v) {
            if (!((forb >> v) & 1)) {
                self(self, v + 1, cur | (1u << v), cur_cl | (1u << v) | outm[v], forb | adj[v]);
                if (found) return;
            }
        }
    };
    dfs(dfs, 0, 0, 0, 0);
    return found;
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
    auto gen = [&](auto&& self, int r) -> void {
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
        do { self(self, r + 1); } while (next_permutation(ord + r_l[r], ord + r_h[r]));
    };
    gen(gen, 0);
    return best;
}

int main() {
    auto t0 = chrono::steady_clock::now();
    struct Graph { uint32_t outm[7], inm[7]; };
    vector<Graph> cur;
    Graph g0; memset(&g0, 0, sizeof(g0));
    cur.push_back(g0);

    for (int k = 1; k < 6; ++k) {
        unordered_set<uint64_t> seen;
        seen.reserve(40000);
        vector<Graph> nxt;
        int pow3 = 1;
        for (int i = 0; i < k; ++i) pow3 *= 3;
        for (const auto& g : cur) {
            for (int mask = 0; mask < pow3; ++mask) {
                int tmp = mask;
                uint32_t k_out = 0, k_in = 0;
                for (int i = 0; i < k; ++i) {
                    int s = tmp % 3; tmp /= 3;
                    if (s == 1) k_out |= (1u << i);
                    else if (s == 2) k_in |= (1u << i);
                }
                Graph h = g;
                h.outm[k] = k_out; h.inm[k] = k_in;
                for (int i = 0; i < k; ++i) {
                    if ((k_out >> i) & 1) h.inm[i] |= (1u << k);
                    if ((k_in >> i) & 1) h.outm[i] |= (1u << k);
                }
                if (k == 5) {
                    // Isolated vertex in 6-vertex graph cannot be SC in 7-vertex oriented digraph
                    bool bad = false;
                    for (int i = 0; i < 6; ++i) if (h.outm[i] == 0 && h.inm[i] == 0) { bad = true; break; }
                    if (bad) continue;
                }
                uint64_t code = canon_k(k + 1, h.outm, h.inm);
                if (seen.insert(code).second) nxt.push_back(h);
            }
        }
        cur.swap(nxt);
        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        cout << "k=" << (k + 1) << ": " << cur.size() << " iso classes (" << fixed << setprecision(2) << dt << "s)\n" << flush;
    }

    long long gen_sc = 0, gen_non_sp = 0;
    unordered_set<uint64_t> non_sp_seen;
    for (size_t gi = 0; gi < cur.size(); ++gi) {
        const auto& g = cur[gi];
        int free_idx[6], nf = 0;
        uint32_t base_out = 0, base_in = 0;
        for (int i = 0; i < 6; ++i) {
            if (g.inm[i] == 0) base_out |= (1u << i);
            else if (g.outm[i] == 0) base_in |= (1u << i);
            else free_idx[nf++] = i;
        }
        int lim = 1;
        for (int i = 0; i < nf; ++i) lim *= 3;
        for (int mask = 0; mask < lim; ++mask) {
            int tmp = mask;
            uint32_t k_out = base_out, k_in = base_in;
            for (int f = 0; f < nf; ++f) {
                int s = tmp % 3; tmp /= 3;
                if (s == 1) k_out |= (1u << free_idx[f]);
                else if (s == 2) k_in |= (1u << free_idx[f]);
            }
            if (k_out == 0 || k_in == 0) continue;
            uint32_t outm[7], inm[7];
            for (int i = 0; i < 6; ++i) {
                outm[i] = g.outm[i] | (((k_in >> i) & 1) << 6);
                inm[i] = g.inm[i] | (((k_out >> i) & 1) << 6);
            }
            outm[6] = k_out; inm[6] = k_in;
            if (!is_sc(outm, inm)) continue;
            gen_sc++;
            if (!has_strong_p(outm, inm)) {
                gen_non_sp++;
                uint64_t code = canon_k(7, outm, inm);
                if (non_sp_seen.insert(code).second) {
                    int m = 0, mx_in = 0, mx_out = 0;
                    for (int i = 0; i < 7; ++i) {
                        m += __builtin_popcount(outm[i]);
                        mx_in = max(mx_in, __builtin_popcount(inm[i]));
                        mx_out = max(mx_out, __builtin_popcount(outm[i]));
                    }
                    cout << "  NON-STRONG-P #" << non_sp_seen.size() << " m=" << m << " D-=" << mx_in << " D+=" << mx_out << " arcs=[";
                    bool f = true;
                    for (int i = 0; i < 7; ++i) for (int j = 0; j < 7; ++j) if ((outm[i] >> j) & 1) { if (!f) cout << ","; cout << "(" << i << "," << j << ")"; f = false; }
                    cout << "]\n" << flush;
                }
            }
        }
    }
    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "EXHAUSTIVE ALL n=7 oriented SC digraphs: generated_SC=" << gen_sc
         << " non_SP_hits=" << gen_non_sp << " UNIQUE_non_SP=" << non_sp_seen.size()
         << " in " << fixed << setprecision(2) << dt << "s\n";
    return 0;
}
