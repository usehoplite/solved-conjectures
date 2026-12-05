#include <bits/stdc++.h>
using namespace std;

// Exhaustively enumerate ALL non-isomorphic oriented SC digraphs on n=7 with Delta^- <= 3 (UNRESTRICTED Delta^+)!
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
    struct Graph { uint32_t outm[7], inm[7]; };
    vector<Graph> cur;
    Graph g0; memset(&g0, 0, sizeof(g0));
    cur.push_back(g0);

    for (int k = 1; k < 6; ++k) {
        unordered_set<uint64_t> seen;
        vector<Graph> nxt;
        int pow3 = 1;
        for (int i = 0; i < k; ++i) pow3 *= 3;
        for (const auto& g : cur) {
            for (int mask = 0; mask < pow3; ++mask) {
                int tmp = mask;
                int dk_in = 0;
                uint32_t k_out = 0, k_in = 0;
                bool ok = true;
                for (int i = 0; i < k; ++i) {
                    int s = tmp % 3; tmp /= 3;
                    if (s == 1) { // k -> i
                        if (__builtin_popcount(g.inm[i]) + 1 > 3) { ok = false; break; }
                        k_out |= (1u << i);
                    } else if (s == 2) { // i -> k
                        dk_in++;
                        if (dk_in > 3) { ok = false; break; }
                        k_in |= (1u << i);
                    }
                }
                if (!ok) continue;
                Graph h = g;
                h.outm[k] = k_out; h.inm[k] = k_in;
                for (int i = 0; i < k; ++i) {
                    if ((k_out >> i) & 1) h.inm[i] |= (1u << k);
                    if ((k_in >> i) & 1) h.outm[i] |= (1u << k);
                }
                uint64_t code = canon_k(k + 1, h.outm, h.inm);
                if (seen.insert(code).second) nxt.push_back(h);
            }
        }
        cur.swap(nxt);
        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        cout << "k=" << (k + 1) << ": " << cur.size() << " iso classes (" << fixed << setprecision(2) << dt << "s)\n" << flush;
    }

    // Final step k=6 (n=7): stream directly without storing all graphs!
    // Check Strong P BEFORE canonicalizing (since almost all satisfy Strong P, we only canonicalize non-Strong-P, or count total SC too!)
    // Actually we want the exact count of non-isomorphic SC graphs OR we can check Strong P on every generated SC graph (every iso class is generated >=1 time!)
    long long gen_sc = 0, gen_non_sp = 0;
    unordered_set<uint64_t> non_sp_seen;
    int pow3 = 729;
    for (const auto& g : cur) {
        // Precompute which i in 0..5 MUST receive an arc from 6 or send an arc to 6
        // If g.inm[i] == 0, then 6 MUST send an arc to i (s==1)!
        // If g.outm[i] == 0, then i MUST send an arc to 6 (s==2)!
        // If both are 0, impossible (no digons)!
        int forced[6];
        bool possible = true;
        for (int i = 0; i < 6; ++i) {
            bool need_in = (g.inm[i] == 0);
            bool need_out = (g.outm[i] == 0);
            if (need_in && need_out) { possible = false; break; }
            if (need_in) forced[i] = 1;
            else if (need_out) forced[i] = 2;
            else forced[i] = 0;
        }
        if (!possible) continue;
        for (int mask = 0; mask < pow3; ++mask) {
            int tmp = mask;
            int dk_in = 0, dk_out = 0;
            uint32_t k_out = 0, k_in = 0;
            bool ok = true;
            for (int i = 0; i < 6; ++i) {
                int s = tmp % 3; tmp /= 3;
                if (forced[i] && s != forced[i]) { ok = false; break; }
                if (s == 1) {
                    if (__builtin_popcount(g.inm[i]) + 1 > 3) { ok = false; break; }
                    k_out |= (1u << i); dk_out++;
                } else if (s == 2) {
                    dk_in++;
                    if (dk_in > 3) { ok = false; break; }
                    k_in |= (1u << i);
                }
            }
            if (!ok || dk_in == 0 || dk_out == 0) continue;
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
                    int m = 0, mx_out = 0;
                    for (int i = 0; i < 7; ++i) { m += __builtin_popcount(outm[i]); mx_out = max(mx_out, __builtin_popcount(outm[i])); }
                    cout << "  NON-STRONG-P #" << non_sp_seen.size() << " m=" << m << " D+=" << mx_out << " arcs=[";
                    bool f = true;
                    for (int i = 0; i < 7; ++i) for (int j = 0; j < 7; ++j) if ((outm[i] >> j) & 1) { if (!f) cout << ","; cout << "(" << i << "," << j << ")"; f = false; }
                    cout << "]\n" << flush;
                }
            }
        }
    }
    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "EXHAUSTIVE n=7 oriented SC Delta^-<=3 (unrestricted Delta^+): generated_SC=" << gen_sc
         << " non_SP_hits=" << gen_non_sp << " UNIQUE_non_SP=" << non_sp_seen.size()
         << " in " << fixed << setprecision(2) << dt << "s\n";
    return 0;
}
