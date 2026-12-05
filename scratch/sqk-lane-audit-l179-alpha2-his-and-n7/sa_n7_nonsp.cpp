#include <bits/stdc++.h>
using namespace std;

// Targeted SA on n=7 oriented SC digraphs to find ANY non-Strong-P digraph other than P_7!
// Also test ALL spanning subdigraphs of P_7 (2^21 is tiny) and all 1-arc/2-arc deletions of all 353 SC tournaments!

static inline uint32_t closed_out(int n, const uint32_t* outm, uint32_t S) {
    uint32_t r = S;
    for (uint32_t m = S; m; m &= m - 1) r |= outm[__builtin_ctz(m)];
    return r;
}

static inline uint32_t reach2(int n, const uint32_t* outm, uint32_t S) {
    uint32_t r1 = closed_out(n, outm, S);
    uint32_t r2 = r1;
    for (uint32_t m = r1; m; m &= m - 1) r2 |= outm[__builtin_ctz(m)];
    return r2;
}

bool is_sc(int n, const uint32_t* outm, const uint32_t* inm) {
    uint32_t full = (1u << n) - 1;
    uint32_t vis = 1, q = 1;
    while (q) {
        int u = __builtin_ctz(q); q &= q - 1;
        uint32_t nxt = outm[u] & ~vis; vis |= nxt; q |= nxt;
    }
    if (vis != full) return false;
    vis = 1; q = 1;
    while (q) {
        int u = __builtin_ctz(q); q &= q - 1;
        uint32_t nxt = inm[u] & ~vis; vis |= nxt; q |= nxt;
    }
    return vis == full;
}

void get_qks(int n, const uint32_t* outm, const uint32_t* inm, vector<uint32_t>& qks) {
    qks.clear();
    uint32_t full = (1u << n) - 1;
    uint32_t adj[8];
    for (int i = 0; i < n; ++i) adj[i] = outm[i] | inm[i] | (1u << i);
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forb) {
        if (cur && reach2(n, outm, cur) == full) qks.push_back(cur);
        for (int v = idx; v < n; ++v) {
            if (!((forb >> v) & 1)) dfs(v + 1, cur | (1u << v), forb | adj[v]);
        }
    };
    dfs(0, 0, 0);
}

// Count number of Strong P pairs; 0 means non-Strong-P!
int count_strong_p_pairs(int n, const uint32_t* outm, const vector<uint32_t>& qks) {
    uint32_t full = (1u << n) - 1;
    int m = (int)qks.size();
    uint32_t cl[128];
    for (int i = 0; i < m; ++i) cl[i] = closed_out(n, outm, qks[i]);
    int cnt = 0;
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j)
            if ((qks[i] & qks[j]) == 0 && (cl[i] | cl[j]) == full) cnt++;
    return cnt;
}

uint64_t canonical_hash_n7(const uint32_t* outm, const uint32_t* inm) {
    int score[7];
    for (int i = 0; i < 7; ++i) score[i] = (__builtin_popcount(outm[i]) << 4) | __builtin_popcount(inm[i]);
    int ord[7] = {0,1,2,3,4,5,6};
    sort(ord, ord + 7, [&](int a, int b) { return score[a] < score[b]; });
    vector<pair<int,int>> runs;
    for (int i = 0; i < 7; ) {
        int j = i;
        while (j < 7 && score[ord[j]] == score[ord[i]]) ++j;
        runs.push_back({i, j});
        i = j;
    }
    uint64_t best = ~0ULL;
    function<void(int)> gen = [&](int r) {
        if (r == (int)runs.size()) {
            uint64_t code = 0;
            for (int i = 0; i < 7; ++i) {
                uint32_t om = outm[ord[i]];
                for (int j = 0; j < 7; ++j) {
                    if (i == j) continue;
                    code = (code << 1) | ((om >> ord[j]) & 1);
                }
            }
            if (code < best) best = code;
            return;
        }
        int l = runs[r].first, h = runs[r].second;
        sort(ord + l, ord + h);
        do { gen(r + 1); } while (next_permutation(ord + l, ord + h));
    };
    gen(0);
    return best;
}

int main() {
    unordered_set<uint64_t> seen;
    auto record = [&](const uint32_t* outm, const uint32_t* inm, const vector<uint32_t>& qks, const char* tag) {
        uint64_t h = canonical_hash_n7(outm, inm);
        if (seen.insert(h).second) {
            int m = 0, mx_in = 0, mx_out = 0;
            for (int i = 0; i < 7; ++i) {
                m += __builtin_popcount(outm[i]);
                mx_in = max(mx_in, __builtin_popcount(inm[i]));
                mx_out = max(mx_out, __builtin_popcount(outm[i]));
            }
            cout << "FOUND [" << tag << "] #" << seen.size() << " m=" << m << " D-=" << mx_in << " D+=" << mx_out << " #QKs=" << qks.size() << " arcs=[";
            bool f = true;
            for (int i = 0; i < 7; ++i) for (int j = 0; j < 7; ++j) if ((outm[i] >> j) & 1) { if (!f) cout << ","; cout << "(" << i << "," << j << ")"; f = false; }
            cout << "]\n";
        }
    };

    // 1. Check ALL 2^21 spanning subdigraphs of P_7!
    {
        vector<pair<int,int>> p7_arcs;
        for (int i = 0; i < 7; ++i)
            for (int d : {1, 2, 4})
                p7_arcs.push_back({i, (i + d) % 7});
        int sc_sub = 0;
        for (uint32_t mask = 0; mask < (1u << 21); ++mask) {
            if (__builtin_popcount(mask) < 7) continue;
            uint32_t outm[7] = {0}, inm[7] = {0};
            for (int e = 0; e < 21; ++e) {
                if ((mask >> e) & 1) {
                    int u = p7_arcs[e].first, v = p7_arcs[e].second;
                    outm[u] |= (1u << v); inm[v] |= (1u << u);
                }
            }
            if (!is_sc(7, outm, inm)) continue;
            sc_sub++;
            vector<uint32_t> qks;
            get_qks(7, outm, inm, qks);
            if (count_strong_p_pairs(7, outm, qks) == 0) record(outm, inm, qks, "P7-sub");
        }
        cout << "Checked all 2^21 spanning subdigraphs of P_7: " << sc_sub << " SC subdigraphs, total unique non-SP so far: " << seen.size() << "\n";
    }

    // 2. Targeted SA minimizing count_strong_p_pairs across n=7 oriented SC (both unrestricted and Delta^-<=3)
    {
        auto t0 = chrono::steady_clock::now();
        mt19937 rng(777);
        long long sa_evals = 0;
        for (int restart = 0; ; ++restart) {
            double elapsed = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            if (elapsed > 18.0) break;
            uint32_t outm[7] = {0}, inm[7] = {0};
            bool d3_only = (restart % 3 == 0);
            int p = 35 + (rng() % 65);
            for (int i = 0; i < 7; ++i)
                for (int j = i + 1; j < 7; ++j)
                    if ((int)(rng() % 100) < p) {
                        int u = i, v = j;
                        if (rng() & 1) swap(u, v);
                        if (!d3_only || __builtin_popcount(inm[v]) < 3) {
                            outm[u] |= (1u << v); inm[v] |= (1u << u);
                        }
                    }
            if (!is_sc(7, outm, inm)) continue;
            vector<uint32_t> qks;
            get_qks(7, outm, inm, qks);
            int cur_sp = count_strong_p_pairs(7, outm, qks);
            sa_evals++;
            if (cur_sp == 0) record(outm, inm, qks, d3_only ? "SA-d3" : "SA-any");

            for (int step = 0; step < 200; ++step) {
                int u = rng() % 7, v = rng() % 7;
                if (u == v) continue;
                uint32_t old_om[7], old_im[7];
                memcpy(old_om, outm, sizeof(outm));
                memcpy(old_im, inm, sizeof(inm));

                // 3-state move on pair {u,v}: none, u->v, v->u
                int cur_st = ((outm[u] >> v) & 1) ? 1 : (((outm[v] >> u) & 1) ? 2 : 0);
                int nxt_st = (cur_st + 1 + (rng() % 2)) % 3;
                outm[u] &= ~(1u << v); inm[v] &= ~(1u << u);
                outm[v] &= ~(1u << u); inm[u] &= ~(1u << v);
                if (nxt_st == 1) { outm[u] |= (1u << v); inm[v] |= (1u << u); }
                else if (nxt_st == 2) { outm[v] |= (1u << u); inm[u] |= (1u << v); }

                if (d3_only) {
                    bool ok = true;
                    for (int i = 0; i < 7; ++i) if (__builtin_popcount(inm[i]) > 3) { ok = false; break; }
                    if (!ok) { memcpy(outm, old_om, sizeof(outm)); memcpy(inm, old_im, sizeof(inm)); continue; }
                }
                if (!is_sc(7, outm, inm)) {
                    memcpy(outm, old_om, sizeof(outm)); memcpy(inm, old_im, sizeof(inm)); continue;
                }
                get_qks(7, outm, inm, qks);
                int nxt_sp = count_strong_p_pairs(7, outm, qks);
                sa_evals++;
                if (nxt_sp == 0) record(outm, inm, qks, d3_only ? "SA-d3" : "SA-any");
                if (nxt_sp <= cur_sp || (rng() % 100) < 3) {
                    cur_sp = nxt_sp;
                } else {
                    memcpy(outm, old_om, sizeof(outm)); memcpy(inm, old_im, sizeof(inm));
                }
            }
        }
        cout << "SA complete: evals=" << sa_evals << " total unique non-Strong-P n=7 ori SC found=" << seen.size() << "\n";
    }
    return 0;
}
