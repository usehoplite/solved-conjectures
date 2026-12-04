#include <bits/stdc++.h>
using namespace std;

inline bool is_acyclic_mask(const uint16_t in_adj[8], uint16_t mask) {
    uint16_t rem = mask;
    while (rem) {
        uint16_t srcs = 0, m = rem;
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            if ((in_adj[v] & rem) == 0) srcs |= (1u << v);
        }
        if (!srcs) return false;
        rem &= ~srcs;
    }
    return true;
}

inline bool has_same_color_01(const uint16_t in_adj[8]) {
    for (uint16_t s = 0; s < 32; ++s) {
        uint16_t a1 = 3u | (s << 2);
        uint16_t a2 = ((~s) & 31u) << 2;
        if (is_acyclic_mask(in_adj, a2) && is_acyclic_mask(in_adj, a1)) return true;
    }
    return false;
}

uint32_t canon5(const uint16_t out5[5]) {
    int p[5] = {0, 1, 2, 3, 4};
    uint32_t best = UINT32_MAX;
    do {
        uint32_t code = 0;
        int bit = 0;
        for (int i = 0; i < 5; ++i)
            for (int j = i + 1; j < 5; ++j) {
                int u = p[i], v = p[j];
                uint32_t val = ((out5[u] >> v) & 1u) ? 1u : (((out5[v] >> u) & 1u) ? 2u : 0u);
                code |= (val << bit);
                bit += 2;
            }
        if (code < best) best = code;
    } while (next_permutation(p, p + 5));
    return best;
}

void verify_n8_case3a_unpruned() {
    unordered_set<uint32_t> seen;
    vector<array<uint16_t, 5>> g5_list;
    vector<pair<int,int>> pairs5;
    for (int i = 0; i < 5; ++i)
        for (int j = i + 1; j < 5; ++j)
            pairs5.push_back({i, j});

    uint16_t out5[5] = {}, in5[5] = {};
    int ind5[5] = {};
    function<void(int)> gen5 = [&](int idx) {
        if (idx == 10) {
            uint16_t tmp_in[8] = {};
            for (int i = 0; i < 5; ++i) tmp_in[i] = in5[i];
            if (is_acyclic_mask(tmp_in, 31u)) return;
            if (seen.insert(canon5(out5)).second) {
                array<uint16_t, 5> arr;
                for (int i = 0; i < 5; ++i) arr[i] = out5[i];
                g5_list.push_back(arr);
            }
            return;
        }
        auto [u, v] = pairs5[idx];
        gen5(idx + 1);
        if (ind5[v] < 3) {
            out5[u] |= (1u << v); in5[v] |= (1u << u); ind5[v]++;
            gen5(idx + 1);
            out5[u] &= ~(1u << v); in5[v] &= ~(1u << u); ind5[v]--;
        }
        if (ind5[u] < 3) {
            out5[v] |= (1u << u); in5[u] |= (1u << v); ind5[u]++;
            gen5(idx + 1);
            out5[v] &= ~(1u << u); in5[u] &= ~(1u << v); ind5[u]--;
        }
    };
    gen5(0);

    long long leaves = 0, forced_01 = 0, c8_non2ac = 0;
    for (const auto& g5 : g5_list) {
        uint16_t cur_in[8] = {}, cur_out[8] = {};
        int cur_ind[8] = {};
        for (int i = 0; i < 5; ++i)
            for (int j = 0; j < 5; ++j)
                if ((g5[i] >> j) & 1u) {
                    cur_out[i + 2] |= (1u << (j + 2));
                    cur_in[j + 2] |= (1u << (i + 2));
                    cur_ind[j + 2]++;
                }

        function<void(int)> dfs_w = [&](int w) {
            if (w == 7) {
                leaves++;
                if (!has_same_color_01(cur_in)) {
                    forced_01++;
                    for (uint16_t in7 = 0; in7 < 32; ++in7) {
                        int pc = __builtin_popcount(in7);
                        if (pc < 2 || pc > 3) continue;
                        uint16_t cin8[8], cout8[8];
                        memcpy(cin8, cur_in, sizeof(cur_in));
                        memcpy(cout8, cur_out, sizeof(cur_out));
                        cout8[7] = 3u;
                        cin8[0] |= (1u << 7); cin8[1] |= (1u << 7);
                        cin8[7] = (in7 << 2);
                        for (int u = 0; u < 5; ++u) if ((in7 >> u) & 1u) cout8[u + 2] |= (1u << 7);
                        bool deg_ok = true;
                        for (int u = 0; u < 8; ++u)
                            if (__builtin_popcount(cin8[u]) < 2 || __builtin_popcount(cout8[u]) < 2) { deg_ok = false; break; }
                        if (!deg_ok) continue;
                        bool is2ac = false;
                        for (uint16_t s = 0; s < 128; ++s) {
                            uint16_t a1 = (s << 1) | 1u;
                            if (is_acyclic_mask(cin8, a1) && is_acyclic_mask(cin8, 255u & ~a1)) { is2ac = true; break; }
                        }
                        if (!is2ac) c8_non2ac++;
                    }
                }
                return;
            }
            int need_min = max(0, 2 - cur_ind[w]);
            int need_max = 3 - cur_ind[w];
            if (need_min > 2 || need_max < 0) return;
            for (int s0 = 0; s0 < 3; ++s0) {
                if (s0 == 2 && cur_ind[0] >= 2) continue;
                for (int s1 = 0; s1 < 3; ++s1) {
                    if (s1 == 2 && cur_ind[1] >= 2) continue;
                    int added = (s0 == 1) + (s1 == 1);
                    if (added < need_min || added > need_max) continue;
                    if (s0 == 1) { cur_out[0] |= (1u << w); cur_in[w] |= 1u; cur_ind[w]++; }
                    else if (s0 == 2) { cur_out[w] |= 1u; cur_in[0] |= (1u << w); cur_ind[0]++; }
                    if (s1 == 1) { cur_out[1] |= (1u << w); cur_in[w] |= 2u; cur_ind[w]++; }
                    else if (s1 == 2) { cur_out[w] |= 2u; cur_in[1] |= (1u << w); cur_ind[1]++; }
                    dfs_w(w + 1);
                    if (s0 == 1) { cur_out[0] &= ~(1u << w); cur_in[w] &= ~1u; cur_ind[w]--; }
                    else if (s0 == 2) { cur_out[w] &= ~1u; cur_in[0] &= ~(1u << w); cur_ind[0]--; }
                    if (s1 == 1) { cur_out[1] &= ~(1u << w); cur_in[w] &= ~2u; cur_ind[w]--; }
                    else if (s1 == 2) { cur_out[w] &= ~2u; cur_in[1] &= ~(1u << w); cur_ind[1]--; }
                }
            }
        };
        // Option A: no arc between 0 and 1
        dfs_w(2);
        // Option B: 0 -> 1
        cur_out[0] |= 2u; cur_in[1] |= 1u; cur_ind[1]++;
        dfs_w(2);
        cur_out[0] &= ~2u; cur_in[1] &= ~1u; cur_ind[1]--;
    }
    cout << "[UNPRUNED VERIFY] G5=" << g5_list.size()
         << " total_leaves=" << leaves
         << " forced_01=" << forced_01
         << " c8_non2ac=" << c8_non2ac << "\n";
}

// Target 2: Check Clean 2-Seed Lemma on Cay(Z_12, {1, 3, 7}) + 3p (parity-2) and Bip3reg(side=4) + 3p!
struct Dig64 {
    int n;
    vector<uint64_t> out, in;
    Dig64(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1ULL << v); in[v] |= (1ULL << u); } }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
};

int count_clean_2seeds(const Dig64& D) {
    uint64_t full = (D.n == 64 ? ~0ULL : (1ULL << D.n) - 1);
    int cnt = 0;
    for (int u = 0; u < D.n; ++u) {
        for (int v = u + 1; v < D.n; ++v) {
            if (D.has_arc(u, v) || D.has_arc(v, u)) continue;
            uint64_t A = (1ULL << u) | (1ULL << v);
            uint64_t W = A | D.out[u] | D.out[v];
            uint64_t H0 = full & ~W;
            uint64_t S = 0;
            for (int w = 0; w < D.n; ++w)
                if (((H0 >> w) & 1ULL) && (D.in[w] & H0) == 0) S |= (1ULL << w);
            uint64_t H1 = H0 & ~S;
            // Check 1: H1 source-free
            bool sf = true;
            for (int w = 0; w < D.n; ++w)
                if (((H1 >> w) & 1ULL) && (D.in[w] & H1) == 0) { sf = false; break; }
            if (!sf) continue;
            // Check 2: N^-(A) cap H1 == empty
            if (((D.in[u] | D.in[v]) & H1) != 0) continue;
            // Check 3: |W| + |S| >= 4
            if (__builtin_popcountll(W | S) >= 4) cnt++;
        }
    }
    return cnt;
}

int main() {
    verify_n8_case3a_unpruned();

    // Target 2: Test Clean 2-Seed on Bip3reg(side=4, digons) + 3p (matched-hub) and Cay(Z_12,{1,3,7})+3p!
    Dig64 B(32);
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j)
            if (i != j) { B.add_arc(i, 4 + j); B.add_arc(4 + j, i); }
    for (int h = 0; h < 8; ++h)
        for (int k = 0; k < 3; ++k) B.add_arc(h, 8 + 3 * h + k);
    for (int i = 0; i < 4; ++i)
        for (int k = 0; k < 3; ++k) {
            B.add_arc(8 + 3 * i + k, 4 + i);
            B.add_arc(8 + 3 * (4 + i) + k, i);
        }
    cout << "Target 2 Bip3reg(4)+3p(matched): clean_2seeds=" << count_clean_2seeds(B) << "\n";

    // Also test Cay(Z_12, {1, 3, 7}) + 3p (partners point to h+2 or h+6)
    Dig64 C48(48);
    for (int i = 0; i < 12; ++i) {
        for (int s : {1, 3, 7}) C48.add_arc(i, (i + s) % 12);
        for (int k = 0; k < 3; ++k) {
            int p = 12 + 3 * i + k;
            C48.add_arc(i, p);
            C48.add_arc(p, (i + 2 + 2 * k) % 12);
        }
    }
    cout << "Target 2 Cay(Z_12,{1,3,7})+3p: clean_2seeds=" << count_clean_2seeds(C48) << "\n";

    // Also test: does a 3-hub or 4-hub clean seed work on C48? Or what is min Delta(v) on C48?
    uint64_t full48 = (1ULL << 48) - 1;
    int min_d1 = 100;
    for (int v = 0; v < 48; ++v) {
        uint64_t W = (1ULL << v) | C48.out[v];
        uint64_t H0 = full48 & ~W;
        int sc = 0;
        for (int w = 0; w < 48; ++w) if (((H0 >> w) & 1ULL) && (C48.in[w] & H0) == 0) sc++;
        min_d1 = min(min_d1, sc - __builtin_popcountll(C48.out[v]));
    }
    cout << "Target 2 Cay(Z_12,{1,3,7})+3p: min 1-seed Delta=" << min_d1 << "\n";
    return 0;
}
