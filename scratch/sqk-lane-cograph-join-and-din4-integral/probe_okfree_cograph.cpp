#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1U << v);
        in[v] |= (1U << u);
    }
    bool is_sc() const {
        for (int s = 0; s < n; s++) {
            uint32_t vis = 1U << s, q = 1U << s;
            while (q) {
                int u = __builtin_ctz(q);
                q &= q - 1;
                uint32_t nxt = out[u] & ~vis;
                vis |= nxt;
                q |= nxt;
            }
            if (vis != ((1U << n) - 1U)) return false;
        }
        return true;
    }
};

vector<uint32_t> get_qks(const Digraph& D) {
    int n = D.n;
    uint32_t full = (1U << n) - 1U;
    vector<uint32_t> qks;
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t q, uint32_t forb) {
        if (idx == n) {
            if (q == 0) return;
            uint32_t d1 = q;
            for (int i = 0; i < n; i++) if ((q >> i) & 1U) d1 |= D.out[i];
            uint32_t d2 = d1;
            for (int i = 0; i < n; i++) if ((d1 >> i) & 1U) d2 |= D.out[i];
            if ((d2 & full) == full) qks.push_back(q);
            return;
        }
        dfs(idx + 1, q, forb);
        if (!((forb >> idx) & 1U)) {
            dfs(idx + 1, q | (1U << idx), forb | D.out[idx] | D.in[idx] | (1U << idx));
        }
    };
    dfs(0, 0, 0);
    return qks;
}

bool has_out_kernel(const Digraph& D, const vector<uint32_t>& qks) {
    uint32_t full = (1U << D.n) - 1U;
    for (uint32_t q : qks) {
        uint32_t d1 = q;
        for (int i = 0; i < D.n; i++) if ((q >> i) & 1U) d1 |= D.out[i];
        if ((d1 & full) == full) return true;
    }
    return false;
}

// Generate a random depth-3 cograph: C = H1 bowtie H2 (or H1 bowtie H2 bowtie H3)
// where H1 = G1 u G2 (each G_i is a complete join or singleton)
Digraph random_depth3_cograph(int n, mt19937& rng, bool allow_digons) {
    Digraph D(n);
    uniform_real_distribution<double> U(0.0, 1.0);
    // Split n into k=2 or 3 co-components
    int k = (rng() % 3 == 0 && n >= 7) ? 3 : 2;
    vector<vector<int>> parts(k);
    // Ensure part 0 has size >= 3 so it can be a disjoint union with a non-trivial join inside
    int p0 = 3 + (rng() % (n - 3 - (k - 1) + 1));
    for (int i = 0; i < p0; i++) parts[0].push_back(i);
    int rem = n - p0;
    if (k == 2) {
        for (int i = p0; i < n; i++) parts[1].push_back(i);
    } else {
        int p1 = 1 + (rng() % (rem - 1));
        for (int i = p0; i < p0 + p1; i++) parts[1].push_back(i);
        for (int i = p0 + p1; i < n; i++) parts[2].push_back(i);
    }
    auto orient_pair = [&](int u, int v) {
        double r = U(rng);
        if (allow_digons && r < 0.15) { D.add_arc(u, v); D.add_arc(v, u); }
        else if (r < (allow_digons ? 0.575 : 0.5)) D.add_arc(u, v);
        else D.add_arc(v, u);
    };
    // Complete join between parts
    for (int a = 0; a < k; a++)
        for (int b = a + 1; b < k; b++)
            for (int u : parts[a])
                for (int v : parts[b])
                    orient_pair(u, v);
    // Inside each part of size >= 2: split into disjoint union of >= 2 sub-components,
    // each sub-component of size >= 2 is a complete join (depth 3!)
    for (int a = 0; a < k; a++) {
        int sz = (int)parts[a].size();
        if (sz < 2) continue;
        int s1 = 1 + (rng() % (sz - 1));
        // sub-comp 1: parts[a][0..s1-1], sub-comp 2: parts[a][s1..sz-1]
        auto make_join = [&](int l, int r) {
            int len = r - l;
            if (len < 2) return;
            int m = 1 + (rng() % (len - 1));
            for (int i = l; i < l + m; i++)
                for (int j = l + m; j < r; j++)
                    orient_pair(parts[a][i], parts[a][j]);
        };
        make_join(0, s1);
        make_join(s1, sz);
    }
    return D;
}

// Check how many QKs of C are SINGLETONS (kings) or DISJOINT PAIRS, and check if C has a 3-cycle of kings!
int main() {
    mt19937 rng(20261204);
    int total_sc = 0, ok_free = 0;
    int okf_has_3_disj_qks = 0, okf_has_3_kings = 0, okf_has_2_kings = 0, okf_has_0_kings = 0;
    int okf_all_parts_have_qk = 0, okf_1part_only = 0;
    for (int trial = 0; trial < 30000; trial++) {
        int n = 6 + (rng() % 5); // 6..10
        Digraph D = random_depth3_cograph(n, rng, (trial % 2 == 0));
        if (!D.is_sc()) continue;
        total_sc++;
        auto qks = get_qks(D);
        if (has_out_kernel(D, qks)) continue;
        ok_free++;
        int kings = 0;
        for (uint32_t q : qks) if (__builtin_popcount(q) == 1) kings++;
        if (kings >= 3) okf_has_3_kings++;
        else if (kings == 2) okf_has_2_kings++;
        else if (kings == 0) okf_has_0_kings++;
        // Check if there exist 3 pairwise disjoint QKs!
        bool has3 = false;
        int m = (int)qks.size();
        for (int i = 0; i < m && !has3; i++)
            for (int j = i + 1; j < m && !has3; j++) if ((qks[i] & qks[j]) == 0)
                for (int l = j + 1; l < m && !has3; l++)
                    if (((qks[i] | qks[j]) & qks[l]) == 0) has3 = true;
        if (has3) okf_has_3_disj_qks++;
    }
    cout << "total_sc=" << total_sc << " ok_free=" << ok_free << endl;
    cout << "  okf_has_3_kings=" << okf_has_3_kings << "/" << ok_free
         << " okf_has_2_kings=" << okf_has_2_kings
         << " okf_has_0_kings=" << okf_has_0_kings << endl;
    cout << "  okf_has_3_pairwise_disjoint_QKs=" << okf_has_3_disj_qks << "/" << ok_free << endl;
    return 0;
}
