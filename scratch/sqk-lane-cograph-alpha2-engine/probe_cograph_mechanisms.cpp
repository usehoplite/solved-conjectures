#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>

using namespace std;

bool is_qk(int n, const uint32_t* out, uint32_t submask, uint32_t S) {
    uint32_t C = S;
    for (int i = 0; i < n; ++i) if (S & (1u << i)) C |= (out[i] & submask);
    uint32_t C2 = C;
    for (int i = 0; i < n; ++i) if (C & (1u << i)) C2 |= (out[i] & submask);
    return (C2 & submask) == submask;
}

void enum_is(int n, const uint32_t* uadj, uint32_t rem, uint32_t cur, vector<uint32_t>& res) {
    if (rem == 0) { if (cur) res.push_back(cur); return; }
    int v = __builtin_ctz(rem);
    uint32_t next_rem = rem & ~(1u << v);
    enum_is(n, uadj, next_rem, cur, res);
    enum_is(n, uadj, next_rem & ~uadj[v], cur | (1u << v), res);
}

struct CotreeNode {
    bool is_leaf, is_join;
    int v;
    vector<CotreeNode> ch;
};

CotreeNode make_cotree(const vector<int>& verts, bool force_join, mt19937_64& rng) {
    if (verts.size() == 1) return {true, false, verts[0], {}};
    CotreeNode node{false, force_join, -1, {}};
    int sz = verts.size();
    int k = (sz == 2) ? 2 : uniform_int_distribution<int>(2, min(sz, force_join ? 5 : 4))(rng);
    vector<vector<int>> parts(k);
    for (int i = 0; i < k; ++i) parts[i].push_back(verts[i]);
    for (int i = k; i < sz; ++i) parts[rng() % k].push_back(verts[i]);
    for (int i = 0; i < k; ++i) node.ch.push_back(make_cotree(parts[i], !force_join, rng));
    return node;
}

void build_uadj(const CotreeNode& node, uint32_t* uadj, vector<int>& verts) {
    if (node.is_leaf) { verts.push_back(node.v); return; }
    vector<vector<int>> ch_verts(node.ch.size());
    for (size_t i = 0; i < node.ch.size(); ++i) {
        build_uadj(node.ch[i], uadj, ch_verts[i]);
        for (int x : ch_verts[i]) verts.push_back(x);
    }
    if (node.is_join)
        for (size_t i = 0; i < ch_verts.size(); ++i)
            for (size_t j = i + 1; j < ch_verts.size(); ++j)
                for (int u : ch_verts[i]) for (int v : ch_verts[j]) {
                    uadj[u] |= (1u << v); uadj[v] |= (1u << u);
                }
}

// Test: on a complete join H = D_1 bowtie ... bowtie D_k:
// M1: Does maxcov_IS ALWAYS belong to Q(H)?
// M2: Does there ALWAYS exist a vertex v in V(H) such that SOME IS S subset D(v) containing v is in Q(H) and cov >= w(V)/2?
// M3: For each part D_i, let S_i be a maxcov_IS of H restricted to I(D_i) (maximizing global H-coverage m(N^+_H[S]) over S in I(D_i)).
//     Does the BEST of {S_1, ..., S_k} ALWAYS belong to Q(H)?? (Wait: that's just M1!)
// M4: What if for each part D_i, we pick Q_i = argmax_{S in I(D_i)} m(N^+_H[S])? If Q_i not in Q(H), why?
// M5: Does EVERY cograph H have a Q in Q(H) such that for EVERY u in V, N^+_H[u] is NOT strictly better?
// M6: Check whether max_{S in I(H) cap Q(H)} m(N^+_H[S]) >= m(V)/2 ALWAYS has a witness among
//     {S in I(H) : S is a MAXIMAL IS of H} (maximal under inclusion)!
// M7: Check whether for ANY S in I(H) with S not in Q(H), letting Z = V \ N^{++}_H[S],
//     there is ALWAYS an IS Q_Z in Q(H[Z]) with m(N^+_H[Q_Z]) > m(N^+_H[S]) (strictly larger coverage)!
int main() {
    mt19937_64 rng(940004);
    int trials = 20000;
    int m1_not_qk = 0;
    int m6_maxis_fail = 0;
    int m7_z_strict_fail = 0;
    int m7_z_weak_fail = 0; // max_{Q_Z in Q(H[Z])} m(N^+_H[Q_Z]) < m(V)/2 when m(N^+_H[S]) >= m(V)/2
    int m7_any_z_qk_cov_half = 0;
    int m8_part_maxcov_is_hqk_half = 0; // among {S_i = argmax_{S in I(D_i)} m(N^+_H[S])}, does at least one S_i lie in Q(H) with cov >= wV/2?
    int m9_best_v_ext_fail = 0; // Let v* = argmax_v m(N^+_H[v]). Does some IS in D(v*) containing v* work?

    for (int t = 0; t < trials; ++t) {
        int n = 6 + (t % 7); // n = 6..12
        vector<int> verts(n);
        iota(verts.begin(), verts.end(), 0);
        auto root = make_cotree(verts, true, rng);
        uint32_t uadj[16] = {0}, out[16] = {0};
        vector<int> allv;
        build_uadj(root, uadj, allv);
        vector<uint32_t> part_mask;
        for (const auto& ch : root.ch) {
            uint32_t pm = 0, dummy[16] = {0};
            vector<int> pv;
            build_uadj(ch, dummy, pv);
            for (int x : pv) pm |= (1u << x);
            part_mask.push_back(pm);
        }
        bool allow_digons = (t % 4 == 0);
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                if (uadj[i] & (1u << j)) {
                    int r = rng() % (allow_digons ? 5 : 2);
                    if (r == 0 || r == 2) out[i] |= (1u << j);
                    else if (r == 1 || r == 3) out[j] |= (1u << i);
                    else { out[i] |= (1u << j); out[j] |= (1u << i); }
                }
        int64_t w[16] = {0}, wV = 0;
        for (int i = 0; i < n; ++i) {
            w[i] = (t % 2 == 0) ? (1 + rng() % 50) : (1LL << (rng() % 7));
            wV += w[i];
        }
        uint32_t full = (1u << n) - 1;
        vector<uint32_t> all_is;
        for (uint32_t pm : part_mask) enum_is(n, uadj, pm, 0, all_is);

        auto get_cov = [&](uint32_t S) {
            uint32_t C = S;
            for (int i = 0; i < n; ++i) if (S & (1u << i)) C |= out[i];
            int64_t c = 0;
            for (int i = 0; i < n; ++i) if (C & (1u << i)) c += w[i];
            return c;
        };

        int64_t maxcov = -1;
        uint32_t maxS = 0;
        bool any_maxcov_is_qk = false;
        bool any_maximal_is_qk_half = false;
        for (uint32_t S : all_is) {
            int64_t c = get_cov(S);
            if (c > maxcov) { maxcov = c; maxS = S; }
        }
        for (uint32_t S : all_is) {
            int64_t c = get_cov(S);
            if (c == maxcov && is_qk(n, out, full, S)) any_maxcov_is_qk = true;
            // Check maximal IS
            uint32_t nb = S;
            for (int i = 0; i < n; ++i) if (S & (1u << i)) nb |= uadj[i];
            if (nb == full && is_qk(n, out, full, S) && 2 * c >= wV) any_maximal_is_qk_half = true;
        }
        if (!any_maxcov_is_qk) {
            m1_not_qk++;
            // Check M7 on maxS
            uint32_t C = maxS;
            for (int i = 0; i < n; ++i) if (maxS & (1u << i)) C |= out[i];
            uint32_t C2 = C;
            for (int i = 0; i < n; ++i) if (C & (1u << i)) C2 |= out[i];
            uint32_t Z = full & ~C2;
            vector<uint32_t> z_is;
            enum_is(n, uadj, Z, 0, z_is);
            int64_t best_z_cov = -1;
            for (uint32_t Qz : z_is) {
                if (!is_qk(n, out, Z, Qz)) continue;
                best_z_cov = max(best_z_cov, get_cov(Qz));
            }
            if (best_z_cov <= maxcov) m7_z_strict_fail++;
            if (2 * best_z_cov < wV) m7_z_weak_fail++;
        }
        if (!any_maximal_is_qk_half) m6_maxis_fail++;

        // Check M8: per-part maxcov IS
        bool ok8 = false;
        for (uint32_t pm : part_mask) {
            vector<uint32_t> pis;
            enum_is(n, uadj, pm, 0, pis);
            int64_t bc = -1;
            for (uint32_t S : pis) bc = max(bc, get_cov(S));
            for (uint32_t S : pis)
                if (get_cov(S) == bc && is_qk(n, out, full, S) && 2 * bc >= wV) ok8 = true;
        }
        if (!ok8) m8_part_maxcov_is_hqk_half++;
    }
    cout << "=== COGRAPH MECHANISM PROBE (" << trials << " joins, n=6..12) ===\n";
    cout << "m1_not_qk (no maxcov_IS is H-QK)         = " << m1_not_qk << "\n";
    cout << "m6_maxis_fail (no maximal IS is H-QK>=1/2)= " << m6_maxis_fail << "\n";
    cout << "m7_z_strict_fail (best Qz <= maxcov)      = " << m7_z_strict_fail << "\n";
    cout << "m7_z_weak_fail (best Qz < wV/2)           = " << m7_z_weak_fail << "\n";
    cout << "m8_part_maxcov_is_hqk_half_fail           = " << m8_part_maxcov_is_hqk_half << "\n";
    return 0;
}
