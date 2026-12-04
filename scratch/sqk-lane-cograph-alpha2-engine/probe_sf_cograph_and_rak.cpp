#include <algorithm>
#include <cmath>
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

bool is_source_free(int n, const uint32_t* out) {
    uint32_t has_in = 0;
    for (int i = 0; i < n; ++i) has_in |= out[i];
    return has_in == ((1u << n) - 1);
}

void test_sf_cograph() {
    mt19937_64 rng(940030);
    int sf_tested = 0, sf_maxcov_not_qk = 0, sf_caseA_not_qk = 0;
    bool printed = false;
    for (int t = 0; t < 50000; ++t) {
        int n = 6 + (t % 7); // 6..12
        vector<int> verts(n); iota(verts.begin(), verts.end(), 0);
        auto root = make_cotree(verts, true, rng);
        uint32_t uadj[16] = {0}, out[16] = {0};
        vector<int> allv;
        build_uadj(root, uadj, allv);
        vector<uint32_t> part_mask;
        for (const auto& ch : root.ch) {
            uint32_t pm = 0, dummy[16] = {0}; vector<int> pv;
            build_uadj(ch, dummy, pv);
            for (int x : pv) pm |= (1u << x);
            part_mask.push_back(pm);
        }
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                if (uadj[i] & (1u << j)) {
                    if (rng() & 1) out[i] |= (1u << j); else out[j] |= (1u << i);
                }
        if (!is_source_free(n, out)) continue;
        sf_tested++;
        int64_t w[16] = {0}, wV = 0;
        for (int i = 0; i < n; ++i) {
            w[i] = (t % 2 == 0) ? (1 + rng() % 50) : (1LL << (rng() % 8));
            wV += w[i];
        }
        int64_t max_pw = 0;
        for (uint32_t pm : part_mask) {
            int64_t pw = 0; for (int i = 0; i < n; ++i) if (pm & (1u << i)) pw += w[i];
            max_pw = max(max_pw, pw);
        }
        bool isA = (2 * max_pw <= wV);
        vector<uint32_t> all_is;
        for (uint32_t pm : part_mask) enum_is(n, uadj, pm, 0, all_is);
        int64_t mc = -1; uint32_t mS = 0;
        for (uint32_t S : all_is) {
            uint32_t C = S; for (int i = 0; i < n; ++i) if (S & (1u << i)) C |= out[i];
            int64_t c = 0; for (int i = 0; i < n; ++i) if (C & (1u << i)) c += w[i];
            if (c > mc) { mc = c; mS = S; }
        }
        uint32_t full = (1u << n) - 1;
        bool any_qk = false;
        for (uint32_t S : all_is) {
            uint32_t C = S; for (int i = 0; i < n; ++i) if (S & (1u << i)) C |= out[i];
            int64_t c = 0; for (int i = 0; i < n; ++i) if (C & (1u << i)) c += w[i];
            if (c == mc && is_qk(n, out, full, S)) any_qk = true;
        }
        if (!any_qk) {
            sf_maxcov_not_qk++;
            if (isA) sf_caseA_not_qk++;
            if (!printed) {
                printed = true;
                cout << "=== SF COGRAPH MAXCOV_IS NOT H-QK: n=" << n << " isA=" << isA << " mS=" << mS << " mc=" << mc << " wV=" << wV << " ===\n";
                cout << "parts:"; for (uint32_t pm : part_mask) cout << " " << pm; cout << "\n";
                cout << "w=["; for (int i=0;i<n;++i) cout<<w[i]<<(i+1<n?",":""); cout<<"]\n";
                cout << "out=["; for (int i=0;i<n;++i) cout<<out[i]<<(i+1<n?",":""); cout<<"]\n";
            }
        }
    }
    cout << "=== SF COGRAPH SUMMARY (sf_tested=" << sf_tested << ") ===\n";
    cout << "sf_maxcov_not_qk = " << sf_maxcov_not_qk << " (Case A: " << sf_caseA_not_qk << ")\n";
}

void sa_attack_R_AK_fallback() {
    mt19937_64 rng(940031);
    int64_t both_phi_and_rmaxcov_fail = 0;
    int64_t both_phi_and_rphi_fail = 0;
    int64_t both_phi_and_allR_fail = 0;
    for (int rep = 0; rep < 300; ++rep) {
        int nR = 3 + (rep % 5), nA = 3 + ((rep / 5) % 5), nK = 3 + ((rep / 25) % 5);
        int n = nR + nA + nK;
        uint32_t maskR = (1u << nR) - 1, maskA = ((1u << nA) - 1) << nR, maskK = ((1u << nK) - 1) << (nR + nA);
        uint32_t out[20] = {0}; int64_t w[20] = {0};
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j) {
                bool inAK = ((maskA & (1u << i)) && (maskK & (1u << j))) || ((maskK & (1u << i)) && (maskA & (1u << j)));
                if (!inAK) { if (rng() & 1) out[i] |= (1u << j); else out[j] |= (1u << i); }
            }
        for (int i = 0; i < n; ++i) w[i] = 1 + (rng() % 100);

        auto eval = [&](const uint32_t* o, const int64_t* wt) {
            int64_t wR = 0, wA = 0, wK = 0;
            for (int i = 0; i < n; ++i) {
                if (maskR & (1u << i)) wR += wt[i];
                else if (maskA & (1u << i)) wA += wt[i];
                else wK += wt[i];
            }
            int64_t wV = wR + wA + wK;
            if (2 * (wA + wK) <= wV) return tuple<bool, double, bool, bool, bool>{false, -1e6, true, true, true};
            int64_t best_phi = -1, best_cov = -1;
            for (int a = nR; a < nR + nA; ++a) {
                uint32_t cA = ((1u << a) | o[a]) & maskA;
                int64_t mA = 0; for (int x = nR; x < nR + nA; ++x) if (cA & (1u << x)) mA += wt[x];
                for (int k = nR + nA; k < n; ++k) {
                    uint32_t cK = ((1u << k) | o[k]) & maskK;
                    int64_t mK = 0; for (int x = nR + nA; x < n; ++x) if (cK & (1u << x)) mK += wt[x];
                    uint32_t cR = (o[a] | o[k]) & maskR;
                    int64_t mR = 0; for (int x = 0; x < nR; ++x) if (cR & (1u << x)) mR += wt[x];
                    int64_t phi = 2 * mA + 2 * mK + mR;
                    int64_t cov = mA + mK + mR;
                    if (phi > best_phi || (phi == best_phi && cov > best_cov)) { best_phi = phi; best_cov = cov; }
                }
            }
            int64_t best_rcov = -1, best_rphi = -1;
            bool rcov_ok = false, rphi_ok = false, anyR_ok = false;
            int64_t max_r_min_slack = -(int64_t)1e15;
            for (int r = 0; r < nR; ++r) {
                uint32_t C = (1u << r) | o[r];
                int64_t cR = 0, cA = 0, cK = 0;
                for (int x = 0; x < n; ++x) if (C & (1u << x)) {
                    if (maskR & (1u << x)) cR += wt[x];
                    else if (maskA & (1u << x)) cA += wt[x];
                    else cK += wt[x];
                }
                int64_t s1 = 2 * (cR + cA + cK) - wV;
                int64_t s2 = 2 * cA + cR - wA;
                int64_t s3 = 2 * cK + cR - wK;
                int64_t ms = min({s1, s2, s3});
                max_r_min_slack = max(max_r_min_slack, ms);
                bool ok = (ms >= 0);
                if (ok) anyR_ok = true;
                int64_t rcov = cR + cA + cK, rphi = cR + 2 * cA + 2 * cK;
                if (rcov > best_rcov) { best_rcov = rcov; rcov_ok = ok; }
                else if (rcov == best_rcov && ok) rcov_ok = true;
                if (rphi > best_rphi) { best_rphi = rphi; rphi_ok = ok; }
                else if (rphi == best_rphi && ok) rphi_ok = true;
            }
            double phi_gap = (double)(2 * best_cov - wV) / max<int64_t>(1, wV);
            double r_gap = (double)max_r_min_slack / max<int64_t>(1, wV);
            // Maximize -phi_gap - r_gap (try to make BOTH negative!)
            double sc = -200.0 * phi_gap - 200.0 * r_gap - (rcov_ok ? 0.0 : -50.0) - (rphi_ok ? 0.0 : -50.0);
            return tuple<bool, double, bool, bool, bool>{true, sc, (2 * best_cov >= wV) || rcov_ok, (2 * best_cov >= wV) || rphi_ok, (2 * best_cov >= wV) || anyR_ok};
        };
        auto cur = eval(out, w);
        for (int step = 0; step < 500; ++step) {
            uint32_t no[20]; int64_t nw[20];
            copy(out, out + n, no); copy(w, w + n, nw);
            if (rng() & 1) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                bool inAK = ((maskA & (1u << u)) && (maskK & (1u << v))) || ((maskK & (1u << u)) && (maskA & (1u << v)));
                if (inAK) continue;
                if (rng() & 1) { no[u] |= (1u << v); no[v] &= ~(1u << u); }
                else { no[v] |= (1u << u); no[u] &= ~(1u << v); }
            } else {
                int u = rng() % n;
                nw[u] = max<int64_t>(1, (nw[u] * (50 + (int64_t)(rng() % 150))) / 100 + (int64_t)(rng() % 21) - 10);
            }
            auto ns = eval(no, nw);
            auto [valid, sc, ok_rcov, ok_rphi, ok_anyR] = ns;
            if (valid) {
                if (!ok_rcov) both_phi_and_rmaxcov_fail++;
                if (!ok_rphi) both_phi_and_rphi_fail++;
                if (!ok_anyR) both_phi_and_allR_fail++;
            }
            if (valid && (!get<0>(cur) || sc >= get<1>(cur) || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((sc - get<1>(cur)) / 10.0))) {
                copy(no, no + n, out); copy(nw, nw + n, w); cur = ns;
            }
        }
    }
    cout << "=== DIRECT SA ON R bowtie (A u K) FALLBACK (150k steps) ===\n";
    cout << "both_phi_and_rmaxcov_fail = " << both_phi_and_rmaxcov_fail << "\n";
    cout << "both_phi_and_rphi_fail    = " << both_phi_and_rphi_fail << "\n";
    cout << "both_phi_and_allR_fail    = " << both_phi_and_allR_fail << "\n";
}

int main() {
    test_sf_cograph();
    sa_attack_R_AK_fallback();
    return 0;
}
