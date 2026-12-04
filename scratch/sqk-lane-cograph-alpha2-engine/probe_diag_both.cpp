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

void diag_cograph_maxcov() {
    mt19937_64 rng(940020);
    int caseA_not_qk = 0, caseB_not_qk = 0;
    int printed_A = 0, printed_B = 0;
    for (int t = 0; t < 40000; ++t) {
        int n = 6 + (t % 6); // 6..11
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
        int64_t w[16] = {0}, wV = 0;
        for (int i = 0; i < n; ++i) {
            w[i] = (t % 2 == 0) ? (1 + rng() % 50) : (1LL << (rng() % 7));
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
            if (isA) {
                caseA_not_qk++;
                if (printed_A < 1) {
                    printed_A++;
                    cout << "=== Case A maxcov_IS NOT H-QK: n=" << n << " mS=" << mS << " mc=" << mc << " wV=" << wV << " ===\n";
                    cout << "parts:"; for (uint32_t pm : part_mask) cout << " " << pm; cout << "\n";
                    cout << "w=["; for (int i=0;i<n;++i) cout<<w[i]<<(i+1<n?",":""); cout<<"]\n";
                    cout << "out=["; for (int i=0;i<n;++i) cout<<out[i]<<(i+1<n?",":""); cout<<"]\n";
                }
            } else {
                caseB_not_qk++;
                if (printed_B < 1) {
                    printed_B++;
                    cout << "=== Case B maxcov_IS NOT H-QK: n=" << n << " mS=" << mS << " mc=" << mc << " wV=" << wV << " ===\n";
                    cout << "parts:"; for (uint32_t pm : part_mask) cout << " " << pm; cout << "\n";
                    cout << "w=["; for (int i=0;i<n;++i) cout<<w[i]<<(i+1<n?",":""); cout<<"]\n";
                    cout << "out=["; for (int i=0;i<n;++i) cout<<out[i]<<(i+1<n?",":""); cout<<"]\n";
                }
            }
        }
    }
    cout << "Case A maxcov_IS not QK = " << caseA_not_qk << ", Case B maxcov_IS not QK = " << caseB_not_qk << "\n";
}

void diag_R_AK_rules() {
    mt19937_64 rng(940021);
    int64_t phi_cov_fail = 0;
    int64_t r_maxcov_fail = 0;    // r* = argmax_{r in R} m(N^+_H[r])
    int64_t r_phi_fail = 0;       // r* = argmax_{r in R} (c_R + 2 c_A + 2 c_K)
    int64_t r_min_slack_fail = 0; // r* = argmax_{r in R} (2 c_R + 2 c_A + 2 c_K) = same as maxcov
    int64_t gbp_fail_when_phi_fail = 0; // Global-Best-Pair in A x K when Phi-max fails cov
    int64_t both_r_maxcov_and_gbp_fail = 0;
    for (int rep = 0; rep < 300; ++rep) {
        int nR = 2 + (rep % 5), nA = 2 + ((rep / 5) % 5), nK = 2 + ((rep / 25) % 5);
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
            if (2 * (wA + wK) <= wV) return pair<bool, int64_t>{false, 0};
            int64_t best_phi = -1, best_cov = -1;
            int64_t gbp_cov = -1; bool gbp_pass = false;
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
                    bool ok = (2 * cov >= wV && 2 * mA + mR >= wA && 2 * mK + mR >= wK);
                    if (phi > best_phi || (phi == best_phi && cov > best_cov)) { best_phi = phi; best_cov = cov; }
                    if (cov > gbp_cov) { gbp_cov = cov; gbp_pass = ok; }
                    else if (cov == gbp_cov && ok) gbp_pass = true;
                }
            }
            if (2 * best_cov < wV) {
                phi_cov_fail++;
                int64_t best_rcov = -1, best_rphi = -1;
                bool rcov_ok = false, rphi_ok = false;
                for (int r = 0; r < nR; ++r) {
                    uint32_t C = (1u << r) | o[r];
                    int64_t cR = 0, cA = 0, cK = 0;
                    for (int x = 0; x < n; ++x) if (C & (1u << x)) {
                        if (maskR & (1u << x)) cR += wt[x];
                        else if (maskA & (1u << x)) cA += wt[x];
                        else cK += wt[x];
                    }
                    int64_t rcov = cR + cA + cK;
                    int64_t rphi = cR + 2 * cA + 2 * cK;
                    bool ok = (2 * rcov >= wV && 2 * cA + cR >= wA && 2 * cK + cR >= wK);
                    if (rcov > best_rcov) { best_rcov = rcov; rcov_ok = ok; }
                    else if (rcov == best_rcov && ok) rcov_ok = true;
                    if (rphi > best_rphi) { best_rphi = rphi; rphi_ok = ok; }
                    else if (rphi == best_rphi && ok) rphi_ok = true;
                }
                if (!rcov_ok) r_maxcov_fail++;
                if (!rphi_ok) r_phi_fail++;
                if (!gbp_pass) gbp_fail_when_phi_fail++;
                if (!rcov_ok && !gbp_pass) both_r_maxcov_and_gbp_fail++;
            }
            return pair<bool, int64_t>{true, 2 * best_cov - wV};
        };
        auto cur = eval(out, w);
        for (int step = 0; step < 300; ++step) {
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
            if (ns.first && (!cur.first || ns.second <= cur.second || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cur.second - ns.second) / 20.0))) {
                copy(no, no + n, out); copy(nw, nw + n, w); cur = ns;
            }
        }
    }
    cout << "=== R bowtie (A u K) EXPLICIT RULE CHECK (phi_cov_fail=" << phi_cov_fail << ") ===\n";
    cout << "r_maxcov_fail = " << r_maxcov_fail << "\n";
    cout << "r_phi_fail    = " << r_phi_fail << "\n";
    cout << "gbp_fail_when_phi_fail = " << gbp_fail_when_phi_fail << "\n";
    cout << "both_r_maxcov_and_gbp_fail = " << both_r_maxcov_and_gbp_fail << "\n";
}

int main() {
    diag_cograph_maxcov();
    diag_R_AK_rules();
    return 0;
}
