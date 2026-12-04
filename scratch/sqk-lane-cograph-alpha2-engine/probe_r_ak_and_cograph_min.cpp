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

// Part 1: Test H = R bowtie (A u K) with R, A, K semicomplete and m(A)+m(K) > m(V)/2.
// Check:
// (a) Can the Phi-maximizer (a*, k*) EVER have m(N^+_H[{a*, k*}]) < m(V)/2?
// (b) If (a*, k*) has cov < m(V)/2, does SOME r in R ALWAYS pass WH-IS(H, m)?
void test_R_AK() {
    mt19937_64 rng(940010);
    int64_t tested = 0, phi_cov_fail = 0, phi_and_allR_fail = 0;
    bool printed = false;
    for (int rep = 0; rep < 300; ++rep) {
        int nR = 2 + (rep % 5);
        int nA = 2 + ((rep / 5) % 5);
        int nK = 2 + ((rep / 25) % 5);
        int n = nR + nA + nK;
        uint32_t maskR = ((1u << nR) - 1);
        uint32_t maskA = ((1u << nA) - 1) << nR;
        uint32_t maskK = ((1u << nK) - 1) << (nR + nA);
        uint32_t out[20] = {0};
        int64_t w[20] = {0};
        auto orient_pair = [&](int u, int v, bool dig) {
            int r = rng() % (dig ? 5 : 2);
            if (r == 0 || r == 2) out[u] |= (1u << v);
            else if (r == 1 || r == 3) out[v] |= (1u << u);
            else { out[u] |= (1u << v); out[v] |= (1u << u); }
        };
        bool dig = (rep % 4 == 0);
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j) {
                bool inA = (maskA & (1u << i)) && (maskK & (1u << j));
                bool inK = (maskK & (1u << i)) && (maskA & (1u << j));
                if (!inA && !inK) orient_pair(i, j, dig);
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
            if (2 * (wA + wK) <= wV) return tuple<bool, int64_t, bool>{false, 0, true};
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
                    if (phi > best_phi || (phi == best_phi && cov > best_cov)) {
                        best_phi = phi; best_cov = cov;
                    }
                }
            }
            // Check if any r in R passes WH-IS(H, m):
            // On R bowtie (A u K), {r} passes WH-IS iff:
            // (1) cov(r) >= wV/2, (2) 2*m(C_r cap A) + m(C_r cap R) >= wA, (3) 2*m(C_r cap K) + m(C_r cap R) >= wK!
            bool anyR = false;
            for (int r = 0; r < nR; ++r) {
                uint32_t C = (1u << r) | o[r];
                int64_t cR = 0, cA = 0, cK = 0;
                for (int x = 0; x < n; ++x) if (C & (1u << x)) {
                    if (maskR & (1u << x)) cR += wt[x];
                    else if (maskA & (1u << x)) cA += wt[x];
                    else cK += wt[x];
                }
                if (2 * (cR + cA + cK) >= wV && 2 * cA + cR >= wA && 2 * cK + cR >= wK) {
                    anyR = true; break;
                }
            }
            return tuple<bool, int64_t, bool>{true, 2 * best_cov - wV, anyR};
        };

        auto cur = eval(out, w);
        auto score = [&](const auto& t) -> double {
            auto [valid, gap, anyR] = t;
            if (!valid) return -1e6;
            return -(double)gap - (anyR ? 0.0 : 500.0);
        };
        double cur_sc = score(cur);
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
            auto [valid, gap, anyR] = ns;
            if (valid) {
                tested++;
                if (gap < 0) {
                    phi_cov_fail++;
                    if (!printed) {
                        printed = true;
                        cout << "=== PHI_MAX COV < wV/2 on R bowtie (A u K)! nR=" << nR << " nA=" << nA << " nK=" << nK
                             << " gap=" << gap << " anyR_passes=" << anyR << " ===\n";
                    }
                    if (!anyR) {
                        phi_and_allR_fail++;
                        cout << "!!! BOTH PHI_MAX AND ALL R FAIL! nR=" << nR << " nA=" << nA << " nK=" << nK << "\n";
                    }
                }
            }
            double nsc = score(ns);
            if (nsc >= cur_sc || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((nsc - cur_sc) / 20.0)) {
                copy(no, no + n, out); copy(nw, nw + n, w); cur = ns; cur_sc = nsc;
            }
        }
    }
    cout << "=== R bowtie (A u K) SUMMARY (tested=" << tested << ") ===\n";
    cout << "phi_cov_fail (Phi-max has cov < wV/2) = " << phi_cov_fail << "\n";
    cout << "phi_and_allR_fail                     = " << phi_and_allR_fail << "\n";
}

// Part 2: Find smallest cograph join where maxcov_IS is not H-QK
void find_small_cograph_m1() {
    mt19937_64 rng(940011);
    // Try n = 5, 6, 7 joins: D1 = (P2 u {v}), D2 = ...
    // Specifically test (P2 u P1) bowtie P2 (n=5) and (P2 u P1) bowtie (P2 u P1) (n=6)
    for (int n : {5, 6}) {
        uint32_t uadj[8] = {0};
        vector<uint32_t> parts;
        if (n == 5) {
            // D1 = {0} u (1-2), D2 = (3-4)
            parts = {0b00111, 0b11000};
            uadj[1] |= (1u << 2); uadj[2] |= (1u << 1);
            uadj[3] |= (1u << 4); uadj[4] |= (1u << 3);
        } else {
            // D1 = {0} u (1-2), D2 = {3} u (4-5)
            parts = {0b000111, 0b111000};
            uadj[1] |= (1u << 2); uadj[2] |= (1u << 1);
            uadj[4] |= (1u << 5); uadj[5] |= (1u << 4);
        }
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) {
                bool p1 = (parts[0] & (1u << i)) && (parts[1] & (1u << j));
                bool p2 = (parts[1] & (1u << i)) && (parts[0] & (1u << j));
                if (p1 || p2) uadj[i] |= (1u << j);
            }
        vector<uint32_t> all_is;
        for (uint32_t pm : parts) enum_is(n, uadj, pm, 0, all_is);
        uint32_t full = (1u << n) - 1;
        bool found = false;
        for (int t = 0; t < 20000 && !found; ++t) {
            uint32_t out[8] = {0};
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (uadj[i] & (1u << j)) {
                        if (rng() & 1) out[i] |= (1u << j); else out[j] |= (1u << i);
                    }
            int64_t w[8] = {0};
            for (int i = 0; i < n; ++i) w[i] = 1 + (rng() % 50);
            int64_t mc = -1;
            for (uint32_t S : all_is) {
                uint32_t C = S;
                for (int i = 0; i < n; ++i) if (S & (1u << i)) C |= out[i];
                int64_t c = 0; for (int i = 0; i < n; ++i) if (C & (1u << i)) c += w[i];
                mc = max(mc, c);
            }
            bool any_qk = false;
            uint32_t badS = 0;
            for (uint32_t S : all_is) {
                uint32_t C = S;
                for (int i = 0; i < n; ++i) if (S & (1u << i)) C |= out[i];
                int64_t c = 0; for (int i = 0; i < n; ++i) if (C & (1u << i)) c += w[i];
                if (c == mc) {
                    if (is_qk(n, out, full, S)) any_qk = true;
                    else badS = S;
                }
            }
            if (!any_qk) {
                found = true;
                cout << "=== SMALLEST MAXCOV_IS NOT H-QK: n=" << n << " badS=" << badS << " mc=" << mc << " ===\n";
                cout << "w=["; for (int i=0;i<n;++i) cout<<w[i]<<(i+1<n?",":""); cout<<"]\n";
                cout << "out=["; for (int i=0;i<n;++i) cout<<out[i]<<(i+1<n?",":""); cout<<"]\n";
            }
        }
        if (!found) cout << "n=" << n << ": 0 maxcov_IS-not-QK in 20k trials\n";
    }
}

int main() {
    test_R_AK();
    find_small_cograph_m1();
    return 0;
}
