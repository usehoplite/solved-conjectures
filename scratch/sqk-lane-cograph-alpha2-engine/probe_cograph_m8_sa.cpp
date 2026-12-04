#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <numeric>
#include <random>
#include <tuple>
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

int main() {
    mt19937_64 rng(940005);
    int m8_fails = 0;
    int m1_fails = 0;
    int total = 0;
    for (int rep = 0; rep < 200; ++rep) {
        int n = 6 + (rep % 8);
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
        vector<vector<uint32_t>> part_is(part_mask.size());
        for (size_t i = 0; i < part_mask.size(); ++i) enum_is(n, uadj, part_mask[i], 0, part_is[i]);
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                if (uadj[i] & (1u << j)) {
                    if (rng() & 1) out[i] |= (1u << j); else out[j] |= (1u << i);
                }
        int64_t w[16] = {0};
        for (int i = 0; i < n; ++i) w[i] = 1 + (rng() % 100);
        uint32_t full = (1u << n) - 1;

        auto eval = [&](const uint32_t* o, const int64_t* wt) {
            int64_t wV = 0;
            for (int i = 0; i < n; ++i) wV += wt[i];
            int ok_parts = 0;
            int64_t global_max = -1;
            int64_t best_ok_cov = -1;
            bool max_is_qk = false;
            for (size_t pi = 0; pi < part_mask.size(); ++pi) {
                int64_t bc = -1;
                for (uint32_t S : part_is[pi]) {
                    uint32_t C = S;
                    for (int i = 0; i < n; ++i) if (S & (1u << i)) C |= o[i];
                    int64_t c = 0;
                    for (int i = 0; i < n; ++i) if (C & (1u << i)) c += wt[i];
                    if (c > bc) bc = c;
                }
                if (bc > global_max) global_max = bc;
                bool part_ok = false;
                for (uint32_t S : part_is[pi]) {
                    uint32_t C = S;
                    for (int i = 0; i < n; ++i) if (S & (1u << i)) C |= o[i];
                    int64_t c = 0;
                    for (int i = 0; i < n; ++i) if (C & (1u << i)) c += wt[i];
                    if (c == bc && is_qk(n, o, full, S)) {
                        if (2 * c >= wV) part_ok = true;
                        best_ok_cov = max(best_ok_cov, c);
                    }
                }
                if (part_ok) ok_parts++;
            }
            for (size_t pi = 0; pi < part_mask.size(); ++pi)
                for (uint32_t S : part_is[pi]) {
                    uint32_t C = S;
                    for (int i = 0; i < n; ++i) if (S & (1u << i)) C |= o[i];
                    int64_t c = 0;
                    for (int i = 0; i < n; ++i) if (C & (1u << i)) c += wt[i];
                    if (c == global_max && is_qk(n, o, full, S)) max_is_qk = true;
                }
            return tuple<int, bool, int64_t, int64_t>{ok_parts, max_is_qk, best_ok_cov, wV};
        };
        auto cur = eval(out, w);
        auto score = [&](const auto& t) -> double {
            auto [okp, mqk, bok, wV] = t;
            double s = -50.0 * okp - (mqk ? 30.0 : 0.0);
            if (bok >= 0) s -= 100.0 * (double)bok / max<int64_t>(1, wV);
            return s;
        };
        double cur_sc = score(cur);
        for (int step = 0; step < 600; ++step) {
            uint32_t nout[16]; int64_t nw[16];
            memcpy(nout, out, sizeof(out)); memcpy(nw, w, sizeof(w));
            if (rng() & 1) {
                int u = rng() % n, v = rng() % n;
                if (u == v || !(uadj[u] & (1u << v))) continue;
                if (rng() & 1) { nout[u] |= (1u << v); nout[v] &= ~(1u << u); }
                else { nout[v] |= (1u << u); nout[u] &= ~(1u << v); }
            } else {
                int u = rng() % n;
                nw[u] = max<int64_t>(1, (nw[u] * (40 + (int64_t)(rng() % 180))) / 100 + (int64_t)(rng() % 21) - 10);
            }
            auto ns = eval(nout, nw);
            total++;
            auto [okp, mqk, bok, wV] = ns;
            if (!mqk) m1_fails++;
            if (okp == 0) {
                m8_fails++;
                if (m8_fails <= 2) {
                    cout << "=== M8 FAIL! n=" << n << " wV=" << wV << " ===\n";
                    cout << "parts:"; for (uint32_t pm : part_mask) cout << " " << pm; cout << "\n";
                    cout << "w = ["; for (int i = 0; i < n; ++i) cout << nw[i] << (i+1<n?",":""); cout << "]\n";
                    cout << "out = ["; for (int i = 0; i < n; ++i) cout << nout[i] << (i+1<n?",":""); cout << "]\n";
                }
            }
            double nsc = score(ns);
            double T = 10.0 * (1.0 - (double)step / 600.0) + 0.3;
            if (nsc >= cur_sc || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((nsc - cur_sc) / T)) {
                memcpy(out, nout, sizeof(out)); memcpy(w, nw, sizeof(w)); cur = ns; cur_sc = nsc;
            }
        }
    }
    cout << "\n=== COGRAPH M8 SA SUMMARY (" << total << " steps) ===\n";
    cout << "m1_fails (no global maxcov_IS is QK) = " << m1_fails << "\n";
    cout << "m8_fails (no part maxcov_IS is QK>=1/2) = " << m8_fails << "\n";
    return 0;
}
