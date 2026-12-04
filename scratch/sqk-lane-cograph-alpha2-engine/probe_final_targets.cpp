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

struct Dinic {
    struct Edge { int to, rev; int64_t cap; };
    int N;
    vector<vector<Edge>> g;
    vector<int> level, ptr;
    Dinic(int n) : N(n), g(n), level(n), ptr(n) {}
    void add_edge(int u, int v, int64_t c) {
        g[u].push_back({v, (int)g[v].size(), c});
        g[v].push_back({u, (int)g[u].size() - 1, 0});
    }
    bool bfs(int s, int t) {
        fill(level.begin(), level.end(), -1);
        vector<int> q = {s};
        level[s] = 0;
        for (size_t i = 0; i < q.size(); ++i) {
            int u = q[i];
            for (const auto& e : g[u]) if (e.cap > 0 && level[e.to] < 0) {
                level[e.to] = level[u] + 1;
                q.push_back(e.to);
            }
        }
        return level[t] >= 0;
    }
    int64_t dfs(int u, int t, int64_t pushed) {
        if (u == t || pushed == 0) return pushed;
        for (int& cid = ptr[u]; cid < (int)g[u].size(); ++cid) {
            auto& e = g[u][cid];
            if (e.cap > 0 && level[e.to] == level[u] + 1) {
                int64_t tr = dfs(e.to, t, min(pushed, e.cap));
                if (tr > 0) { e.cap -= tr; g[e.to][e.rev].cap += tr; return tr; }
            }
        }
        return 0;
    }
    int64_t max_flow(int s, int t) {
        int64_t flow = 0;
        while (bfs(s, t)) {
            fill(ptr.begin(), ptr.end(), 0);
            while (int64_t pushed = dfs(s, t, (int64_t)1e15)) flow += pushed;
        }
        return flow;
    }
    uint32_t min_cut_reachable(int s) {
        uint32_t vis = 0;
        vector<int> q = {s};
        vis |= (1u << s);
        for (size_t i = 0; i < q.size(); ++i) {
            int u = q[i];
            for (const auto& e : g[u]) if (e.cap > 0 && !(vis & (1u << e.to))) {
                vis |= (1u << e.to);
                q.push_back(e.to);
            }
        }
        return vis;
    }
};

int64_t hall_def_sub(int n, const uint32_t* out, const uint32_t* uadj, const int64_t* w, uint32_t submask, uint32_t S) {
    uint32_t C = S;
    for (int i = 0; i < n; ++i) if (S & (1u << i)) C |= (out[i] & submask);
    uint32_t U = submask & ~C;
    if (!U) return 0;
    int64_t wU = 0;
    for (int i = 0; i < n; ++i) if (U & (1u << i)) wU += w[i];
    int src = n, snk = n + 1;
    Dinic d(n + 2);
    const int64_t INF = (int64_t)1e13;
    for (int u = 0; u < n; ++u) {
        if (U & (1u << u)) {
            d.add_edge(src, u, w[u]);
            uint32_t nb = uadj[u] & C;
            while (nb) { int c = __builtin_ctz(nb); nb &= nb - 1; d.add_edge(u, c, INF); }
        } else if (C & (1u << u)) d.add_edge(u, snk, w[u]);
    }
    return max<int64_t>(0, wU - d.max_flow(src, snk));
}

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

// 1. Find smallest clean 0-digon witness on R bowtie (A u K) where ALL Phi-maximizers have cov < wV/2
void find_small_phi_cov_fail() {
    mt19937_64 rng(940040);
    for (int nR = 2; nR <= 3; ++nR) {
        for (int nA = 2; nA <= 3; ++nA) {
            for (int nK = 2; nK <= 3; ++nK) {
                int n = nR + nA + nK;
                uint32_t maskR = (1u << nR) - 1, maskA = ((1u << nA) - 1) << nR, maskK = ((1u << nK) - 1) << (nR + nA);
                for (int t = 0; t < 40000; ++t) {
                    uint32_t out[12] = {0}; int64_t w[12] = {0};
                    for (int i = 0; i < n; ++i)
                        for (int j = i + 1; j < n; ++j) {
                            bool inAK = ((maskA & (1u << i)) && (maskK & (1u << j))) || ((maskK & (1u << i)) && (maskA & (1u << j)));
                            if (!inAK) { if (rng() & 1) out[i] |= (1u << j); else out[j] |= (1u << i); }
                        }
                    int64_t wR = 0, wA = 0, wK = 0;
                    for (int i = 0; i < n; ++i) {
                        w[i] = 1 + (rng() % 20);
                        if (maskR & (1u << i)) wR += w[i];
                        else if (maskA & (1u << i)) wA += w[i];
                        else wK += w[i];
                    }
                    int64_t wV = wR + wA + wK;
                    if (2 * (wA + wK) <= wV) continue;
                    int64_t best_phi = -1, best_cov_among_phi = -1;
                    int phi_cnt = 0;
                    for (int a = nR; a < nR + nA; ++a) {
                        uint32_t cA = ((1u << a) | out[a]) & maskA;
                        int64_t mA = 0; for (int x = nR; x < nR + nA; ++x) if (cA & (1u << x)) mA += w[x];
                        for (int k = nR + nA; k < n; ++k) {
                            uint32_t cK = ((1u << k) | out[k]) & maskK;
                            int64_t mK = 0; for (int x = nR + nA; x < n; ++x) if (cK & (1u << x)) mK += w[x];
                            uint32_t cR = (out[a] | out[k]) & maskR;
                            int64_t mR = 0; for (int x = 0; x < nR; ++x) if (cR & (1u << x)) mR += w[x];
                            int64_t phi = 2 * mA + 2 * mK + mR;
                            int64_t cov = mA + mK + mR;
                            if (phi > best_phi) { best_phi = phi; best_cov_among_phi = cov; phi_cnt = 1; }
                            else if (phi == best_phi) { best_cov_among_phi = max(best_cov_among_phi, cov); phi_cnt++; }
                        }
                    }
                    if (2 * best_cov_among_phi < wV) {
                        cout << "=== SMALL PHI_MAX COV < wV/2 WITNESS: n=" << n
                             << " (" << nR << "," << nA << "," << nK << ") wV=" << wV
                             << " wA+wK=" << (wA+wK) << " best_phi=" << best_phi
                             << " best_cov=" << best_cov_among_phi << " phi_cnt=" << phi_cnt << " ===\n";
                        cout << "w=["; for (int i=0;i<n;++i) cout<<w[i]<<(i+1<n?",":""); cout<<"]\n";
                        cout << "out=["; for (int i=0;i<n;++i) cout<<out[i]<<(i+1<n?",":""); cout<<"]\n";
                        return;
                    }
                }
            }
        }
    }
    cout << "No small Phi-max cov fail found in n<=9\n";
}

// 2. Deep Case-B Cograph SA (100k steps, n=7..15, depth 3/4/5) attacking U_i(WH-IS(D_i) cap Q(H))
struct CotreeNode { bool is_leaf, is_join; int v; vector<CotreeNode> ch; };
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

void deep_cograph_caseB_sa() {
    mt19937_64 rng(940041);
    int64_t tested = 0, caseB_tested = 0, surv_fails = 0, wh_fails = 0, plain_fails = 0;
    for (int rep = 0; rep < 200; ++rep) {
        int n = 7 + (rep % 9); // n=7..15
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
        // Put largest part first
        sort(part_mask.begin(), part_mask.end(), [](uint32_t a, uint32_t b){ return __builtin_popcount(a) > __builtin_popcount(b); });
        vector<vector<uint32_t>> part_is(part_mask.size());
        for (size_t i = 0; i < part_mask.size(); ++i) enum_is(n, uadj, part_mask[i], 0, part_is[i]);
        bool dig = (rep % 5 == 0);
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                if (uadj[i] & (1u << j)) {
                    int r = rng() % (dig ? 5 : 2);
                    if (r == 0 || r == 2) out[i] |= (1u << j);
                    else if (r == 1 || r == 3) out[j] |= (1u << i);
                    else { out[i] |= (1u << j); out[j] |= (1u << i); }
                }
        int64_t w[16] = {0};
        for (int i = 0; i < n; ++i) {
            if (part_mask[0] & (1u << i)) w[i] = 20 + (rng() % 300);
            else w[i] = 1 + (rng() % 30);
        }
        uint32_t full = (1u << n) - 1;
        auto eval = [&](const uint32_t* o, const int64_t* wt) {
            int64_t wV = 0, max_pw = 0;
            for (int i = 0; i < n; ++i) wV += wt[i];
            for (uint32_t pm : part_mask) {
                int64_t pw = 0; for (int i = 0; i < n; ++i) if (pm & (1u << i)) pw += wt[i];
                max_pw = max(max_pw, pw);
            }
            bool isB = (2 * max_pw > wV);
            int spass = 0, qpass = 0;
            int64_t best_cov = -1;
            for (size_t pi = 0; pi < part_mask.size(); ++pi) {
                for (uint32_t S : part_is[pi]) {
                    if (!is_qk(n, o, full, S)) continue;
                    uint32_t C = S; for (int i = 0; i < n; ++i) if (S & (1u << i)) C |= o[i];
                    int64_t c = 0; for (int i = 0; i < n; ++i) if (C & (1u << i)) c += wt[i];
                    if (c > best_cov) best_cov = c;
                    int64_t dH = hall_def_sub(n, o, uadj, wt, full, S);
                    if (dH == 0) {
                        qpass++;
                        if (hall_def_sub(n, o, uadj, wt, part_mask[pi], S) == 0) spass++;
                    }
                }
            }
            return tuple<bool, int, int, int64_t, int64_t>{isB, spass, qpass, best_cov, wV};
        };
        auto cur = eval(out, w);
        auto score = [&](const auto& t) -> double {
            auto [isB, sp, qp, bc, wV] = t;
            return (isB ? 50.0 : 0.0) - 30.0 * sp - 10.0 * qp - 50.0 * (double)bc / max<int64_t>(1, wV);
        };
        double cur_sc = score(cur);
        for (int step = 0; step < 500; ++step) {
            uint32_t no[16]; int64_t nw[16];
            memcpy(no, out, sizeof(out)); memcpy(nw, w, sizeof(w));
            if (rng() & 1) {
                int u = rng() % n, v = rng() % n;
                if (u == v || !(uadj[u] & (1u << v))) continue;
                int r = rng() % (dig ? 3 : 2);
                if (r == 0) { no[u] |= (1u << v); no[v] &= ~(1u << u); }
                else if (r == 1) { no[v] |= (1u << u); no[u] &= ~(1u << v); }
                else { no[u] |= (1u << v); no[v] |= (1u << u); }
            } else {
                int u = rng() % n;
                nw[u] = max<int64_t>(1, (nw[u] * (30 + (int64_t)(rng() % 200))) / 100 + (int64_t)(rng() % 21) - 10);
            }
            auto ns = eval(no, nw);
            auto [isB, sp, qp, bc, wV] = ns;
            tested++;
            if (isB) caseB_tested++;
            if (2 * bc < wV) plain_fails++;
            if (qp == 0) wh_fails++;
            if (sp == 0) {
                surv_fails++;
                if (surv_fails <= 2) {
                    cout << "=== DEEP COGRAPH SURV FAIL! n=" << n << " isB=" << isB << " qp=" << qp << " wV=" << wV << " ===\n";
                    cout << "parts:"; for (uint32_t pm : part_mask) cout << " " << pm; cout << "\n";
                    cout << "w=["; for (int i=0;i<n;++i) cout<<nw[i]<<(i+1<n?",":""); cout<<"]\n";
                    cout << "out=["; for (int i=0;i<n;++i) cout<<no[i]<<(i+1<n?",":""); cout<<"]\n";
                }
            }
            double nsc = score(ns);
            if (nsc >= cur_sc || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((nsc - cur_sc) / 8.0)) {
                memcpy(out, no, sizeof(out)); memcpy(w, nw, sizeof(nw)); cur = ns; cur_sc = nsc;
            }
        }
    }
    cout << "=== DEEP CASE-B COGRAPH SA SUMMARY (tested=" << tested << ", Case B=" << caseB_tested << ") ===\n";
    cout << "plain_fails = " << plain_fails << "\n";
    cout << "wh_fails    = " << wh_fails << "\n";
    cout << "surv_fails  = " << surv_fails << "\n";
}

int main() {
    find_small_phi_cov_fail();
    deep_cograph_caseB_sa();
    return 0;
}
