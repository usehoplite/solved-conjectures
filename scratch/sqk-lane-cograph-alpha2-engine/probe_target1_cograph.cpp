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
};

int64_t hall_deficit(int n, const uint32_t* out, const uint32_t* uadj, const int64_t* w, uint32_t submask, uint32_t S) {
    uint32_t C = S;
    for (int i = 0; i < n; ++i) if (S & (1u << i)) C |= (out[i] & submask);
    uint32_t U = submask & ~C;
    if (U == 0) return 0;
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
        } else if (C & (1u << u)) {
            d.add_edge(u, snk, w[u]);
        }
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

struct CotreeNode {
    bool is_leaf;
    bool is_join;
    int v;
    vector<CotreeNode> ch;
};

CotreeNode make_cotree(const vector<int>& verts, bool force_join, int depth, mt19937_64& rng) {
    if (verts.size() == 1) return {true, false, verts[0], {}};
    CotreeNode node;
    node.is_leaf = false;
    node.is_join = force_join;
    int sz = verts.size();
    int k = (sz == 2) ? 2 : uniform_int_distribution<int>(2, min(sz, force_join ? 5 : 4))(rng);
    vector<vector<int>> parts(k);
    for (int i = 0; i < k; ++i) parts[i].push_back(verts[i]);
    for (int i = k; i < sz; ++i) parts[rng() % k].push_back(verts[i]);
    for (int i = 0; i < k; ++i) {
        node.ch.push_back(make_cotree(parts[i], !force_join, depth + 1, rng));
    }
    return node;
}

void build_uadj(const CotreeNode& node, uint32_t* uadj, vector<int>& verts) {
    if (node.is_leaf) { verts.push_back(node.v); return; }
    vector<vector<int>> ch_verts(node.ch.size());
    for (size_t i = 0; i < node.ch.size(); ++i) {
        build_uadj(node.ch[i], uadj, ch_verts[i]);
        for (int x : ch_verts[i]) verts.push_back(x);
    }
    if (node.is_join) {
        for (size_t i = 0; i < ch_verts.size(); ++i)
            for (size_t j = i + 1; j < ch_verts.size(); ++j)
                for (int u : ch_verts[i])
                    for (int v : ch_verts[j]) {
                        uadj[u] |= (1u << v);
                        uadj[v] |= (1u << u);
                    }
    }
}

int main() {
    mt19937_64 rng(940002);
    int64_t total_tested = 0;
    int64_t caseA_tested = 0, caseB_tested = 0;
    int64_t plain_wlqk_fails = 0;
    int64_t wh_wlqk_fails = 0;
    int64_t surv_union_part_whis_hqk_fails = 0;
    double min_caseA_best_ratio = 1.0;

    for (int rep = 0; rep < 150; ++rep) {
        int n = 7 + (rep % 8);
        vector<int> verts(n);
        iota(verts.begin(), verts.end(), 0);
        auto root = make_cotree(verts, true, 0, rng);
        uint32_t uadj[16] = {0}, out[16] = {0};
        vector<int> allv;
        build_uadj(root, uadj, allv);
        vector<uint32_t> part_mask;
        for (const auto& ch : root.ch) {
            uint32_t pm = 0;
            vector<int> pv;
            uint32_t dummy[16] = {0};
            build_uadj(ch, dummy, pv);
            for (int x : pv) pm |= (1u << x);
            part_mask.push_back(pm);
        }

        vector<vector<uint32_t>> part_is(part_mask.size());
        for (size_t i = 0; i < part_mask.size(); ++i) {
            enum_is(n, uadj, part_mask[i], 0, part_is[i]);
        }

        bool allow_digons = (rep % 4 == 0);
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                if (uadj[i] & (1u << j)) {
                    int r = rng() % (allow_digons ? 5 : 2);
                    if (r == 0 || r == 2) out[i] |= (1u << j);
                    else if (r == 1 || r == 3) out[j] |= (1u << i);
                    else { out[i] |= (1u << j); out[j] |= (1u << i); }
                }
        int64_t w[16] = {0};
        bool force_caseB = (rep % 3 != 0);
        for (int i = 0; i < n; ++i) {
            if (force_caseB && (part_mask[0] & (1u << i))) w[i] = 10 + (rng() % 200);
            else w[i] = 1 + (rng() % (force_caseB ? 30 : 150));
        }

        uint32_t full = (1u << n) - 1;
        auto eval_cograph = [&](const uint32_t* o, const int64_t* wt) {
            int64_t wV = 0;
            for (int i = 0; i < n; ++i) wV += wt[i];
            int64_t max_part_w = 0;
            for (uint32_t pm : part_mask) {
                int64_t pw = 0;
                for (int i = 0; i < n; ++i) if (pm & (1u << i)) pw += wt[i];
                max_part_w = max(max_part_w, pw);
            }
            bool is_caseA = (2 * max_part_w <= wV);

            int64_t best_qk_cov = -1;
            int64_t best_qk_def = (int64_t)1e15;
            int64_t best_surv_def = (int64_t)1e15;
            int surv_pass_cnt = 0;
            int qk_pass_cnt = 0;

            for (size_t pi = 0; pi < part_mask.size(); ++pi) {
                for (uint32_t S : part_is[pi]) {
                    if (!is_qk(n, o, full, S)) continue;
                    uint32_t C = S;
                    for (int i = 0; i < n; ++i) if (S & (1u << i)) C |= o[i];
                    int64_t cov = 0;
                    for (int i = 0; i < n; ++i) if (C & (1u << i)) cov += wt[i];
                    if (cov > best_qk_cov) best_qk_cov = cov;
                    int64_t defH = hall_deficit(n, o, uadj, wt, full, S);
                    if (defH < best_qk_def) best_qk_def = defH;
                    if (defH == 0) qk_pass_cnt++;
                    int64_t defP = hall_deficit(n, o, uadj, wt, part_mask[pi], S);
                    if (defP == 0) {
                        if (defH < best_surv_def) best_surv_def = defH;
                        if (defH == 0) surv_pass_cnt++;
                    }
                }
            }
            return tuple<bool, int64_t, int64_t, int64_t, int, int, int64_t>{
                is_caseA, best_qk_cov, best_qk_def, best_surv_def, surv_pass_cnt, qk_pass_cnt, wV
            };
        };

        auto cur = eval_cograph(out, w);
        auto score = [&](const auto& t) -> double {
            auto [isA, bcov, bdef, sdef, spass, qpass, wV] = t;
            if (sdef > 0 && sdef < (int64_t)1e14) return 1000.0 + (double)sdef;
            if (sdef >= (int64_t)1e14) return 2000.0;
            if (isA) {
                return 500.0 - 500.0 * (double)bcov / max<int64_t>(1, wV) - 10.0 * spass;
            }
            return -20.0 * spass - 5.0 * qpass;
        };
        double cur_sc = score(cur);

        int steps = 400;
        for (int step = 0; step < steps; ++step) {
            uint32_t nout[16];
            int64_t nw[16];
            memcpy(nout, out, sizeof(out));
            memcpy(nw, w, sizeof(w));
            if (rng() % 2 == 0) {
                int u = rng() % n, v = rng() % n;
                if (u == v || !(uadj[u] & (1u << v))) continue;
                int act = rng() % (allow_digons ? 3 : 2);
                if (act == 0) { nout[u] |= (1u << v); nout[v] &= ~(1u << u); }
                else if (act == 1) { nout[v] |= (1u << u); nout[u] &= ~(1u << v); }
                else { nout[u] |= (1u << v); nout[v] |= (1u << u); }
            } else {
                int u = rng() % n;
                nw[u] = max<int64_t>(1, (nw[u] * (40 + (int64_t)(rng() % 180))) / 100 + (int64_t)(rng() % 21) - 10);
            }
            auto ns = eval_cograph(nout, nw);
            auto [isA, bcov, bdef, sdef, spass, qpass, wV] = ns;
            total_tested++;
            if (isA) {
                caseA_tested++;
                double rat = (double)bcov / (double)wV;
                if (rat < min_caseA_best_ratio) min_caseA_best_ratio = rat;
            } else {
                caseB_tested++;
            }
            if (2 * bcov < wV) {
                plain_wlqk_fails++;
                cout << "PLAIN WLQK FAIL! n=" << n << " bcov=" << bcov << " wV=" << wV << "\n";
            }
            if (qpass == 0) {
                wh_wlqk_fails++;
                cout << "WH-WLQK FAIL! n=" << n << "\n";
            }
            if (spass == 0) {
                surv_union_part_whis_hqk_fails++;
                if (surv_union_part_whis_hqk_fails <= 3) {
                    cout << "=== SURVIVOR U_i(WH-IS(D_i) cap Q(H)) FAIL! n=" << n
                         << " isA=" << isA << " sdef=" << sdef << " qpass=" << qpass << " wV=" << wV << " ===\n";
                    cout << "parts:";
                    for (uint32_t pm : part_mask) cout << " " << pm;
                    cout << "\nw = [";
                    for (int i = 0; i < n; ++i) cout << nw[i] << (i + 1 < n ? "," : "");
                    cout << "]\nout = [";
                    for (int i = 0; i < n; ++i) cout << nout[i] << (i + 1 < n ? "," : "");
                    cout << "]\n";
                }
            }
            double nsc = score(ns);
            double T = 10.0 * (1.0 - (double)step / steps) + 0.5;
            if (nsc >= cur_sc || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((nsc - cur_sc) / T)) {
                memcpy(out, nout, sizeof(out));
                memcpy(w, nw, sizeof(w));
                cur = ns;
                cur_sc = nsc;
            }
        }
    }

    cout << "\n=== TARGET 1 COGRAPH SA SUMMARY ===\n";
    cout << "total_tested  = " << total_tested << " (Case A=" << caseA_tested << ", Case B=" << caseB_tested << ")\n";
    cout << "plain_wlqk_fails = " << plain_wlqk_fails << "\n";
    cout << "wh_wlqk_fails    = " << wh_wlqk_fails << "\n";
    cout << "surv_union_part_whis_hqk_fails = " << surv_union_part_whis_hqk_fails << "\n";
    cout << "min_caseA_best_ratio = " << min_caseA_best_ratio << "\n";
    return 0;
}
