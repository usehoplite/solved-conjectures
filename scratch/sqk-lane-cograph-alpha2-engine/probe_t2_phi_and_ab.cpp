#include <algorithm>
#include <cmath>
#include <cstdint>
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

struct HallRes { int64_t def; uint32_t min_A; int64_t cov; };

HallRes check_hall(int n, const uint32_t* out, const uint32_t* uadj, const int64_t* w, uint32_t S) {
    uint32_t C = S;
    for (int i = 0; i < n; ++i) if (S & (1u << i)) C |= out[i];
    uint32_t all = (1u << n) - 1;
    uint32_t U = all & ~C;
    int64_t wC = 0, wU = 0;
    for (int i = 0; i < n; ++i) {
        if (C & (1u << i)) wC += w[i];
        else wU += w[i];
    }
    if (U == 0) return {0, 0, wC};
    int src = n, snk = n + 1;
    Dinic d(n + 2);
    const int64_t INF = (int64_t)1e13;
    for (int u = 0; u < n; ++u) {
        if (U & (1u << u)) {
            d.add_edge(src, u, w[u]);
            uint32_t nb = uadj[u] & C;
            while (nb) { int c = __builtin_ctz(nb); nb &= nb - 1; d.add_edge(u, c, INF); }
        } else d.add_edge(u, snk, w[u]);
    }
    int64_t def = wU - d.max_flow(src, snk);
    if (def <= 0) return {0, 0, wC};
    return {def, d.min_cut_reachable(src) & U, wC};
}

int main() {
    {
        int n = 8;
        uint32_t out[8] = {202, 32, 162, 6, 7, 16, 8, 50};
        int64_t w[8] = {143, 1, 357, 1, 341, 489, 2, 1};
        uint32_t uadj[8] = {0};
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                if ((out[i] & (1u << j)) || (out[j] & (1u << i))) uadj[i] |= (1u << j);
        uint32_t maxS = 136;
        auto rm = check_hall(n, out, uadj, w, maxS);
        uint32_t C = maxS | out[3] | out[7];
        uint32_t A = rm.min_A;
        uint32_t nuA = 0;
        for (int i = 0; i < n; ++i) if (A & (1u << i)) nuA |= uadj[i];
        uint32_t K = C & ~nuA;
        uint32_t R = ((1u << n) - 1) & ~(A | K);
        int64_t best_phi = -1;
        uint32_t best_phi_S = 0;
        cout << "H_{8,GBP}: A=" << A << " K=" << K << " R=" << R << "\n";
        for (int a = 0; a < n; ++a) if (A & (1u << a)) {
            for (int k = 0; k < n; ++k) if (K & (1u << k)) {
                uint32_t cA = ((1u << a) | out[a]) & A;
                uint32_t cK = ((1u << k) | out[k]) & K;
                uint32_t cR = (out[a] | out[k]) & R;
                int64_t wA = 0, wK = 0, wR = 0;
                for (int x = 0; x < n; ++x) {
                    if (cA & (1u << x)) wA += w[x];
                    if (cK & (1u << x)) wK += w[x];
                    if (cR & (1u << x)) wR += w[x];
                }
                int64_t phi = 2 * wA + 2 * wK + wR;
                auto rp = check_hall(n, out, uadj, w, (1u << a) | (1u << k));
                cout << "  pair (" << a << "," << k << "): cov=" << rp.cov << " phi=" << phi << " def=" << rp.def << "\n";
                if (phi > best_phi) { best_phi = phi; best_phi_S = (1u << a) | (1u << k); }
            }
        }
        auto rbest = check_hall(n, out, uadj, w, best_phi_S);
        cout << "H_{8,GBP} Phi-maximizer S=" << best_phi_S << " phi=" << best_phi << " def=" << rbest.def << "\n";
    }

    mt19937_64 rng(940006);
    int64_t maxcov_fails = 0, phi_fails = 0, any_AK_pair_fails = 0;
    int64_t phi_fails_when_all_s_bad = 0;
    bool printed_phi = false, printed_anyAK = false;

    for (int rep = 0; rep < 150; ++rep) {
        int n = 8 + (rep % 9);
        uint32_t all = (1u << n) - 1;
        uint32_t uadj[18] = {0}, out[18] = {0}, comp[18] = {0};
        int64_t w[18] = {0};
        vector<pair<int,int>> pairs;
        for (int i = 0; i < n; ++i) for (int j = i + 1; j < n; ++j) pairs.push_back({i, j});
        shuffle(pairs.begin(), pairs.end(), rng);
        double p = uniform_real_distribution<double>(0.3, 0.8)(rng);
        for (auto [u, v] : pairs)
            if ((comp[u] & comp[v]) == 0 && bernoulli_distribution(p)(rng)) {
                comp[u] |= (1u << v); comp[v] |= (1u << u);
            }
        for (int i = 0; i < n; ++i) uadj[i] = (all & ~comp[i]) & ~(1u << i);
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                if (uadj[i] & (1u << j)) {
                    if (rng() & 1) out[i] |= (1u << j); else out[j] |= (1u << i);
                }
        for (int i = 0; i < n; ++i) w[i] = 1 + (rng() % 200);

        auto eval = [&](const uint32_t* o, const uint32_t* ua, const int64_t* wt) {
            int64_t maxcov = -1; uint32_t maxS = 0;
            int64_t wV = 0; for (int i = 0; i < n; ++i) wV += wt[i];
            for (int i = 0; i < n; ++i) {
                uint32_t C = (1u << i) | o[i];
                int64_t c = 0; for (int x = 0; x < n; ++x) if (C & (1u << x)) c += wt[x];
                if (c > maxcov) { maxcov = c; maxS = 1u << i; }
            }
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (!(ua[i] & (1u << j))) {
                        uint32_t C = (1u << i) | (1u << j) | o[i] | o[j];
                        int64_t c = 0; for (int x = 0; x < n; ++x) if (C & (1u << x)) c += wt[x];
                        if (c > maxcov) { maxcov = c; maxS = (1u << i) | (1u << j); }
                    }
            auto rm = check_hall(n, o, ua, wt, maxS);
            if (rm.def == 0) return tuple<int64_t, int64_t, int64_t, uint32_t, int64_t>{0, 0, 0, maxS, wV};
            uint32_t C = maxS;
            for (int i = 0; i < n; ++i) if (maxS & (1u << i)) C |= o[i];
            uint32_t A = rm.min_A, nuA = 0;
            for (int i = 0; i < n; ++i) if (A & (1u << i)) nuA |= ua[i];
            uint32_t K = C & ~nuA;
            uint32_t R = all & ~(A | K);
            int64_t best_phi = -1; uint32_t best_phi_S = 0;
            int64_t min_AK_def = (int64_t)1e15;
            for (int a = 0; a < n; ++a) if (A & (1u << a)) {
                for (int k = 0; k < n; ++k) if (K & (1u << k)) {
                    uint32_t cA = ((1u << a) | o[a]) & A;
                    uint32_t cK = ((1u << k) | o[k]) & K;
                    uint32_t cR = (o[a] | o[k]) & R;
                    int64_t wA = 0, wK = 0, wR = 0;
                    for (int x = 0; x < n; ++x) {
                        if (cA & (1u << x)) wA += wt[x];
                        if (cK & (1u << x)) wK += wt[x];
                        if (cR & (1u << x)) wR += wt[x];
                    }
                    int64_t phi = 2 * wA + 2 * wK + wR;
                    if (phi > best_phi) { best_phi = phi; best_phi_S = (1u << a) | (1u << k); }
                    auto rp = check_hall(n, o, ua, wt, (1u << a) | (1u << k));
                    if (rp.def < min_AK_def) min_AK_def = rp.def;
                }
            }
            auto rphi = check_hall(n, o, ua, wt, best_phi_S);
            return tuple<int64_t, int64_t, int64_t, uint32_t, int64_t>{rm.def, rphi.def, min_AK_def, maxS, wV};
        };

        auto cur = eval(out, uadj, w);
        auto score = [&](const auto& t) -> double {
            auto [md, pd, akd, mS, wV] = t;
            double s = 0;
            if (md > 0) s += 100.0 + 100.0 * (double)md / max<int64_t>(1, wV);
            if (pd > 0) s += 300.0 + 100.0 * (double)pd / max<int64_t>(1, wV);
            if (akd > 0) s += 1000.0;
            return s;
        };
        double cur_sc = score(cur);
        for (int step = 0; step < 1000; ++step) {
            uint32_t no[18], nua[18]; int64_t nw[18];
            copy(out, out + n, no); copy(uadj, uadj + n, nua); copy(w, w + n, nw);
            int mv = rng() % 10;
            if (mv < 4) {
                int u = rng() % n, v = rng() % n;
                if (u == v || !(nua[u] & (1u << v))) continue;
                if (rng() & 1) { no[u] |= (1u << v); no[v] &= ~(1u << u); }
                else { no[v] |= (1u << u); no[u] &= ~(1u << v); }
            } else if (mv < 8) {
                int u = rng() % n;
                nw[u] = max<int64_t>(1, (nw[u] * (50 + (int64_t)(rng() % 150))) / 100 + (int64_t)(rng() % 21) - 10);
            } else {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if (nua[u] & (1u << v)) {
                    if (((all & ~nua[u]) & ~(1u << u)) & ((all & ~nua[v]) & ~(1u << v))) continue;
                    nua[u] &= ~(1u << v); nua[v] &= ~(1u << u);
                    no[u] &= ~(1u << v); no[v] &= ~(1u << u);
                } else {
                    nua[u] |= (1u << v); nua[v] |= (1u << u);
                    if (rng() & 1) no[u] |= (1u << v); else no[v] |= (1u << u);
                }
            }
            auto ns = eval(no, nua, nw);
            auto [md, pd, akd, mS, wV] = ns;
            if (md > 0) {
                maxcov_fails++;
                if (pd > 0) {
                    phi_fails++;
                    bool asb = true;
                    for (int s = 0; s < n; ++s) {
                        auto rs = check_hall(n, no, nua, nw, 1u << s);
                        if (rs.def == 0 || !(nua[s] & rs.min_A)) { asb = false; break; }
                    }
                    if (asb) phi_fails_when_all_s_bad++;
                    if (!printed_phi) {
                        printed_phi = true;
                        cout << "=== PHI_MAX FAIL! n=" << n << " md=" << md << " pd=" << pd << " akd=" << akd << " all_s_bad=" << asb << " ===\n";
                        cout << "w=["; for (int i=0;i<n;++i) cout<<nw[i]<<(i+1<n?",":""); cout<<"]\n";
                        cout << "out=["; for (int i=0;i<n;++i) cout<<no[i]<<(i+1<n?",":""); cout<<"]\n";
                    }
                }
                if (akd > 0) {
                    any_AK_pair_fails++;
                    if (!printed_anyAK) {
                        printed_anyAK = true;
                        cout << "=== ALL (a,k) in AxK FAIL! n=" << n << " md=" << md << " akd=" << akd << " ===\n";
                        cout << "w=["; for (int i=0;i<n;++i) cout<<nw[i]<<(i+1<n?",":""); cout<<"]\n";
                        cout << "out=["; for (int i=0;i<n;++i) cout<<no[i]<<(i+1<n?",":""); cout<<"]\n";
                    }
                }
            }
            double nsc = score(ns);
            double T = 12.0 * (1.0 - (double)step / 1000.0) + 0.3;
            if (nsc >= cur_sc || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((nsc - cur_sc) / T)) {
                copy(no, no + n, out); copy(nua, nua + n, uadj); copy(nw, nw + n, w); cur = ns; cur_sc = nsc;
            }
        }
    }
    cout << "\n=== PHI-MAX & AxK SA SUMMARY (150k steps, n=8..16) ===\n";
    cout << "maxcov_fails = " << maxcov_fails << "\n";
    cout << "phi_fails    = " << phi_fails << " (when all_s_bad: " << phi_fails_when_all_s_bad << ")\n";
    cout << "any_AK_pair_fails (NO pair in AxK passes!) = " << any_AK_pair_fails << "\n";
    return 0;
}
