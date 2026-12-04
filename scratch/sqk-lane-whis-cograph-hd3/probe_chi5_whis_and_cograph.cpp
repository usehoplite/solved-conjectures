#include <bits/stdc++.h>
using namespace std;

struct Dinic {
    struct Edge { int to, rev; long long cap; };
    int N;
    vector<vector<Edge>> g;
    vector<int> level, ptr;
    Dinic(int n) : N(n), g(n), level(n), ptr(n) {}
    void add_edge(int u, int v, long long cap) {
        g[u].push_back({v, (int)g[v].size(), cap});
        g[v].push_back({u, (int)g[u].size() - 1, 0});
    }
    bool bfs(int s, int t) {
        fill(level.begin(), level.end(), -1);
        queue<int> q;
        level[s] = 0; q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (auto &e : g[u]) {
                if (e.cap > 0 && level[e.to] < 0) {
                    level[e.to] = level[u] + 1;
                    q.push(e.to);
                }
            }
        }
        return level[t] >= 0;
    }
    long long dfs(int u, int t, long long pushed) {
        if (pushed == 0 || u == t) return pushed;
        for (int &cid = ptr[u]; cid < (int)g[u].size(); ++cid) {
            auto &e = g[u][cid];
            if (e.cap > 0 && level[e.to] == level[u] + 1) {
                long long tr = dfs(e.to, t, min(pushed, e.cap));
                if (tr > 0) {
                    e.cap -= tr;
                    g[e.to][e.rev].cap += tr;
                    return tr;
                }
            }
        }
        return 0;
    }
    long long max_flow(int s, int t) {
        long long flow = 0;
        while (bfs(s, t)) {
            fill(ptr.begin(), ptr.end(), 0);
            while (long long pushed = dfs(s, t, (long long)4e18)) flow += pushed;
        }
        return flow;
    }
};

bool check_ratio(int n, const vector<uint32_t>& adjU, const vector<long long>& m, uint32_t C, long long P, long long Q) {
    uint32_t U = ((1u << n) - 1u) ^ C;
    if (U == 0) return true;
    int S = n, T = n + 1;
    Dinic d(n + 2);
    long long need = 0;
    const long long INF = (long long)1e15;
    for (int u = 0; u < n; ++u) {
        if (U & (1u << u)) {
            if (m[u] > 0) {
                long long c = P * m[u];
                d.add_edge(S, u, c);
                need += c;
                uint32_t nbrs = adjU[u] & C;
                while (nbrs) {
                    int v = __builtin_ctz(nbrs);
                    nbrs &= nbrs - 1;
                    d.add_edge(u, v, INF);
                }
            }
        } else {
            if (m[u] > 0) d.add_edge(u, T, Q * m[u]);
        }
    }
    return need == 0 || d.max_flow(S, T) == need;
}

double compute_rho(int n, const vector<uint32_t>& adjU, const vector<long long>& m, uint32_t C) {
    uint32_t U = ((1u << n) - 1u) ^ C;
    if (U == 0) return 100.0;
    const long long Q = 10000;
    long long lo = 0, hi = 50000;
    if (check_ratio(n, adjU, m, C, hi, Q)) return 5.0;
    while (lo < hi) {
        long long mid = (lo + hi + 1) / 2;
        if (check_ratio(n, adjU, m, C, mid, Q)) lo = mid;
        else hi = mid - 1;
    }
    return (double)lo / (double)Q;
}

struct EvalRes { double rho_star; int ok_cnt; int pass_cnt; };

EvalRes eval_whis(int n, const vector<uint32_t>& out, const vector<uint32_t>& adjU, const vector<long long>& m) {
    double best_rho = -1.0;
    int ok_cnt = 0, pass_cnt = 0;
    uint32_t all = (1u << n) - 1u;
    function<void(uint32_t, uint32_t, uint32_t, uint32_t)> bk = [&](uint32_t R, uint32_t P, uint32_t X, uint32_t cov) {
        if (P == 0 && X == 0) {
            if (cov == all) { ok_cnt++; pass_cnt++; best_rho = 100.0; return; }
            if (check_ratio(n, adjU, m, cov, 1, 1)) pass_cnt++;
            double r = compute_rho(n, adjU, m, cov);
            if (r > best_rho) best_rho = r;
            return;
        }
        uint32_t PX = P | X;
        int pivot = __builtin_ctz(PX), best_deg = -1;
        uint32_t tmp = PX;
        while (tmp) {
            int u = __builtin_ctz(tmp); tmp &= tmp - 1;
            int d = __builtin_popcount(P & ~(adjU[u] | (1u << u)));
            if (d > best_deg) { best_deg = d; pivot = u; }
        }
        uint32_t cand = P & (adjU[pivot] | (1u << pivot));
        while (cand) {
            int v = __builtin_ctz(cand); cand &= cand - 1;
            uint32_t non_nbr = all & ~(adjU[v] | (1u << v));
            bk(R | (1u << v), P & non_nbr, X & non_nbr, cov | out[v] | (1u << v));
            P &= ~(1u << v); X |= (1u << v);
        }
    };
    bk(0, all, 0, 0);
    return {best_rho, ok_cnt, pass_cnt};
}

// Part 1: chi>=5 non-2-KP Weighted-Hall-IS SA
void attack_chi5_whis(mt19937_64& rng) {
    auto run_sa = [&](const string& name, int n, vector<uint32_t> out, vector<uint32_t> adjU, int steps) {
        vector<pair<int,int>> edges;
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if (adjU[u] & (1u << v)) edges.push_back({u, v});
        vector<long long> m(n, 100);
        for (int u = 0; u < n; ++u) m[u] = 1 + (rng() % 500);
        auto cur = eval_whis(n, out, adjU, m);
        double best_rho = cur.rho_star;
        int best_pass = cur.pass_cnt, non_ok = 0;
        for (int st = 0; st < steps; ++st) {
            auto out_bak = out; auto m_bak = m;
            int mv = rng() % 3;
            if (mv == 0) {
                auto [u, v] = edges[rng() % edges.size()];
                if (out[u] & (1u << v)) { out[u] &= ~(1u << v); out[v] |= (1u << u); }
                else { out[v] &= ~(1u << u); out[u] |= (1u << v); }
            } else if (mv == 1) {
                int u = rng() % n;
                int mode = rng() % 4;
                if (mode == 0) m[u] = max(1LL, m[u] + (long long)(rng() % 41) - 20);
                else if (mode == 1) m[u] = max(1LL, (long long)(m[u] * (0.2 + (rng() % 250) / 100.0)));
                else if (mode == 2) m[u] = (rng() % 4 == 0 ? 1 : rng() % 4 == 1 ? 10 : rng() % 4 == 2 ? 100 : 10000);
                else m[u] = 1 + (rng() % 20);
                if (m[u] > 100000) m[u] = 100000;
            } else {
                int u = rng() % n, v = rng() % n;
                swap(m[u], m[v]);
            }
            auto nxt = eval_whis(n, out, adjU, m);
            if (nxt.ok_cnt == 0) non_ok++;
            if (nxt.pass_cnt == 0) {
                cout << "!!! COUNTEREXAMPLE TO Weighted-Hall-IS in " << name << " rho*=" << nxt.rho_star << " !!!\n";
                cout << "m=["; for (int i = 0; i < n; ++i) cout << m[i] << (i+1<n?",":""); cout << "]\narcs=[";
                bool f = true;
                for (int u = 0; u < n; ++u) for (int v = 0; v < n; ++v) if (out[u] & (1u << v)) {
                    if (!f) cout << ","; f = false; cout << "(" << u << "," << v << ")";
                }
                cout << "]\n";
                return;
            }
            auto sc = [](const EvalRes& e) { return e.ok_cnt * 100.0 + e.rho_star + 0.002 * e.pass_cnt; };
            double d = sc(nxt) - sc(cur);
            double temp = 0.08 * (1.0 - (double)st / steps) + 0.002;
            if (d <= 0 || uniform_real_distribution<double>(0, 1)(rng) < exp(-d / temp)) {
                cur = nxt;
                if (cur.ok_cnt == 0 && (cur.rho_star < best_rho || (cur.rho_star == best_rho && cur.pass_cnt < best_pass))) {
                    best_rho = cur.rho_star; best_pass = cur.pass_cnt;
                }
            } else { out = out_bak; m = m_bak; }
        }
        cout << "[chi>=5 WH-IS SA " << name << " n=" << n << "] non_ok=" << non_ok << "/" << steps
             << " best_rho*=" << fixed << setprecision(4) << best_rho << " best_pass=" << best_pass << "\n";
    };

    // 1. comp(C9) (n=9, alpha=2, chi=5)
    {
        int n = 9; vector<uint32_t> out(n, 0), adjU(n, 0);
        for (int i = 0; i < 9; ++i)
            for (int j = i + 1; j < 9; ++j)
                if ((j - i) != 1 && (j - i) != 8) {
                    adjU[i] |= (1u << j); adjU[j] |= (1u << i);
                    if (((j - i) % 2) == 1) out[i] |= (1u << j); else out[j] |= (1u << i);
                }
        run_sa("comp_C9(chi=5)", n, out, adjU, 5000);
    }
    // 2. Mycielski(K4) (n=9, chi=5)
    {
        int n = 9; vector<uint32_t> out(n, 0), adjU(n, 0);
        auto add = [&](int u, int v) { adjU[u] |= (1u << v); adjU[v] |= (1u << u); if (rng() & 1) out[u] |= (1u << v); else out[v] |= (1u << u); };
        for (int i = 0; i < 4; ++i) for (int j = i + 1; j < 4; ++j) add(i, j);
        for (int i = 0; i < 4; ++i) {
            for (int j = 0; j < 4; ++j) if (i != j) add(4 + i, j);
            add(4 + i, 8);
        }
        run_sa("Mycielski_K4(chi=5)", n, out, adjU, 5000);
    }
    // 3. Paley7 + 2 sparse bridge vertices + K5 (n=14, chi=7)
    {
        int n = 14; vector<uint32_t> out(n, 0), adjU(n, 0);
        auto add = [&](int u, int v) { out[u] |= (1u << v); adjU[u] |= (1u << v); adjU[v] |= (1u << u); };
        for (int i = 0; i < 7; ++i) for (int d : {1, 2, 4}) add(i, (i + d) % 7);
        for (int i = 0; i < 5; ++i) for (int d : {1, 2}) add(7 + i, 7 + (i + d) % 5);
        add(0, 12); add(12, 7); add(1, 13); add(13, 8); add(12, 13);
        run_sa("P7_bridge2_T5(chi=7)", n, out, adjU, 4000);
    }
    // 4. Two T5s joined by a 3-cycle bridge (n=13, chi=5)
    {
        int n = 13; vector<uint32_t> out(n, 0), adjU(n, 0);
        auto add = [&](int u, int v) { out[u] |= (1u << v); adjU[u] |= (1u << v); adjU[v] |= (1u << u); };
        for (int i = 0; i < 5; ++i) for (int d : {1, 2}) add(i, (i + d) % 5);
        for (int i = 0; i < 5; ++i) for (int d : {1, 2}) add(5 + i, 5 + (i + d) % 5);
        add(10, 11); add(11, 12); add(12, 10);
        add(0, 10); add(1, 10); add(5, 11); add(6, 11); add(12, 2); add(12, 7);
        run_sa("T5_C3_T5(chi=5)", n, out, adjU, 4000);
    }
    // 5. Paley7 + 3 sparse pendant/hub vertices (n=10, chi=7)
    {
        int n = 10; vector<uint32_t> out(n, 0), adjU(n, 0);
        auto add = [&](int u, int v) { out[u] |= (1u << v); adjU[u] |= (1u << v); adjU[v] |= (1u << u); };
        for (int i = 0; i < 7; ++i) for (int d : {1, 2, 4}) add(i, (i + d) % 7);
        add(7, 0); add(7, 1); add(8, 2); add(8, 3); add(9, 4); add(9, 5);
        add(7, 8); add(8, 9); add(9, 7);
        run_sa("P7_plus_C3(chi=7)", n, out, adjU, 5000);
    }
}

// Part 2: Adversarial test of Max-Coverage QK on Cographs!
void test_cograph_maxcov(mt19937_64& rng) {
    // Specifically test H = H1 bowtie (G1 u G2) where H1 and G1, G2 have extreme weights!
    // Try 20,000 targeted cographs of shape (A bowtie (B u C)) and deeper cotrees!
    int tested = 0, maxcov_fail = 0, wh_fail = 0;
    for (int it = 0; it < 10000; ++it) {
        int n1 = 2 + (rng() % 3); // 2..4
        int n2a = 1 + (rng() % 3);
        int n2b = 1 + (rng() % 3);
        int n = n1 + n2a + n2b;
        vector<uint32_t> adjU(n, 0), out(n, 0);
        // Complete join between [0, n1) and [n1, n)
        for (int u = 0; u < n1; ++u)
            for (int v = n1; v < n; ++v) { adjU[u] |= (1u << v); adjU[v] |= (1u << u); }
        // Inside [0, n1): random cograph (either clique or empty or join)
        if (rng() & 1) {
            for (int u = 0; u < n1; ++u) for (int v = u + 1; v < n1; ++v) { adjU[u] |= (1u << v); adjU[v] |= (1u << u); }
        }
        // Inside [n1, n1+n2a) and [n1+n2a, n): random cliques or empty
        if (rng() & 1) {
            for (int u = n1; u < n1 + n2a; ++u) for (int v = u + 1; v < n1 + n2a; ++v) { adjU[u] |= (1u << v); adjU[v] |= (1u << u); }
        }
        if (rng() & 1) {
            for (int u = n1 + n2a; u < n; ++u) for (int v = u + 1; v < n; ++v) { adjU[u] |= (1u << v); adjU[v] |= (1u << u); }
        }
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if (adjU[u] & (1u << v)) {
                    int r = rng() % 10;
                    if (r < 4) out[u] |= (1u << v);
                    else if (r < 8) out[v] |= (1u << u);
                    else { out[u] |= (1u << v); out[v] |= (1u << u); }
                }
        static const long long W[5] = {1, 5, 50, 500, 5000};
        vector<long long> m(n);
        for (int u = 0; u < n; ++u) m[u] = W[rng() % 5];

        // Enumerate all QKs
        uint32_t all = (1u << n) - 1u;
        long long best_cov = -1;
        bool any_wh = false;
        vector<uint32_t> best_covs;
        function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t Q, uint32_t forbid, uint32_t cov1) {
            if (idx == n) {
                if (Q == 0) return;
                uint32_t cov2 = cov1, tmp = cov1;
                while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; cov2 |= out[u]; }
                if (cov2 != all) return;
                long long cm = 0;
                for (int u = 0; u < n; ++u) if (cov1 & (1u << u)) cm += m[u];
                if (check_ratio(n, adjU, m, cov1, 1, 1)) any_wh = true;
                if (cm > best_cov) { best_cov = cm; best_covs = {cov1}; }
                else if (cm == best_cov) best_covs.push_back(cov1);
                return;
            }
            if (!(forbid & (1u << idx))) dfs(idx + 1, Q | (1u << idx), forbid | adjU[idx] | (1u << idx), cov1 | out[idx] | (1u << idx));
            dfs(idx + 1, Q, forbid, cov1);
        };
        dfs(0, 0, 0, 0);
        tested++;
        if (!any_wh) wh_fail++;
        bool any_best_wh = false;
        for (uint32_t c : best_covs) if (check_ratio(n, adjU, m, c, 1, 1)) any_best_wh = true;
        if (!any_best_wh) {
            maxcov_fail++;
            if (maxcov_fail <= 3) {
                cout << "  COGRAPH MAXCOV FAIL n=" << n << " (n1=" << n1 << ",n2a=" << n2a << ",n2b=" << n2b << ") m=[";
                for (int i = 0; i < n; ++i) cout << m[i] << (i+1<n?",":"");
                cout << "] arcs=[";
                bool f = true;
                for (int u = 0; u < n; ++u) for (int v = 0; v < n; ++v) if (out[u] & (1u << v)) {
                    if (!f) cout << ","; f = false; cout << "(" << u << "," << v << ")";
                }
                cout << "]\n";
            }
        }
    }
    cout << "[Cograph H1 bowtie (G1 u G2)] tested=" << tested << " wh_fail=" << wh_fail
         << " maxcov_fail=" << maxcov_fail << "\n";
}

int main() {
    mt19937_64 rng(1234567);
    attack_chi5_whis(rng);
    test_cograph_maxcov(rng);
    return 0;
}
