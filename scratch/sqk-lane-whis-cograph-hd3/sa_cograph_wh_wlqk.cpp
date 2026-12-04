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
            for (auto &e : g[u]) if (e.cap > 0 && level[e.to] < 0) { level[e.to] = level[u] + 1; q.push(e.to); }
        }
        return level[t] >= 0;
    }
    long long dfs(int u, int t, long long pushed) {
        if (pushed == 0 || u == t) return pushed;
        for (int &cid = ptr[u]; cid < (int)g[u].size(); ++cid) {
            auto &e = g[u][cid];
            if (e.cap > 0 && level[e.to] == level[u] + 1) {
                long long tr = dfs(e.to, t, min(pushed, e.cap));
                if (tr > 0) { e.cap -= tr; g[e.to][e.rev].cap += tr; return tr; }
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
                d.add_edge(S, u, c); need += c;
                uint32_t nbrs = adjU[u] & C;
                while (nbrs) { int v = __builtin_ctz(nbrs); nbrs &= nbrs - 1; d.add_edge(u, v, INF); }
            }
        } else if (m[u] > 0) d.add_edge(u, T, Q * m[u]);
    }
    return need == 0 || d.max_flow(S, T) == need;
}

double compute_rho(int n, const vector<uint32_t>& adjU, const vector<long long>& m, uint32_t C) {
    uint32_t U = ((1u << n) - 1u) ^ C;
    if (U == 0) return 100.0;
    const long long Q = 5000;
    long long lo = 0, hi = 25000;
    if (check_ratio(n, adjU, m, C, hi, Q)) return 5.0;
    while (lo < hi) {
        long long mid = (lo + hi + 1) / 2;
        if (check_ratio(n, adjU, m, C, mid, Q)) lo = mid;
        else hi = mid - 1;
    }
    return (double)lo / (double)Q;
}

void run_cograph_sa(const string& name, int n, const vector<uint32_t>& adjU, int steps, mt19937_64& rng) {
    vector<pair<int,int>> edges;
    for (int u = 0; u < n; ++u)
        for (int v = u + 1; v < n; ++v)
            if (adjU[u] & (1u << v)) edges.push_back({u, v});
    vector<uint32_t> all_is;
    function<void(int, uint32_t, uint32_t)> dfs_is = [&](int idx, uint32_t S, uint32_t forbid) {
        if (idx == n) { if (S != 0) all_is.push_back(S); return; }
        if (!(forbid & (1u << idx))) dfs_is(idx + 1, S | (1u << idx), forbid | adjU[idx] | (1u << idx));
        dfs_is(idx + 1, S, forbid);
    };
    dfs_is(0, 0, 0);

    vector<uint32_t> out(n, 0);
    for (auto [u, v] : edges) {
        if (rng() & 1) out[u] |= (1u << v); else out[v] |= (1u << u);
    }
    vector<long long> m(n);
    for (int u = 0; u < n; ++u) m[u] = 1 + (rng() % 500);
    uint32_t all = (1u << n) - 1u;

    auto eval = [&]() -> tuple<double, int, int, double> {
        double best_rho = -1.0, best_plain = -1.0;
        int ok_cnt = 0, pass_cnt = 0;
        long long tot_m = accumulate(m.begin(), m.end(), 0LL);
        for (uint32_t Q : all_is) {
            uint32_t cov1 = Q, tmp = Q;
            while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; cov1 |= out[u]; }
            uint32_t cov2 = cov1; tmp = cov1;
            while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; cov2 |= out[u]; }
            if (cov2 != all) continue;
            if (cov1 == all) { ok_cnt++; pass_cnt++; best_rho = 100.0; best_plain = 1.0; continue; }
            long long cm = 0;
            for (int u = 0; u < n; ++u) if (cov1 & (1u << u)) cm += m[u];
            best_plain = max(best_plain, (double)cm / (double)tot_m);
            if (check_ratio(n, adjU, m, cov1, 1, 1)) pass_cnt++;
            double r = compute_rho(n, adjU, m, cov1);
            if (r > best_rho) best_rho = r;
        }
        return {best_rho, ok_cnt, pass_cnt, best_plain};
    };

    auto [cur_rho, cur_ok, cur_pass, cur_plain] = eval();
    double best_rho = 1e9, best_plain = 1e9;
    int best_pass = 999999, non_ok = 0;
    for (int st = 0; st < steps; ++st) {
        auto out_b = out; auto m_b = m;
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
        auto [nr, nok, np, npl] = eval();
        if (nok == 0) non_ok++;
        if (np == 0) {
            cout << "!!! COGRAPH WH-WLQK COUNTEREXAMPLE in " << name << " rho*=" << nr << " plain*=" << npl << " !!!\n";
            cout << "m=["; for (int i = 0; i < n; ++i) cout << m[i] << (i+1<n?",":""); cout << "]\narcs=[";
            bool f = true;
            for (int u = 0; u < n; ++u) for (int v = 0; v < n; ++v) if (out[u] & (1u << v)) {
                if (!f) cout << ","; f = false; cout << "(" << u << "," << v << ")";
            }
            cout << "]\n";
            return;
        }
        double sc_c = cur_ok * 100.0 + cur_rho + 0.002 * cur_pass;
        double sc_n = nok * 100.0 + nr + 0.002 * np;
        double temp = 0.08 * (1.0 - (double)st / steps) + 0.002;
        if (sc_n <= sc_c || uniform_real_distribution<double>(0, 1)(rng) < exp(-(sc_n - sc_c) / temp)) {
            cur_rho = nr; cur_ok = nok; cur_pass = np; cur_plain = npl;
            if (nok == 0 && nr < best_rho) { best_rho = nr; best_pass = np; best_plain = min(best_plain, npl); }
        } else { out = out_b; m = m_b; }
    }
    cout << "[Cograph WH-WLQK SA " << name << " n=" << n << "] non_ok=" << non_ok << "/" << steps
         << " best_rho*=" << fixed << setprecision(4) << best_rho
         << " best_plain*=" << best_plain << " best_pass=" << best_pass << "\n";
}

int main() {
    mt19937_64 rng(88888);
    auto make_clique = [](vector<uint32_t>& adjU, int l, int r) {
        for (int u = l; u < r; ++u) for (int v = u + 1; v < r; ++v) { adjU[u] |= (1u << v); adjU[v] |= (1u << u); }
    };
    auto join = [](vector<uint32_t>& adjU, int l1, int r1, int l2, int r2) {
        for (int u = l1; u < r1; ++u) for (int v = l2; v < r2; ++v) { adjU[u] |= (1u << v); adjU[v] |= (1u << u); }
    };
    // 1. K5 bowtie (K3 u K1) (n=9)
    {
        vector<uint32_t> adjU(9, 0);
        make_clique(adjU, 0, 5); make_clique(adjU, 5, 8); join(adjU, 0, 5, 5, 9);
        run_cograph_sa("K5_bowtie_(K3_u_K1)", 9, adjU, 5000, rng);
    }
    // 2. K5 bowtie (K5 u K5) (n=15)
    {
        vector<uint32_t> adjU(15, 0);
        make_clique(adjU, 0, 5); make_clique(adjU, 5, 10); make_clique(adjU, 10, 15);
        join(adjU, 0, 5, 5, 15);
        run_cograph_sa("K5_bowtie_(K5_u_K5)", 15, adjU, 4000, rng);
    }
    // 3. (K3 u K3) bowtie (K3 u K3) (n=12, omega=6)
    {
        vector<uint32_t> adjU(12, 0);
        for (int b = 0; b < 4; ++b) make_clique(adjU, 3*b, 3*b+3);
        join(adjU, 0, 6, 6, 12);
        run_cograph_sa("(K3_u_K3)_bowtie_(K3_u_K3)", 12, adjU, 4000, rng);
    }
    // 4. K3 bowtie (K3 u K3 u K3) (n=12, alpha=3, omega=6)
    {
        vector<uint32_t> adjU(12, 0);
        for (int b = 0; b < 4; ++b) make_clique(adjU, 3*b, 3*b+3);
        join(adjU, 0, 3, 3, 12);
        run_cograph_sa("K3_bowtie_(3xK3)", 12, adjU, 4000, rng);
    }
    return 0;
}
