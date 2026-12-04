#include <bits/stdc++.h>
using namespace std;

// Test M-Completion, M-Completion U CL1, and IS-M-Completion (size<=2) on general digraphs
// for BOTH Plain WLQK (>= 1/2) and Full FSQK (<= 1/2, source-free)

struct Digraph {
    int n;
    uint32_t out[20], in[20], adj[20];
    void init(int n_) {
        n = n_;
        for (int i = 0; i < n; i++) out[i] = in[i] = adj[i] = 0;
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
        adj[u] |= (1u << v);
        adj[v] |= (1u << u);
    }
    bool is_sf() const {
        for (int u = 0; u < n; u++) if (in[u] == 0) return false;
        return true;
    }
    uint32_t npp_sub(int u, uint32_t sub) const {
        uint32_t o = out[u] & sub;
        uint32_t r = o | (1u << u);
        uint32_t m = o;
        while (m) { int v = __builtin_ctz(m); m &= m - 1; r |= (out[v] & sub); }
        return r;
    }
    vector<uint32_t> all_qks_sub(uint32_t sub) const {
        if (sub == 0) return {0u};
        vector<int> verts;
        uint32_t m = sub;
        while (m) { verts.push_back(__builtin_ctz(m)); m &= m - 1; }
        int k = verts.size();
        uint32_t npp_v[20];
        for (int i = 0; i < k; i++) npp_v[i] = npp_sub(verts[i], sub);
        vector<uint32_t> res;
        function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forb, uint32_t cov) {
            if (cov == sub) res.push_back(cur);
            for (int i = idx; i < k; i++) {
                int u = verts[i];
                if (forb & (1u << u)) continue;
                dfs(i + 1, cur | (1u << u), forb | adj[u] | (1u << u), cov | npp_v[i]);
            }
        };
        dfs(0, 0, 0, 0);
        return res;
    }
    vector<uint32_t> cl1_qks() const {
        uint32_t all = (1u << n) - 1;
        unordered_set<uint32_t> seen;
        vector<uint32_t> res;
        for (int u = 0; u < n; u++) {
            uint32_t sub = all & ~(out[u] | (1u << u));
            auto qps = all_qks_sub(sub);
            for (uint32_t qp : qps) {
                uint32_t q = qp;
                if ((in[u] & qp) == 0) q |= (1u << u);
                if (seen.insert(q).second) res.push_back(q);
            }
        }
        return res;
    }
    vector<uint32_t> m_comp_qks(bool allow_size2_is) const {
        uint32_t all = (1u << n) - 1;
        uint32_t npp[20];
        for (int u = 0; u < n; u++) npp[u] = npp_sub(u, all);
        unordered_set<uint32_t> seen;
        vector<uint32_t> res;
        // Size 1 seeds S = {u}
        for (int u = 0; u < n; u++) {
            uint32_t mu = all & ~adj[u] & ~(1u << u);
            for (uint32_t qm : all_qks_sub(mu)) {
                uint32_t q = qm | (1u << u);
                uint32_t cov = npp[u], m = qm;
                while (m) { cov |= npp[__builtin_ctz(m)]; m &= m - 1; }
                if (cov == all && seen.insert(q).second) res.push_back(q);
            }
        }
        if (allow_size2_is) {
            for (int u = 0; u < n; u++) {
                uint32_t mu = all & ~adj[u] & ~((1u << (u + 1)) - 1);
                while (mu) {
                    int v = __builtin_ctz(mu); mu &= mu - 1;
                    uint32_t muv = all & ~adj[u] & ~adj[v] & ~(1u << u) & ~(1u << v);
                    for (uint32_t qm : all_qks_sub(muv)) {
                        uint32_t q = qm | (1u << u) | (1u << v);
                        uint32_t cov = npp[u] | npp[v], m = qm;
                        while (m) { cov |= npp[__builtin_ctz(m)]; m &= m - 1; }
                        if (cov == all && seen.insert(q).second) res.push_back(q);
                    }
                }
            }
        }
        return res;
    }
};

double eval_wlqk_fam(const Digraph& D, const vector<uint32_t>& fam, const vector<double>& w) {
    double best = 0;
    for (uint32_t q : fam) {
        uint32_t cov = 0, m = q;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; cov |= D.out[u] | (1u << u); }
        double wc = 0;
        while (cov) { wc += w[__builtin_ctz(cov)]; cov &= cov - 1; }
        best = max(best, wc);
    }
    return best;
}

double eval_fsqk_fam(const Digraph& D, const vector<uint32_t>& fam, const vector<double>& w) {
    if (fam.empty()) return 1.5;
    double best = 2.0;
    for (uint32_t q : fam) {
        double wq = 0; uint32_t m = q;
        while (m) { wq += w[__builtin_ctz(m)]; m &= m - 1; }
        best = min(best, wq);
    }
    return best;
}

int main() {
    // 1. Check n=4 exhaustive (all 4096 digraphs) for M-Comp U CL1 and IS-M-Comp on FSQK
    int pairs4[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    int sf4 = 0, fail_mcomp_fsqk = 0, fail_mcomp_cl1_fsqk = 0, fail_ismcomp_fsqk = 0;
    int printed_n4 = 0;
    for (int code = 0; code < 4096; code++) {
        Digraph D; D.init(4);
        int tmp = code;
        for (int p = 0; p < 6; p++) {
            int s = tmp % 4; tmp /= 4;
            if (s & 1) D.add_arc(pairs4[p][0], pairs4[p][1]);
            if (s & 2) D.add_arc(pairs4[p][1], pairs4[p][0]);
        }
        if (!D.is_sf()) continue;
        sf4++;
        auto mc = D.m_comp_qks(false);
        auto cl = D.cl1_qks();
        auto ismc = D.m_comp_qks(true);
        vector<uint32_t> mc_cl = mc;
        for (uint32_t q : cl) mc_cl.push_back(q);
        // Check extreme weights (vertex-pair / uniform)
        bool f1 = false, f2 = false, f3 = false;
        // Exact check: is there w in Delta(V) with w(Q) > 1/2 for all Q in fam?
        // For n=4, check if there is a vertex in ALL Qs (then w(v)=1 gives 1 > 1/2), or pair hitting all Qs?
        // Just check uniform + 10 random + all single-vertex / pair indicator weights
        vector<vector<double>> ws = {
            {0.25,0.25,0.25,0.25}, {1,0,0,0},{0,1,0,0},{0,0,1,0},{0,0,0,1},
            {0.5,0.5,0,0},{0.5,0,0.5,0},{0.5,0,0,0.5},{0,0.5,0.5,0},{0,0.5,0,0.5},{0,0,0.5,0.5},
            {0.34,0.33,0.33,0},{0.34,0.33,0,0.33},{0.34,0,0.33,0.33},{0,0.34,0.33,0.33}
        };
        for (auto& w : ws) {
            if (eval_fsqk_fam(D, mc, w) > 0.5 + 1e-9) f1 = true;
            if (eval_fsqk_fam(D, mc_cl, w) > 0.5 + 1e-9) f2 = true;
            if (eval_fsqk_fam(D, ismc, w) > 0.5 + 1e-9) f3 = true;
        }
        if (f1) {
            fail_mcomp_fsqk++;
            if (printed_n4 < 1) {
                printed_n4++;
                cout << "n=4 M-Comp FSQK CE (code=" << code << ", |mc|=" << mc.size() << "):\n";
                for (int i = 0; i < 4; i++) {
                    cout << "  " << i << ":";
                    for (int j = 0; j < 4; j++) if (D.out[i] & (1u << j)) cout << " " << j;
                    cout << "\n";
                }
            }
        }
        if (f2) fail_mcomp_cl1_fsqk++;
        if (f3) fail_ismcomp_fsqk++;
    }
    cout << "n=4 sf=" << sf4 << " fail_mcomp_fsqk=" << fail_mcomp_fsqk
         << " fail_mcomp_cl1_fsqk=" << fail_mcomp_cl1_fsqk
         << " fail_ismcomp_fsqk=" << fail_ismcomp_fsqk << "\n";

    // 2. SA attack on M-Comp U CL1 for FSQK (n=5..10) and M-Comp for Plain WLQK (n=5..10, deeper)
    mt19937_64 rng(555);
    int wlqk_ce = 0, fsqk_mc_cl_ce = 0;
    double min_wlqk = 1.0, max_fsqk_mc_cl = 0.0;
    for (int trial = 0; trial < 120; trial++) {
        int n = 5 + (trial % 6);
        bool digons = (trial % 2 == 1);
        Digraph D; D.init(n);
        for (int i = 0; i < n; i++) D.add_arc(i, (i + 1) % n);
        for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
            int r = rng() % (digons ? 5 : 4);
            if (r == 1) D.add_arc(i, j);
            else if (r == 2) D.add_arc(j, i);
            else if (r == 3 && digons) { D.add_arc(i, j); D.add_arc(j, i); }
        }
        vector<double> w(n);
        double sw = 0;
        for (int i = 0; i < n; i++) { w[i] = (rng() % 100) + 1; sw += w[i]; }
        for (int i = 0; i < n; i++) w[i] /= sw;

        auto eval_both_fsqk = [&](const Digraph& G, const vector<double>& ww) {
            auto fam = G.m_comp_qks(false);
            auto cl = G.cl1_qks();
            fam.insert(fam.end(), cl.begin(), cl.end());
            return eval_fsqk_fam(G, fam, ww);
        };
        double cur = eval_both_fsqk(D, w);
        for (int step = 0; step < 400; step++) {
            double temp = 0.05 * pow(0.001, (double)step / 400.0);
            Digraph D2 = D;
            vector<double> w2 = w;
            if (rng() % 3 == 0) {
                int u = rng() % n;
                w2[u] = (rng() % 5 == 0) ? 0.0 : max(0.0, w2[u] + ((double)(rng() % 2001) / 1000.0 - 1.0) * 0.25);
                double s = 0; for (double x : w2) s += x;
                if (s < 1e-9) continue;
                for (double& x : w2) x /= s;
            } else {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                int state = rng() % (digons ? 4 : 3);
                D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
                D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
                D2.adj[u] &= ~(1u << v); D2.adj[v] &= ~(1u << u);
                if (state == 1) D2.add_arc(u, v);
                else if (state == 2) D2.add_arc(v, u);
                else if (state == 3) { D2.add_arc(u, v); D2.add_arc(v, u); }
                if (!D2.is_sf()) continue;
            }
            double nxt = eval_both_fsqk(D2, w2);
            if (nxt > cur || ((double)rng() / rng.max()) < exp((nxt - cur) / temp)) {
                D = D2; w = w2; cur = nxt;
            }
            if (cur > 0.5 + 1e-9) {
                if (fsqk_mc_cl_ce < 2) {
                    cout << "M-COMP U CL1 FSQK CE! n=" << n << " digons=" << digons << " val=" << cur << "\n";
                    for (int i = 0; i < n; i++) {
                        cout << "  " << i << " (w=" << fixed << setprecision(5) << w[i] << "):";
                        for (int j = 0; j < n; j++) if (D.out[i] & (1u << j)) cout << " " << j;
                        cout << "\n";
                    }
                }
                fsqk_mc_cl_ce++;
                break;
            }
        }
        max_fsqk_mc_cl = max(max_fsqk_mc_cl, cur);
    }
    cout << "SA M-Comp U CL1 FSQK: ce=" << fsqk_mc_cl_ce << "/120 max=" << max_fsqk_mc_cl << "\n";
    return 0;
}
