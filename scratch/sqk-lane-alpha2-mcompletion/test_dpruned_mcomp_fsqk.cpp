#include <bits/stdc++.h>
using namespace std;

// Test D-pruned M-Completion ALONE for Full FSQK (<= 1/2) on:
// 1. Exhaustive n=4 (all 2,401 source-free digraphs, incl. digons)
// 2. SA n=5..11 (oriented & digons, source-free)
struct Digraph {
    int n;
    uint32_t out[20], in[20], adj[20];
    void init(int n_) { n = n_; for (int i = 0; i < n; i++) out[i] = in[i] = adj[i] = 0; }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v); in[v] |= (1u << u);
        adj[u] |= (1u << v); adj[v] |= (1u << u);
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
    // D-pruned M-Completion: for each u and Q_M in Q(D[M(u)]) with {u} U Q_M in Q(D),
    // include {u} U Q_M AND all subsets Q' <= {u} U Q_M that remain valid QKs of D
    // (dropping redundant vertices of {u} U Q_M already 2-dominated by the rest!)
    vector<uint32_t> dpruned_mcomp_qks() const {
        uint32_t all = (1u << n) - 1;
        uint32_t npp[20];
        for (int u = 0; u < n; u++) npp[u] = npp_sub(u, all);
        unordered_set<uint32_t> seen;
        vector<uint32_t> res;
        for (int u = 0; u < n; u++) {
            uint32_t mu = all & ~adj[u] & ~(1u << u);
            for (uint32_t qm : all_qks_sub(mu)) {
                uint32_t q = qm | (1u << u);
                uint32_t cov = npp[u], m = qm;
                while (m) { cov |= npp[__builtin_ctz(m)]; m &= m - 1; }
                if (cov != all) continue;
                // Add all valid QK subsets of q (note: |q| <= alpha(D) <= n)
                // For speed, iterate submasks of q (since |q| is small)
                vector<int> qv;
                uint32_t mq = q;
                while (mq) { qv.push_back(__builtin_ctz(mq)); mq &= mq - 1; }
                int k = qv.size();
                if (k <= 10) {
                    for (int mask = 1; mask < (1 << k); mask++) {
                        uint32_t sq = 0, scov = 0;
                        for (int i = 0; i < k; i++) if ((mask >> i) & 1) {
                            sq |= (1u << qv[i]); scov |= npp[qv[i]];
                        }
                        if (scov == all && seen.insert(sq).second) res.push_back(sq);
                    }
                } else {
                    if (seen.insert(q).second) res.push_back(q);
                }
            }
        }
        return res;
    }
};

double eval_fsqk(const vector<uint32_t>& fam, const vector<double>& w) {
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
    // 1. Exhaustive n=4 source-free (all 2,401)
    int pairs4[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    vector<vector<double>> ws = {
        {0.25,0.25,0.25,0.25}, {1,0,0,0},{0,1,0,0},{0,0,1,0},{0,0,0,1},
        {0.5,0.5,0,0},{0.5,0,0.5,0},{0.5,0,0,0.5},{0,0.5,0.5,0},{0,0.5,0,0.5},{0,0,0.5,0.5},
        {0.34,0.33,0.33,0},{0.34,0.33,0,0.33},{0.34,0,0.33,0.33},{0,0.34,0.33,0.33}
    };
    int sf4 = 0, fail4 = 0;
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
        auto fam = D.dpruned_mcomp_qks();
        bool bad = false;
        for (auto& w : ws) if (eval_fsqk(fam, w) > 0.5 + 1e-9) { bad = true; break; }
        if (bad) fail4++;
    }
    cout << "Exhaustive n=4 sf=" << sf4 << " D-pruned M-Comp FSQK fails=" << fail4 << "\n";

    // 2. SA n=5..11 (oriented & digons, source-free)
    mt19937_64 rng(8888);
    int ce = 0; double max_v = 0;
    for (int trial = 0; trial < 200; trial++) {
        int n = 5 + (trial % 7);
        bool digons = (trial % 2 == 1);
        Digraph D; D.init(n);
        for (int i = 0; i < n; i++) D.add_arc(i, (i + 1) % n);
        int density = 3 + (trial % 4);
        for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
            int r = rng() % density;
            if (r == 0) D.add_arc(i, j);
            else if (r == 1) D.add_arc(j, i);
            else if (r == 2 && digons) { D.add_arc(i, j); D.add_arc(j, i); }
        }
        vector<double> w(n); double sw = 0;
        for (int i = 0; i < n; i++) { w[i] = (rng() % 100) + 1; sw += w[i]; }
        for (int i = 0; i < n; i++) w[i] /= sw;

        double cur = eval_fsqk(D.dpruned_mcomp_qks(), w);
        for (int step = 0; step < 300; step++) {
            double temp = 0.06 * pow(0.001, (double)step / 300.0);
            Digraph D2 = D; vector<double> w2 = w;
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
            double nxt = eval_fsqk(D2.dpruned_mcomp_qks(), w2);
            if (nxt > cur || ((double)rng() / rng.max()) < exp((nxt - cur) / temp)) {
                D = D2; w = w2; cur = nxt;
            }
            if (cur > 0.5 + 1e-9) {
                if (ce < 2) {
                    cout << "D-PRUNED M-COMP FSQK CE! n=" << n << " digons=" << digons << " val=" << cur << "\n";
                    for (int i = 0; i < n; i++) {
                        cout << "  " << i << " (w=" << fixed << setprecision(5) << w[i] << "):";
                        for (int j = 0; j < n; j++) if (D.out[i] & (1u << j)) cout << " " << j;
                        cout << "\n";
                    }
                }
                ce++;
                break;
            }
        }
        max_v = max(max_v, cur);
    }
    cout << "SA D-pruned M-Comp FSQK (n=5..11, 60k evals): ce=" << ce << " max=" << max_v << "\n";
    return 0;
}
