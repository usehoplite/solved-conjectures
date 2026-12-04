#include <bits/stdc++.h>
using namespace std;

// General digraph M-Completion probe (n <= 14)
// M-Completion(D): all QKs of the form {u} U Q_M where u in V(D) and Q_M in Q(D[M(u)])
// IS-M-Completion(D): all QKs of the form S U Q_M where S is an IS of size <= 2 and Q_M in Q(D[V \ N[S]])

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
    uint32_t npp_sub(int u, uint32_t sub) const {
        uint32_t o = out[u] & sub;
        uint32_t r = o | (1u << u);
        uint32_t m = o;
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            r |= (out[v] & sub);
        }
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
        // Recursive IS enumeration
        function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forb, uint32_t cov) {
            if (cov == sub) {
                // Can still add independent vertices? No, adding independent vertices to a QK can also be a QK!
                // So record cur and keep going
                res.push_back(cur);
            }
            for (int i = idx; i < k; i++) {
                int u = verts[i];
                if (forb & (1u << u)) continue;
                dfs(i + 1, cur | (1u << u), forb | adj[u] | (1u << u), cov | npp_v[i]);
            }
        };
        dfs(0, 0, 0, 0);
        return res;
    }
    vector<uint32_t> m_completion_qks() const {
        uint32_t all = (1u << n) - 1;
        uint32_t npp[20];
        for (int u = 0; u < n; u++) npp[u] = npp_sub(u, all);
        unordered_set<uint32_t> seen;
        vector<uint32_t> res;
        for (int u = 0; u < n; u++) {
            uint32_t mu = all & ~adj[u] & ~(1u << u);
            auto qms = all_qks_sub(mu);
            for (uint32_t qm : qms) {
                uint32_t q = qm | (1u << u);
                // Check if q is a QK of D
                uint32_t cov = npp[u], m = qm;
                while (m) { cov |= npp[__builtin_ctz(m)]; m &= m - 1; }
                if (cov == all && seen.insert(q).second) res.push_back(q);
            }
        }
        return res;
    }
};

// Test Plain WLQK (max w(N^+[Q])) and Full FSQK (min w(Q) on sf) for M-Completion vs ALL QKs
int main() {
    // 1. Exhaustive n=4 (all 4096 digraphs, incl. digons & sources) with uniform w and 5 random w
    mt19937_64 rng(777);
    int n4_empty = 0, n4_wlqk_fail = 0, n4_fsqk_fail = 0, n4_total_sf = 0;
    int pairs4[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    for (int code = 0; code < 4096; code++) {
        Digraph D; D.init(4);
        int tmp = code;
        for (int p = 0; p < 6; p++) {
            int s = tmp % 4; tmp /= 4;
            if (s & 1) D.add_arc(pairs4[p][0], pairs4[p][1]);
            if (s & 2) D.add_arc(pairs4[p][1], pairs4[p][0]);
        }
        auto mqks = D.m_completion_qks();
        if (mqks.empty()) n4_empty++;
        bool sf = true;
        for (int u = 0; u < 4; u++) if (D.in[u] == 0) sf = false;
        if (sf) n4_total_sf++;
        // Check 5 random weights + uniform
        for (int t = 0; t < 6; t++) {
            double w[4];
            if (t == 0) { for (int i = 0; i < 4; i++) w[i] = 0.25; }
            else {
                double s = 0;
                for (int i = 0; i < 4; i++) { w[i] = (rng() % 5 == 0) ? 0.0 : ((rng() % 100) + 1); s += w[i]; }
                if (s < 1e-9) { w[0] = 1.0; s = 1.0; }
                for (int i = 0; i < 4; i++) w[i] /= s;
            }
            double best_wlqk = 0, best_fsqk = 2.0;
            for (uint32_t q : mqks) {
                uint32_t cov = 0;
                double wq = 0;
                uint32_t m = q;
                while (m) {
                    int u = __builtin_ctz(m); m &= m - 1;
                    wq += w[u];
                    cov |= D.out[u] | (1u << u);
                }
                double wcov = 0;
                while (cov) { wcov += w[__builtin_ctz(cov)]; cov &= cov - 1; }
                best_wlqk = max(best_wlqk, wcov);
                best_fsqk = min(best_fsqk, wq);
            }
            if (best_wlqk < 0.5 - 1e-12) { n4_wlqk_fail++; break; }
            if (sf && best_fsqk > 0.5 + 1e-12) { n4_fsqk_fail++; break; }
        }
    }
    cout << "Exhaustive n=4 (all 4096 digraphs): empty=" << n4_empty
         << " wlqk_fail=" << n4_wlqk_fail << " fsqk_fail(sf=" << n4_total_sf << ")=" << n4_fsqk_fail << "\n";

    // 2. SA attack on M-Completion for Plain WLQK (n=5..10) and Full FSQK (sf, n=5..10)
    int wlqk_ce = 0, fsqk_ce = 0;
    double min_wlqk = 1.0, max_fsqk = 0.0;
    for (int trial = 0; trial < 150; trial++) {
        int n = 5 + (trial % 6); // 5..10
        bool digons = (trial % 2 == 1);
        Digraph D; D.init(n);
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

        auto eval_wlqk = [&](const Digraph& G, const vector<double>& ww) {
            auto mqks = G.m_completion_qks();
            double best = 0;
            for (uint32_t q : mqks) {
                uint32_t cov = 0, m = q;
                while (m) { int u = __builtin_ctz(m); m &= m - 1; cov |= G.out[u] | (1u << u); }
                double wc = 0;
                while (cov) { wc += ww[__builtin_ctz(cov)]; cov &= cov - 1; }
                best = max(best, wc);
            }
            return best;
        };

        double cur = eval_wlqk(D, w);
        for (int step = 0; step < 600; step++) {
            double temp = 0.05 * pow(0.001, (double)step / 600.0);
            Digraph D2 = D;
            vector<double> w2 = w;
            if (rng() % 3 == 0) {
                int u = rng() % n;
                w2[u] = (rng() % 5 == 0) ? 0.0 : max(0.0, w2[u] + ((double)(rng() % 2001) / 1000.0 - 1.0) * 0.2);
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
            }
            double nxt = eval_wlqk(D2, w2);
            if (nxt < cur || ((double)rng() / rng.max()) < exp((cur - nxt) / temp)) {
                D = D2; w = w2; cur = nxt;
            }
            if (cur < 0.5 - 1e-9) {
                if (wlqk_ce < 2) {
                    cout << "M-COMPLETION WLQK CE! n=" << n << " digons=" << digons << " val=" << cur << " |mqks|=" << D.m_completion_qks().size() << "\n";
                    for (int i = 0; i < n; i++) {
                        cout << "  " << i << " (w=" << fixed << setprecision(5) << w[i] << "):";
                        for (int j = 0; j < n; j++) if (D.out[i] & (1u << j)) cout << " " << j;
                        cout << "\n";
                    }
                }
                wlqk_ce++;
                break;
            }
        }
        min_wlqk = min(min_wlqk, cur);
    }

    // 3. SA attack on M-Completion for Full FSQK (source-free, n=5..10)
    for (int trial = 0; trial < 150; trial++) {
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

        auto is_sf = [&](const Digraph& G) {
            for (int u = 0; u < G.n; u++) if (G.in[u] == 0) return false;
            return true;
        };
        auto eval_fsqk = [&](const Digraph& G, const vector<double>& ww) {
            auto mqks = G.m_completion_qks();
            if (mqks.empty()) return 1.5;
            double best = 2.0;
            for (uint32_t q : mqks) {
                double wq = 0; uint32_t m = q;
                while (m) { wq += ww[__builtin_ctz(m)]; m &= m - 1; }
                best = min(best, wq);
            }
            return best;
        };
        double cur = eval_fsqk(D, w);
        for (int step = 0; step < 600; step++) {
            double temp = 0.05 * pow(0.001, (double)step / 600.0);
            Digraph D2 = D;
            vector<double> w2 = w;
            if (rng() % 3 == 0) {
                int u = rng() % n;
                w2[u] = (rng() % 5 == 0) ? 0.0 : max(0.0, w2[u] + ((double)(rng() % 2001) / 1000.0 - 1.0) * 0.2);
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
                if (!is_sf(D2)) continue;
            }
            double nxt = eval_fsqk(D2, w2);
            if (nxt > cur || ((double)rng() / rng.max()) < exp((nxt - cur) / temp)) {
                D = D2; w = w2; cur = nxt;
            }
            if (cur > 0.5 + 1e-9) {
                if (fsqk_ce < 2) {
                    cout << "M-COMPLETION FSQK CE! n=" << n << " digons=" << digons << " val=" << cur << " |mqks|=" << D.m_completion_qks().size() << "\n";
                    for (int i = 0; i < n; i++) {
                        cout << "  " << i << " (w=" << fixed << setprecision(5) << w[i] << "):";
                        for (int j = 0; j < n; j++) if (D.out[i] & (1u << j)) cout << " " << j;
                        cout << "\n";
                    }
                }
                fsqk_ce++;
                break;
            }
        }
        max_fsqk = max(max_fsqk, cur);
    }
    cout << "SA General M-Completion: wlqk_ce=" << wlqk_ce << " min_wlqk=" << min_wlqk
         << " | fsqk_ce=" << fsqk_ce << " max_fsqk=" << max_fsqk << "\n";
    return 0;
}
