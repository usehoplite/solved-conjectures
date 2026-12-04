#include <bits/stdc++.h>
using namespace std;

// Deep SA attack on:
// (1) M-Completion for Plain WLQK (>= 1/2) on general digraphs n=6..12 (oriented & digons)
// (2) M-Completion U CL1 for Full FSQK (<= 1/2) on source-free general digraphs n=6..12 (oriented & digons)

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
    vector<uint32_t> m_comp_qks() const {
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
                if (cov == all && seen.insert(q).second) res.push_back(q);
            }
        }
        return res;
    }
    vector<uint32_t> cl1_qks() const {
        uint32_t all = (1u << n) - 1;
        unordered_set<uint32_t> seen;
        vector<uint32_t> res;
        for (int u = 0; u < n; u++) {
            uint32_t sub = all & ~(out[u] | (1u << u));
            for (uint32_t qp : all_qks_sub(sub)) {
                uint32_t q = qp;
                if ((in[u] & qp) == 0) q |= (1u << u);
                if (seen.insert(q).second) res.push_back(q);
            }
        }
        return res;
    }
};

int main() {
    mt19937_64 rng(314159);
    // Attack 1: M-Completion for Plain WLQK on n=6..12 (including sparse/bipartite/high-alpha)
    int wlqk_ce = 0;
    double min_wlqk = 1.0;
    for (int trial = 0; trial < 200; trial++) {
        int n = 6 + (trial % 7); // 6..12
        bool digons = (trial % 2 == 1);
        Digraph D; D.init(n);
        int density = 3 + (trial % 4); // vary sparsity
        for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
            int r = rng() % density;
            if (r == 0) D.add_arc(i, j);
            else if (r == 1) D.add_arc(j, i);
            else if (r == 2 && digons) { D.add_arc(i, j); D.add_arc(j, i); }
        }
        vector<double> w(n);
        double sw = 0;
        for (int i = 0; i < n; i++) { w[i] = (rng() % 100) + 1; sw += w[i]; }
        for (int i = 0; i < n; i++) w[i] /= sw;

        auto eval_w = [&](const Digraph& G, const vector<double>& ww) {
            auto fam = G.m_comp_qks();
            double best = 0;
            for (uint32_t q : fam) {
                uint32_t cov = 0, m = q;
                while (m) { int u = __builtin_ctz(m); m &= m - 1; cov |= G.out[u] | (1u << u); }
                double wc = 0;
                while (cov) { wc += ww[__builtin_ctz(cov)]; cov &= cov - 1; }
                best = max(best, wc);
            }
            return best;
        };
        double cur = eval_w(D, w);
        for (int step = 0; step < 300; step++) {
            double temp = 0.06 * pow(0.001, (double)step / 300.0);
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
            }
            double nxt = eval_w(D2, w2);
            if (nxt < cur || ((double)rng() / rng.max()) < exp((cur - nxt) / temp)) {
                D = D2; w = w2; cur = nxt;
            }
            if (cur < 0.5 - 1e-9) {
                if (wlqk_ce < 2) {
                    cout << "M-COMP WLQK CE! n=" << n << " digons=" << digons << " val=" << cur << " |mqks|=" << D.m_comp_qks().size() << "\n";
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
    cout << "Deep SA M-Comp Plain WLQK (n=6..12, 200x300=60k): ce=" << wlqk_ce << " min=" << min_wlqk << "\n";

    // Attack 2: M-Completion U CL1 for Full FSQK on source-free n=6..12
    int fsqk_ce = 0;
    double max_fsqk = 0.0;
    for (int trial = 0; trial < 200; trial++) {
        int n = 6 + (trial % 7);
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
        vector<double> w(n);
        double sw = 0;
        for (int i = 0; i < n; i++) { w[i] = (rng() % 100) + 1; sw += w[i]; }
        for (int i = 0; i < n; i++) w[i] /= sw;

        auto eval_f = [&](const Digraph& G, const vector<double>& ww) {
            auto fam = G.m_comp_qks();
            auto cl = G.cl1_qks();
            fam.insert(fam.end(), cl.begin(), cl.end());
            double best = 2.0;
            for (uint32_t q : fam) {
                double wq = 0; uint32_t m = q;
                while (m) { wq += ww[__builtin_ctz(m)]; m &= m - 1; }
                best = min(best, wq);
            }
            return best;
        };
        double cur = eval_f(D, w);
        for (int step = 0; step < 300; step++) {
            double temp = 0.06 * pow(0.001, (double)step / 300.0);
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
            double nxt = eval_f(D2, w2);
            if (nxt > cur || ((double)rng() / rng.max()) < exp((nxt - cur) / temp)) {
                D = D2; w = w2; cur = nxt;
            }
            if (cur > 0.5 + 1e-9) {
                if (fsqk_ce < 2) {
                    cout << "M-COMP U CL1 FSQK CE! n=" << n << " digons=" << digons << " val=" << cur << "\n";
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
    cout << "Deep SA M-Comp U CL1 Full FSQK (n=6..12, 200x300=60k): ce=" << fsqk_ce << " max=" << max_fsqk << "\n";
    return 0;
}
