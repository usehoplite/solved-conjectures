#include <bits/stdc++.h>
using namespace std;

// Deep adversarial SA trying to BREAK Existential-over-Q' Weighted CL Safe Lift
// on general digraphs (n = 6..10, oriented & digons), specifically targeting small |Q(H_v)|
// AND checking Q_CL(D) Plain WLQK >= 1/2!

struct Digraph {
    int n;
    uint32_t out[16], in[16];
    Digraph(int n_ = 0) : n(n_) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    void set_arc(int u, int v, bool val) {
        if (u == v) return;
        if (val) { out[u] |= (1u << v); in[v] |= (1u << u); }
        else { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
};

vector<uint32_t> get_qks(const Digraph& D, uint32_t mask) {
    vector<uint32_t> res;
    if (mask == 0) return res;
    int verts[16], k = 0;
    for (int i = 0; i < D.n; ++i) if ((mask >> i) & 1u) verts[k++] = i;
    uint32_t n1[16], n2[16], adj[16];
    for (int i = 0; i < k; ++i) {
        int u = verts[i];
        uint32_t o = D.out[u] & mask;
        n1[i] = o | (1u << u);
        uint32_t o2 = n1[i];
        uint32_t tmp = o;
        while (tmp) { int v = __builtin_ctz(tmp); tmp &= tmp - 1; o2 |= (D.out[v] & mask); }
        n2[i] = o2;
        adj[i] = (D.out[u] | D.in[u]) & mask;
    }
    auto dfs = [&](auto&& self, int idx, uint32_t curQ, uint32_t forbidden, uint32_t cov2) -> void {
        if (cov2 == mask) res.push_back(curQ);
        for (int i = idx; i < k; ++i) {
            int u = verts[i];
            if ((forbidden >> u) & 1u) continue;
            self(self, i + 1, curQ | (1u << u), forbidden | adj[i] | (1u << u), cov2 | n2[i]);
        }
    };
    dfs(dfs, 0, 0, 0, 0);
    return res;
}

inline int cov_w_int(const Digraph& D, uint32_t mask, uint32_t Q, const vector<int>& w) {
    uint32_t cov = Q, tmp = Q;
    while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; cov |= (D.out[u] & mask); }
    int s = 0;
    while (cov) { int u = __builtin_ctz(cov); cov &= cov - 1; s += w[u]; }
    return s;
}

// Returns {best_lift_over_all_pivots, num_good_pivots, avg_good_qks_per_H}
tuple<double, int, double> eval_exist_cl(const Digraph& D, const vector<int>& w) {
    int n = D.n, W = 0;
    for (int x : w) W += x;
    if (W == 0) return {1.0, n, 1.0};
    uint32_t full = (1u << n) - 1u;
    int good = 0;
    double best_overall = -1.0;
    int sum_qks = 0;
    for (int v = 0; v < n; ++v) {
        uint32_t H = full & ~(D.out[v] | (1u << v));
        if (H == 0) { good++; best_overall = max(best_overall, 1.0); continue; }
        int WH = 0;
        for (int i = 0; i < n; ++i) if ((H >> i) & 1u) WH += w[i];
        auto qks = get_qks(D, H);
        double best_v = -1.0;
        bool ok = false;
        int gcnt = 0;
        for (uint32_t Qp : qks) {
            if (cov_w_int(D, H, Qp, w) * 2 >= WH) {
                gcnt++;
                bool hits_v = (Qp & D.in[v]) != 0;
                uint32_t Q = hits_v ? Qp : (Qp | (1u << v));
                int cD = cov_w_int(D, full, Q, w);
                double r = (double)cD / W;
                best_v = max(best_v, r);
                if (cD * 2 >= W) ok = true;
            }
        }
        sum_qks += gcnt;
        if (ok) good++;
        best_overall = max(best_overall, best_v);
    }
    return {best_overall, good, (double)sum_qks / n};
}

int main() {
    mt19937_64 rng(2026120477ULL);
    for (int mode = 0; mode < 2; ++mode) {
        string mname = (mode == 0 ? "Oriented (dense, small |Q(H_v)|)" : "Digons (dense, small |Q(H_v)|)");
        double gmin = 1.0;
        int min_good = 100;
        int total_evals = 0;
        Digraph bestD; vector<int> bestW;
        bool broken = false;

        for (int n : {6, 7, 8, 9, 10}) {
            if (broken) break;
            int restarts = (n <= 8 ? 100 : 40);
            int steps = (n <= 8 ? 700 : 350);
            for (int r = 0; r < restarts && !broken; ++r) {
                Digraph D(n);
                // Seed near-tournaments (75-90% edge density) so |Q(H_v)| is tiny!
                for (int i = 0; i < n; ++i)
                    for (int j = i + 1; j < n; ++j) {
                        int p = rng() % 10;
                        if (mode == 0) {
                            if (p < 4) D.set_arc(i, j, true);
                            else if (p < 8) D.set_arc(j, i, true);
                        } else {
                            if (p < 4) D.set_arc(i, j, true);
                            else if (p < 8) D.set_arc(j, i, true);
                            else if (p == 8) { D.set_arc(i, j, true); D.set_arc(j, i, true); }
                        }
                    }
                vector<int> w(n);
                for (int i = 0; i < n; ++i) w[i] = (r % 3 == 0) ? (rng() % 15) : ((rng() % 2 == 0) ? (rng() % 20 + 1) : 0);
                int sw = 0; for (int x : w) sw += x; if (sw == 0) w[0] = 1;

                auto [b, g, aq] = eval_exist_cl(D, w);
                total_evals++;
                double cur = b + 0.015 * g + 0.005 * aq;
                if (b < gmin) { gmin = b; bestD = D; bestW = w; }
                min_good = min(min_good, g);
                double temp = 0.04;
                for (int s = 0; s < steps; ++s) {
                    Digraph nD = D; vector<int> nw = w;
                    if (rng() & 1) {
                        int u = rng() % n, v = rng() % n;
                        if (u != v) {
                            if (mode == 1) nD.set_arc(u, v, !nD.has_arc(u, v));
                            else {
                                int st = (nD.has_arc(u,v)?1:(nD.has_arc(v,u)?2:0));
                                int nst = (st + 1 + (rng() % 2)) % 3;
                                nD.set_arc(u, v, nst == 1); nD.set_arc(v, u, nst == 2);
                            }
                        }
                    } else {
                        int u = rng() % n;
                        nw[u] = max(0, min(50, nw[u] + (int)(rng() % 11) - 5));
                        int sw2 = 0; for (int x : nw) sw2 += x; if (sw2 == 0) nw[u] = 1;
                    }
                    auto [nb, ng, naq] = eval_exist_cl(nD, nw);
                    total_evals++;
                    double nxt = nb + 0.015 * ng + 0.005 * naq;
                    if (nxt < cur || uniform_real_distribution<double>(0,1)(rng) < exp((cur - nxt)/temp)) {
                        D = nD; w = nw; cur = nxt;
                        if (nb < gmin) { gmin = nb; bestD = D; bestW = w; }
                        min_good = min(min_good, ng);
                        if (nb < 0.5 - 1e-9) {
                            cout << "!!! COUNTEREXAMPLE FOUND in " << mname << " n=" << n << " best=" << nb << " !!!\n";
                            cout << "w=["; for(int i=0;i<n;++i) cout<<nw[i]<<(i+1<n?",":""); cout<<"]\narcs: ";
                            for(int i=0;i<n;++i) for(int j=0;j<n;++j) if(nD.has_arc(i,j)) cout<<"("<<i<<","<<j<<") ";
                            cout << "\n";
                            broken = true; break;
                        }
                    }
                    temp *= 0.995;
                }
            }
        }
        cout << mname << ": evals=" << total_evals << ", gmin=" << fixed << setprecision(6) << gmin
             << ", min_good=" << min_good << "\n";
    }
    return 0;
}
