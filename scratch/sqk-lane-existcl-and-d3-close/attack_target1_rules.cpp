#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[16], in[16];
    Digraph(int n_ = 0) : n(n_) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
    }
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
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
        while (tmp) {
            int v = __builtin_ctz(tmp); tmp &= tmp - 1;
            o2 |= (D.out[v] & mask);
        }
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

inline double cov_weight(const Digraph& D, uint32_t mask, uint32_t Q, const vector<double>& w) {
    uint32_t cov = Q, tmp = Q;
    while (tmp) {
        int u = __builtin_ctz(tmp); tmp &= tmp - 1;
        cov |= (D.out[u] & mask);
    }
    double s = 0;
    while (cov) { int u = __builtin_ctz(cov); cov &= cov - 1; s += w[u]; }
    return s;
}

// For a tournament/semicomplete D, return best lifted coverage for pivot v
double pivot_best_lift(const Digraph& D, int v, const vector<double>& w, double W) {
    uint32_t full = (1u << D.n) - 1u;
    uint32_t H = full & ~(D.out[v] | (1u << v));
    if (H == 0) return 1.0;
    double WH = 0;
    for (int i = 0; i < D.n; ++i) if ((H >> i) & 1u) WH += w[i];
    auto qks = get_qks(D, H);
    double best = -1.0;
    for (uint32_t Qp : qks) {
        if (cov_weight(D, H, Qp, w) + 1e-12 >= 0.5 * WH) {
            bool hits_v = (Qp & D.in[v]) != 0;
            uint32_t Q = hits_v ? Qp : (Qp | (1u << v));
            double cD = cov_weight(D, full, Q, w) / W;
            if (cD > best) best = cD;
        }
    }
    return best;
}

// Rule 7: B = {u : w(N+[u]) < W/2}. If B empty, pick any v. Else pick v in B maximizing w(N+[v] cap B)
// Also test Rule 7b: pick v in B that is a KING of D[B] with max w(N+[v] cap B)
// Also test Rule 8: pick v in B with MAX |N+[v] cap B| (unweighted!)
// Also test Rule 9: pick v in B with MAX w(N+[v]) (closest to 1/2 from below!)
// Also test Rule 10: pick v in V with MAX w(N+[v] cap B)
double eval_rule(const Digraph& D, const vector<double>& w, int rule_id) {
    int n = D.n;
    double W = 0; for (double x : w) W += x;
    if (W <= 1e-12) return 1.0;
    uint32_t B = 0, S = 0;
    vector<double> np(n);
    for (int v = 0; v < n; ++v) {
        np[v] = cov_weight(D, (1u << n) - 1u, 1u << v, w);
        if (np[v] + 1e-12 >= 0.5 * W) S |= (1u << v);
        else B |= (1u << v);
    }
    if (B == 0) return pivot_best_lift(D, 0, w, W);

    vector<double> key(n, -1e18);
    uint32_t pool = (rule_id == 10 ? ((1u << n) - 1u) : B);
    for (int v = 0; v < n; ++v) if ((pool >> v) & 1u) {
        if (rule_id == 7 || rule_id == 10) {
            key[v] = cov_weight(D, B, 1u << v, w);
        } else if (rule_id == 8) {
            key[v] = __builtin_popcount((D.out[v] | (1u << v)) & B);
        } else if (rule_id == 9) {
            key[v] = np[v];
        }
    }
    double bestk = -1e18;
    for (int v = 0; v < n; ++v) if ((pool >> v) & 1u) bestk = max(bestk, key[v]);
    // Worst-case over ties (or best-case over ties)
    double best_lift_among_ties = -1.0;
    for (int v = 0; v < n; ++v) if (((pool >> v) & 1u) && fabs(key[v] - bestk) <= 1e-12) {
        best_lift_among_ties = max(best_lift_among_ties, pivot_best_lift(D, v, w, W));
    }
    return best_lift_among_ties;
}

int main() {
    mt19937_64 rng(999111222ULL);
    vector<pair<int, string>> rules = {
        {7, "max_{v in B} w(N+[v] cap B)"},
        {8, "max_{v in B} |N+[v] cap B|"},
        {9, "max_{v in B} w(N+[v])"},
        {10, "max_{v in V} w(N+[v] cap B)"}
    };
    for (auto [rid, rname] : rules) {
        double gmin = 1.0;
        Digraph bestD; vector<double> bestW;
        bool broken = false;
        for (int n : {6, 7, 8, 9, 10}) {
            if (broken) break;
            for (int r = 0; r < 60 && !broken; ++r) {
                Digraph D(n);
                for (int i = 0; i < n; ++i)
                    for (int j = i + 1; j < n; ++j)
                        if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                vector<double> w(n);
                for (int i = 0; i < n; ++i) w[i] = (r % 2 == 0) ? (rng() % 10) : ((rng() % 3 == 0) ? (rng() % 10 + 1) : 0);
                double sw = 0; for (double x : w) sw += x; if (sw == 0) w[0] = 1;
                double cur = eval_rule(D, w, rid);
                if (cur < gmin) { gmin = cur; bestD = D; bestW = w; }
                double temp = 0.04;
                for (int s = 0; s < 600; ++s) {
                    Digraph nD = D; vector<double> nw = w;
                    if (rng() & 1) {
                        int u = rng() % n, v = rng() % n;
                        if (u != v) { bool h = nD.has_arc(u, v); nD.set_arc(u, v, !h); nD.set_arc(v, u, h); }
                    } else {
                        int u = rng() % n;
                        nw[u] = max(0.0, min(20.0, nw[u] + (int)(rng() % 7) - 3));
                        double sw2 = 0; for (double x : nw) sw2 += x; if (sw2 == 0) nw[u] = 1;
                    }
                    double nxt = eval_rule(nD, nw, rid);
                    if (nxt < cur || uniform_real_distribution<double>(0, 1)(rng) < exp((cur - nxt) / temp)) {
                        D = nD; w = nw; cur = nxt;
                        if (cur < gmin) {
                            gmin = cur; bestD = D; bestW = w;
                            if (gmin < 0.5 - 1e-9) { broken = true; break; }
                        }
                    }
                    temp *= 0.995;
                }
            }
        }
        cout << "Rule " << rid << " [" << rname << "]: gmin=" << fixed << setprecision(6) << gmin;
        if (broken) cout << "  BROKEN at n=" << bestD.n;
        cout << "\n";
        if (broken) {
            cout << "  w=["; for (int i=0;i<bestD.n;++i) cout<<(int)bestW[i]<<(i+1<bestD.n?",":""); cout<<"]\n";
        }
    }
    return 0;
}
