#include <bits/stdc++.h>
using namespace std;

// Fast analysis of Delta(D_bar) <= 3, alpha(D) <= 2 digraphs (n <= 64)
struct D3Info {
    bool valid_alpha2_d3;
    int bcov_viol;
    vector<int> S_ok, T;
    vector<uint64_t> M, B;
    bool has_closed_T_scc;
};

D3Info analyze_d3(int n, const vector<uint64_t>& out) {
    uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    vector<uint64_t> inn(n, 0), M(n, 0), n2(n, 0), B(n, 0);
    for (int u = 0; u < n; u++) {
        uint64_t o = out[u];
        while (o) {
            int v = __builtin_ctzll(o);
            o &= o - 1;
            inn[v] |= (1ULL << u);
        }
    }
    for (int u = 0; u < n; u++) {
        M[u] = all & ~(out[u] | inn[u] | (1ULL << u));
        if (__builtin_popcountll(M[u]) > 3) return {false, 999, {}, {}, {}, {}, false};
    }
    for (int u = 0; u < n; u++) {
        uint64_t mu = M[u];
        while (mu) {
            int x = __builtin_ctzll(mu);
            mu &= mu - 1;
            if (M[u] & M[x]) return {false, 999, {}, {}, {}, {}, false};
        }
    }
    for (int u = 0; u < n; u++) {
        uint64_t r = (1ULL << u) | out[u];
        uint64_t o = out[u];
        while (o) {
            int y = __builtin_ctzll(o);
            o &= o - 1;
            r |= out[y];
        }
        n2[u] = r;
        B[u] = all & ~(r | M[u]);
    }
    int bcov_viol = 0;
    for (int u = 0; u < n; u++) {
        uint64_t bu = B[u];
        while (bu) {
            int b = __builtin_ctzll(bu);
            bu &= bu - 1;
            if ((M[u] & inn[b]) == 0) bcov_viol++;
        }
    }
    vector<int> S_ok, T;
    for (int u = 0; u < n; u++) {
        bool ok = false;
        if (M[u] == 0) {
            ok = (B[u] == 0);
        } else {
            vector<int> mq;
            uint64_t mu = M[u];
            while (mu) {
                int m = __builtin_ctzll(mu);
                mu &= mu - 1;
                if ((n2[u] | n2[m]) == all) mq.push_back(m);
            }
            for (int m : mq) {
                if ((M[u] & ~((1ULL << m) | out[m])) == 0) ok = true;
            }
            for (size_t i = 0; i < mq.size() && !ok; i++)
                for (size_t j = i + 1; j < mq.size() && !ok; j++)
                    if ((M[u] & ~((1ULL << mq[i]) | out[mq[i]] | (1ULL << mq[j]) | out[mq[j]])) == 0)
                        ok = true;
        }
        if (ok) S_ok.push_back(u);
        else T.push_back(u);
    }
    // Check if every u in T can reach S_ok in the blocker digraph u -> B(u)
    uint64_t reach = 0;
    for (int s : S_ok) reach |= (1ULL << s);
    bool changed = true;
    while (changed) {
        changed = false;
        for (int u : T) {
            if (!((reach >> u) & 1) && (B[u] & reach)) {
                reach |= (1ULL << u);
                changed = true;
            }
        }
    }
    bool closed_T = false;
    for (int u : T) if (!((reach >> u) & 1)) closed_T = true;
    return {true, bcov_viol, S_ok, T, M, B, closed_T};
}

// Compute multi-level absorbing Markov blocker weights beta(u -> S_ok) and min w^T H w on simplex (projected gradient / Frank-Wolfe)
double min_copos_H(int n, const vector<uint64_t>& out, const D3Info& info, vector<double>& best_w) {
    if (info.has_closed_T_scc) return -999.0;
    vector<bool> inS(n, false);
    for (int s : info.S_ok) inS[s] = true;

    // Solve beta(u -> s) = avg_{b in B(u)} beta(b -> s) by power iteration
    vector<vector<double>> beta(n, vector<double>(n, 0.0));
    for (int s : info.S_ok) beta[s][s] = 1.0;
    for (int it = 0; it < 60; it++) {
        auto nxt = beta;
        for (int u : info.T) {
            int deg = __builtin_popcountll(info.B[u]);
            if (deg == 0) continue;
            fill(nxt[u].begin(), nxt[u].end(), 0.0);
            uint64_t bu = info.B[u];
            while (bu) {
                int b = __builtin_ctzll(bu);
                bu &= bu - 1;
                for (int s : info.S_ok) nxt[u][s] += beta[b][s] / deg;
            }
        }
        beta.swap(nxt);
    }

    auto Fh = [&](int v, int x) -> double {
        if (v == x || ((out[x] >> v) & 1)) return 0.5;
        if ((info.M[x] >> v) & 1) return 0.0;
        return -0.5;
    };

    vector<vector<double>> Q(n, vector<double>(n, 0.0)), H(n, vector<double>(n, 0.0));
    for (int v = 0; v < n; v++) {
        for (int u = 0; u < n; u++) {
            if (inS[u]) Q[v][u] = Fh(v, u);
            else {
                double val = 0.0;
                for (int s : info.S_ok) if (beta[u][s] > 0) val += beta[u][s] * Fh(v, s);
                Q[v][u] = val;
            }
        }
    }
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            H[i][j] = Q[i][j] + Q[j][i];

    // Check negative entries of H and run multi-start Frank-Wolfe on simplex w >= 0, sum w = 1
    double min_val = 1e9;
    best_w.assign(n, 0.0);
    // Start 1: uniform on T; Start 2: uniform on all; Starts 3..12: random sparse on T U {neg neighbors}
    mt19937 rng(12345);
    for (int st = 0; st < 15; st++) {
        vector<double> w(n, 0.0);
        if (st == 0) {
            for (int u : info.T) w[u] = 1.0 / max(1, (int)info.T.size());
        } else if (st == 1) {
            for (int i = 0; i < n; i++) w[i] = 1.0 / n;
        } else {
            double s = 0;
            for (int i = 0; i < n; i++) {
                double r = (inS[i] ? 0.3 : 1.0) * uniform_real_distribution<double>(0, 1)(rng);
                w[i] = r; s += r;
            }
            for (int i = 0; i < n; i++) w[i] /= s;
        }
        for (int it = 0; it < 80; it++) {
            vector<double> g(n, 0.0);
            for (int i = 0; i < n; i++)
                for (int j = 0; j < n; j++) g[i] += H[i][j] * w[j];
            int k = min_element(g.begin(), g.end()) - g.begin();
            // Exact line search along (1-a) w + a e_k
            double ww = 0, wk = g[k], kk = H[k][k];
            for (int i = 0; i < n; i++) ww += w[i] * g[i];
            double denom = ww - 2 * wk + kk;
            double a = (denom > 1e-15) ? max(0.0, min(1.0, (ww - wk) / denom)) : (wk < ww ? 1.0 : 0.0);
            for (int i = 0; i < n; i++) w[i] *= (1.0 - a);
            w[k] += a;
        }
        double val = 0.0;
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++) val += w[i] * H[i][j] * w[j];
        if (val < min_val) { min_val = val; best_w = w; }
    }
    return min_val;
}

// Test if we can build a W20_allT-style graph with a closed blocker 4-cycle inside T!
// Also run SA on multi-T gadgets (16..28 vertices) minimizing min_copos_H!
int main() {
    // First, test exact W20_allT from Lane 132 with multi-level beta!
    int n2 = 20;
    vector<uint64_t> out2(n2, 0);
    set<pair<int,int>> ne;
    vector<pair<int, vector<int>>> groups = {
        {0, {1,2,3}}, {18, {1,2,3}}, {4, {6,7,8}}, {11, {6,7,8}}, {5, {12,13,14}}, {17, {12,13,14}}
    };
    for (auto& [u0, ms] : groups) for (int m : ms) ne.insert({min(u0, m), max(u0, m)});
    auto add = [&](int u, int v) { out2[u] |= (1ULL << v); };
    for (auto [a,b,c] : vector<tuple<int,int,int>>{{1,2,3},{6,7,8},{12,13,14}}) { add(a,b); add(b,c); add(c,a); }
    add(4,0); add(5,0);
    add(1,4); add(4,2); add(4,3);
    add(2,5); add(5,3); add(5,1);
    for (int v : {6,7,12,13,19}) add(0,v);
    for (int v : {8,9,10,11,14,15,16,17,18}) add(v,0);
    add(9,4); add(10,4);
    add(6,9); add(9,7); add(9,8);
    add(7,10); add(10,8); add(10,6);
    add(15,5); add(16,5);
    add(12,15); add(15,13); add(15,14);
    add(13,16); add(16,14); add(16,12);
    for (int v : {11,17,18}) add(19,v);
    add(4,19); add(5,19);
    add(11,17); add(17,18); add(18,11);
    vector<pair<int, set<int>>> helpers = {{11,{6,7,8}}, {17,{12,13,14}}, {18,{1,2,3}}};
    for (auto& [h, excl] : helpers)
        for (int v = 0; v < n2; v++)
            if (v != h && !excl.count(v) && !((out2[v] >> h) & 1) && !((out2[h] >> v) & 1)) add(h, v);
    for (int b : {9,10,15,16,4,5})
        for (int v = 0; v < n2; v++)
            if (v != b && !ne.count({min(b,v), max(b,v)}) && !((out2[b] >> v) & 1) && !((out2[v] >> b) & 1)) add(b, v);
    for (int i = 0; i < n2; i++)
        for (int j = i + 1; j < n2; j++)
            if (!ne.count({i, j}) && !((out2[i] >> j) & 1) && !((out2[j] >> i) & 1)) add(i, j);

    auto info2 = analyze_d3(n2, out2);
    vector<double> bw;
    double c2 = min_copos_H(n2, out2, info2, bw);
    cout << "[W20_allT multi-level H] valid=" << info2.valid_alpha2_d3 << " bcov=" << info2.bcov_viol
         << " |T|=" << info2.T.size() << " closed_T=" << info2.has_closed_T_scc
         << " min w^T H w = " << c2 << "\n";

    // Now test SA on multi-T gadgets (k=3, 4, 5 T-vertices with C3 non-neighborhoods) to minimize min_copos_H!
    mt19937_64 rng(20261204);
    double gmin_cop = 1e9;
    int valid_evals = 0, closed_hits = 0;
    for (int kT : {3, 4, 5}) {
        // Structure: kT vertices in T (0..kT-1), each has a C3 non-neighborhood (3*kT vertices: kT..4*kT-1),
        // plus mB extra vertices (blockers/helpers)
        int mB = 2 * kT + 2;
        int n = 4 * kT + mB;
        // Fixed non-edges: u_i <-> {kT+3i, kT+3i+1, kT+3i+2}
        vector<uint64_t> ne_mask(n, 0);
        for (int i = 0; i < kT; i++) {
            for (int r = 0; r < 3; r++) {
                int m = kT + 3 * i + r;
                ne_mask[i] |= (1ULL << m);
                ne_mask[m] |= (1ULL << i);
            }
        }
        // Also allow optional extra non-edges among other vertices with deg <= 3 and no triangles in complement
        for (int restart = 0; restart < 40; restart++) {
            vector<uint64_t> out(n, 0);
            // Set 3-cycles on M(u_i)
            for (int i = 0; i < kT; i++) {
                int a = kT + 3 * i, b = a + 1, c = a + 2;
                out[a] |= (1ULL << b);
                out[b] |= (1ULL << c);
                out[c] |= (1ULL << a);
            }
            // Random orientation on all remaining pairs
            for (int i = 0; i < n; i++) {
                for (int j = i + 1; j < n; j++) {
                    if ((ne_mask[i] >> j) & 1) continue;
                    if (((out[i] >> j) & 1) || ((out[j] >> i) & 1)) continue;
                    if (rng() & 1) out[i] |= (1ULL << j);
                    else out[j] |= (1ULL << i);
                }
            }
            auto cur = analyze_d3(n, out);
            double cur_score = cur.bcov_viol * 10.0 - (double)cur.T.size() * 0.5;
            if (cur.valid_alpha2_d3 && cur.bcov_viol == 0 && cur.T.size() >= 2) {
                vector<double> w;
                double cp = min_copos_H(n, out, cur, w);
                cur_score = cp;
                valid_evals++;
                if (cur.has_closed_T_scc) closed_hits++;
                if (cp < gmin_cop) gmin_cop = cp;
            }
            for (int step = 0; step < 500; step++) {
                int u = rng() % n, v = rng() % n;
                if (u == v || ((ne_mask[u] >> v) & 1)) continue;
                // Don't break the 3-cycles inside M(u_i)
                if (u >= kT && u < 4 * kT && v >= kT && v < 4 * kT && (u - kT) / 3 == (v - kT) / 3) continue;
                auto old_out = out;
                if ((out[u] >> v) & 1) { out[u] &= ~(1ULL << v); out[v] |= (1ULL << u); }
                else { out[v] &= ~(1ULL << u); out[u] |= (1ULL << v); }
                auto nxt = analyze_d3(n, out);
                double nxt_score = nxt.bcov_viol * 10.0 - (double)nxt.T.size() * 0.5;
                if (nxt.valid_alpha2_d3 && nxt.bcov_viol == 0 && nxt.T.size() >= 2) {
                    vector<double> w;
                    double cp = min_copos_H(n, out, nxt, w);
                    nxt_score = cp;
                    valid_evals++;
                    if (nxt.has_closed_T_scc) {
                        closed_hits++;
                        cout << "!!! CLOSED T SCC FOUND at kT=" << kT << " n=" << n << " |T|=" << nxt.T.size() << "\n";
                    }
                    if (cp < gmin_cop) {
                        gmin_cop = cp;
                        if (gmin_cop < -1e-6) {
                            cout << "!!! COPOSITIVITY BROKEN at kT=" << kT << " n=" << n
                                 << " |T|=" << nxt.T.size() << " min w^T H w = " << gmin_cop << "\n";
                        }
                    }
                }
                double Temp = 0.2 * pow(0.01, step / 500.0);
                if (nxt_score <= cur_score || uniform_real_distribution<double>(0, 1)(rng) < exp((cur_score - nxt_score) / Temp)) {
                    cur_score = nxt_score;
                } else {
                    out = old_out;
                }
            }
        }
    }
    cout << "[SA Target 2] valid_evals=" << valid_evals << " closed_T_hits=" << closed_hits
         << " gmin_copos=" << gmin_cop << "\n";
    return 0;
}
