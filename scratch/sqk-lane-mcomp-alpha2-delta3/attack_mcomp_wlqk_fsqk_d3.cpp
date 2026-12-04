#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, in;
    Digraph(int n_) : n(n_), out(n_, 0), in(n_, 0) {}
    Digraph(const vector<u64>& adj) : n(adj.size()), out(adj), in(adj.size(), 0) {
        for (int u = 0; u < n; u++)
            for (u64 t = out[u]; t; t &= t - 1)
                in[__builtin_ctzll(t)] |= (1ULL << u);
    }
    u64 N2(u64 S) const {
        u64 r = S;
        for (u64 t = S; t; t &= t - 1) {
            int u = __builtin_ctzll(t);
            r |= out[u];
            for (u64 s = out[u]; s; s &= s - 1) r |= out[__builtin_ctzll(s)];
        }
        return r;
    }
    u64 N1(u64 S) const {
        u64 r = S;
        for (u64 t = S; t; t &= t - 1) r |= out[__builtin_ctzll(t)];
        return r;
    }
    bool is_qk(u64 S) const {
        u64 all = (1ULL << n) - 1;
        if (N2(S) != all) return false;
        for (u64 t = S; t; t &= t - 1) {
            int u = __builtin_ctzll(t);
            if (out[u] & S) return false;
        }
        return true;
    }
    // Collect all M-Completion QKs of D
    vector<u64> get_mcomp_qks() const {
        u64 all = (1ULL << n) - 1;
        vector<u64> qks;
        for (int u = 0; u < n; u++) {
            u64 N2u = N2(1ULL << u);
            u64 Bu = in[u] & ~N2u;
            u64 Mu = all & ~(out[u] | in[u] | (1ULL << u));
            if (!Mu) {
                if (!Bu) qks.push_back(1ULL << u);
                continue;
            }
            vector<int> mv;
            for (u64 t = Mu; t; t &= t - 1) mv.push_back(__builtin_ctzll(t));
            int k = mv.size();
            vector<u64> n2m(k), n2d(k), adjm(k);
            for (int i = 0; i < k; i++) {
                int v = mv[i];
                u64 om = out[v] & Mu;
                u64 r = (1ULL << v) | om;
                for (u64 t = om; t; t &= t - 1) r |= (out[__builtin_ctzll(t)] & Mu);
                n2m[i] = r;
                n2d[i] = N2(1ULL << v);
                adjm[i] = (out[v] | in[v]) & Mu;
            }
            function<void(int, u64, u64, u64)> dfs = [&](int idx, u64 chosen, u64 forbidden, u64 covM) {
                if (covM == Mu) {
                    u64 covD = 0;
                    for (int i = 0; i < k; i++) if ((chosen >> mv[i]) & 1ULL) covD |= n2d[i];
                    if ((covD & Bu) == Bu) qks.push_back(chosen | (1ULL << u));
                    return;
                }
                if (idx == k) return;
                u64 rem = covM;
                for (int j = idx; j < k; j++) if (!((forbidden >> mv[j]) & 1ULL)) rem |= n2m[j];
                if ((rem & Mu) != Mu) return;
                int v = mv[idx];
                if (!((forbidden >> v) & 1ULL))
                    dfs(idx + 1, chosen | (1ULL << v), forbidden | adjm[idx] | (1ULL << v), covM | n2m[idx]);
                dfs(idx + 1, chosen, forbidden, covM);
            };
            dfs(0, 0, 0, 0);
        }
        sort(qks.begin(), qks.end());
        qks.erase(unique(qks.begin(), qks.end()), qks.end());
        return qks;
    }
    // All inclusion-minimal D-pruned QKs contained in any Q in mcomp
    vector<u64> get_min_dpruned(const vector<u64>& mcomp) const {
        u64 all = (1ULL << n) - 1;
        vector<u64> res;
        // For each Q in mcomp, find all minimal subsets S <= Q with N2(S) == all
        for (u64 Q : mcomp) {
            // Check if any proper subset is a QK
            vector<int> vs;
            for (u64 t = Q; t; t &= t - 1) vs.push_back(__builtin_ctzll(t));
            int sz = vs.size();
            if (sz <= 1) { res.push_back(Q); continue; }
            // BFS/DFS subsets of Q
            vector<u64> good;
            int lim = 1 << sz;
            for (int mask = 1; mask < lim; mask++) {
                u64 S = 0;
                for (int i = 0; i < sz; i++) if ((mask >> i) & 1) S |= (1ULL << vs[i]);
                if (N2(S) == all) good.push_back(S);
            }
            for (u64 S : good) {
                bool minimal = true;
                for (u64 T : good) {
                    if (T != S && (T & S) == T) { minimal = false; break; }
                }
                if (minimal) res.push_back(S);
            }
        }
        sort(res.begin(), res.end());
        res.erase(unique(res.begin(), res.end()), res.end());
        return res;
    }
};

// Fast MWU estimate for Plain WLQK = min_w max_Q w(N^+[Q])
double mwu_wlqk(int n, const vector<u64>& covs, int iters = 250) {
    if (covs.empty()) return 0.0;
    vector<double> w(n, 1.0 / n);
    double best_val = 1.0;
    double eta = 0.25;
    for (int it = 0; it < iters; it++) {
        double mx = -1.0;
        u64 best_c = 0;
        for (u64 c : covs) {
            double s = 0.0;
            for (u64 t = c; t; t &= t - 1) s += w[__builtin_ctzll(t)];
            if (s > mx) { mx = s; best_c = c; }
        }
        if (mx < best_val) best_val = mx;
        // Decrease weight on vertices in best_c
        double sum = 0.0;
        for (int i = 0; i < n; i++) {
            if ((best_c >> i) & 1ULL) w[i] *= exp(-eta);
            sum += w[i];
        }
        for (int i = 0; i < n; i++) w[i] /= sum;
        if (it % 50 == 49) eta *= 0.7;
    }
    return best_val;
}

// Fast MWU estimate for Full FSQK = max_w min_Q w(Q)
double mwu_fsqk(int n, const vector<u64>& qks, int iters = 250) {
    if (qks.empty()) return 1.0;
    vector<double> w(n, 1.0 / n);
    double best_val = 0.0;
    double eta = 0.25;
    for (int it = 0; it < iters; it++) {
        double mn = 2.0;
        u64 best_q = 0;
        for (u64 q : qks) {
            double s = 0.0;
            for (u64 t = q; t; t &= t - 1) s += w[__builtin_ctzll(t)];
            if (s < mn) { mn = s; best_q = q; }
        }
        if (mn > best_val) best_val = mn;
        // Increase weight on vertices in best_q
        double sum = 0.0;
        for (int i = 0; i < n; i++) {
            if ((best_q >> i) & 1ULL) w[i] *= exp(eta);
            sum += w[i];
        }
        for (int i = 0; i < n; i++) w[i] /= sum;
        if (it % 50 == 49) eta *= 0.7;
    }
    return best_val;
}

int main() {
    // 1. Check our delta^-=3 witnesses first
    vector<pair<string, vector<u64>>> wits = {
        {"G11_gen_delta3", {512, 461, 1081, 1200, 867, 834, 140, 1072, 204, 1352, 322}},
        {"n11_k2", {112,224,1800,163,1796,340,660,788,1096,1323,235}},
        {"n12_k4", {2304,25,3081,3104,1321,704,662,1046,736,2198,832,1376}}
    };
    for (auto& [name, adj] : wits) {
        Digraph D(adj);
        auto mc = D.get_mcomp_qks();
        auto dp = D.get_min_dpruned(mc);
        vector<u64> covs;
        for (u64 q : mc) covs.push_back(D.N1(q));
        cout << name << ": |M-Comp|=" << mc.size() << " |minD|=" << dp.size()
             << " WLQK=" << fixed << setprecision(4) << mwu_wlqk(D.n, covs, 400)
             << " FSQK=" << mwu_fsqk(D.n, dp, 400) << "\n";
    }

    // 2. Targeted SA on delta^- >= 3 digraphs (n = 11..14, ori & dig) for WLQK and FSQK!
    mt19937_64 rng(54321);
    for (int mode = 0; mode < 2; mode++) { // 0: min WLQK, 1: max FSQK
        double global_best = (mode == 0) ? 1.0 : 0.0;
        vector<u64> best_adj;
        int best_n = 0;
        for (int n : {11, 12, 13}) {
            for (int allow_dig : {0, 1}) {
                double loc_best = (mode == 0) ? 1.0 : 0.0;
                for (int restart = 0; restart < 40; restart++) {
                    Digraph D(n);
                    // Start with delta^- >= 3 random digraph
                    vector<int> perm(n);
                    iota(perm.begin(), perm.end(), 0);
                    for (int u = 0; u < n; u++) {
                        shuffle(perm.begin(), perm.end(), rng);
                        int target = 3 + (rng() % 3);
                        int added = 0;
                        for (int v : perm) {
                            if (v == u) continue;
                            if (!allow_dig && ((D.out[u] >> v) & 1ULL)) continue;
                            D.out[v] |= (1ULL << u);
                            D.in[u] |= (1ULL << v);
                            if (++added == target) break;
                        }
                    }
                    auto eval = [&](const Digraph& G) -> double {
                        for (int u = 0; u < n; u++) if (__builtin_popcountll(G.in[u]) < 3) return (mode == 0 ? 2.0 : -1.0);
                        auto mc = G.get_mcomp_qks();
                        if (mc.empty()) return (mode == 0 ? -1.0 : 2.0);
                        if (mode == 0) {
                            vector<u64> covs;
                            covs.reserve(mc.size());
                            for (u64 q : mc) covs.push_back(G.N1(q));
                            return mwu_wlqk(n, covs, 120);
                        } else {
                            auto dp = G.get_min_dpruned(mc);
                            return mwu_fsqk(n, dp, 120);
                        }
                    };
                    double cur = eval(D);
                    for (int step = 0; step < 500; step++) {
                        int u = rng() % n, v = rng() % n;
                        if (u == v) continue;
                        u64 ou = D.out[u], ov = D.out[v], iu = D.in[u], iv = D.in[v];
                        int r = rng() % (allow_dig ? 4 : 3);
                        D.out[u] &= ~(1ULL << v); D.in[v] &= ~(1ULL << u);
                        D.out[v] &= ~(1ULL << u); D.in[u] &= ~(1ULL << v);
                        if (r == 1 || r == 3) { D.out[u] |= (1ULL << v); D.in[v] |= (1ULL << u); }
                        if (r == 2 || r == 3) { D.out[v] |= (1ULL << u); D.in[u] |= (1ULL << v); }
                        double nxt = eval(D);
                        bool better = (mode == 0) ? (nxt <= cur) : (nxt >= cur);
                        if (better || ((rng() % 100) < 3 && (mode == 0 ? nxt < 1.5 : nxt > -0.5))) {
                            cur = nxt;
                            if ((mode == 0 && cur < loc_best) || (mode == 1 && cur > loc_best)) {
                                loc_best = cur;
                                if ((mode == 0 && cur < global_best) || (mode == 1 && cur > global_best)) {
                                    global_best = cur;
                                    best_adj = D.out;
                                    best_n = n;
                                    if ((mode == 0 && cur < 0.505) || (mode == 1 && cur > 0.495)) {
                                        cout << "[ALERT mode=" << mode << " dig=" << allow_dig << " n=" << n
                                             << "] val=" << cur << " adj=[";
                                        for (int i = 0; i < n; i++) cout << (i?",":"") << D.out[i];
                                        cout << "]\n";
                                    }
                                }
                            }
                        } else {
                            D.out[u] = ou; D.out[v] = ov; D.in[u] = iu; D.in[v] = iv;
                        }
                    }
                }
                cout << (mode == 0 ? "WLQK" : "FSQK") << " delta>=3 dig=" << allow_dig
                     << " n=" << n << ": best=" << fixed << setprecision(4) << loc_best << "\n";
            }
        }
    }
    return 0;
}
