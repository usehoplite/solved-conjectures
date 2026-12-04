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
    bool alpha_le_2() const {
        u64 all = (1ULL << n) - 1;
        for (int u = 0; u < n; u++) {
            u64 M = all & ~(out[u] | in[u] | (1ULL << u));
            for (u64 t = M; t; t &= t - 1) {
                int v = __builtin_ctzll(t);
                if (M & ~(out[v] | in[v] | (1ULL << v))) return false;
            }
        }
        return true;
    }
    vector<u64> get_mcomp_qks_alpha2() const {
        u64 all = (1ULL << n) - 1;
        vector<u64> qks;
        for (int u = 0; u < n; u++) {
            u64 Bu = in[u] & ~N2(1ULL << u);
            u64 Mu = all & ~(out[u] | in[u] | (1ULL << u));
            if (!Mu) {
                if (!Bu) qks.push_back(1ULL << u);
                continue;
            }
            for (u64 t = Mu; t; t &= t - 1) {
                int x = __builtin_ctzll(t);
                u64 om = out[x] & Mu;
                u64 r = (1ULL << x) | om;
                for (u64 s = om; s; s &= s - 1) r |= (out[__builtin_ctzll(s)] & Mu);
                if ((r & Mu) != Mu) continue;
                if ((N2(1ULL << x) & Bu) == Bu) qks.push_back((1ULL << u) | (1ULL << x));
            }
        }
        sort(qks.begin(), qks.end());
        qks.erase(unique(qks.begin(), qks.end()), qks.end());
        return qks;
    }
    vector<u64> get_all_qks_alpha2() const {
        u64 all = (1ULL << n) - 1;
        vector<u64> qks;
        for (int u = 0; u < n; u++) {
            if (N2(1ULL << u) == all) qks.push_back(1ULL << u);
            for (int v = u + 1; v < n; v++) {
                if (((out[u] | in[u]) >> v) & 1ULL) continue;
                u64 S = (1ULL << u) | (1ULL << v);
                if (N2(S) == all) qks.push_back(S);
            }
        }
        return qks;
    }
};

double mwu_wlqk(int n, const vector<u64>& covs, int iters = 200) {
    if (covs.empty()) return 0.0;
    vector<double> w(n, 1.0 / n);
    double best_val = 1.0, eta = 0.25;
    for (int it = 0; it < iters; it++) {
        double mx = -1.0; u64 best_c = 0;
        for (u64 c : covs) {
            double s = 0.0;
            for (u64 t = c; t; t &= t - 1) s += w[__builtin_ctzll(t)];
            if (s > mx) { mx = s; best_c = c; }
        }
        if (mx < best_val) best_val = mx;
        double sum = 0.0;
        for (int i = 0; i < n; i++) {
            if ((best_c >> i) & 1ULL) w[i] *= exp(-eta);
            sum += w[i];
        }
        for (int i = 0; i < n; i++) w[i] /= sum;
        if (it % 40 == 39) eta *= 0.7;
    }
    return best_val;
}

double mwu_fsqk(int n, const vector<u64>& qks, int iters = 200) {
    if (qks.empty()) return 1.0;
    vector<double> w(n, 1.0 / n);
    double best_val = 0.0, eta = 0.25;
    for (int it = 0; it < iters; it++) {
        double mn = 2.0; u64 best_q = 0;
        for (u64 q : qks) {
            double s = 0.0;
            for (u64 t = q; t; t &= t - 1) s += w[__builtin_ctzll(t)];
            if (s < mn) { mn = s; best_q = q; }
        }
        if (mn > best_val) best_val = mn;
        double sum = 0.0;
        for (int i = 0; i < n; i++) {
            if ((best_q >> i) & 1ULL) w[i] *= exp(eta);
            sum += w[i];
        }
        for (int i = 0; i < n; i++) w[i] /= sum;
        if (it % 40 == 39) eta *= 0.7;
    }
    return best_val;
}

int main() {
    // Attack M-Completion Plain WLQK & FSQK on alpha<=2 digraphs (n = 8..16, king-free and general, ori & dig)
    // Specifically also check if M-Completion can be STRICTLY worse than full Q(D) on alpha<=2!
    mt19937_64 rng(20261204);
    for (int mode = 0; mode < 2; mode++) {
        for (int n : {10, 12, 14, 16}) {
            double best_val = (mode == 0) ? 1.0 : 0.0;
            double best_gap = 0.0;
            for (int restart = 0; restart < 50; restart++) {
                Digraph D(n);
                int half = n / 2;
                for (int i = 0; i < n; i++) {
                    for (int j = i + 1; j < n; j++) {
                        bool same = (i < half && j < half) || (i >= half && j >= half);
                        if (same || (rng() % 100) < 55) {
                            if (rng() & 1) { D.out[i] |= (1ULL << j); D.in[j] |= (1ULL << i); }
                            else { D.out[j] |= (1ULL << i); D.in[i] |= (1ULL << j); }
                        }
                    }
                }
                auto eval = [&](const Digraph& G) -> double {
                    if (!G.alpha_le_2()) return (mode == 0 ? 2.0 : -1.0);
                    // For FSQK, require source-free
                    if (mode == 1) {
                        for (int u = 0; u < n; u++) if (!G.in[u]) return -1.0;
                    }
                    auto mc = G.get_mcomp_qks_alpha2();
                    if (mc.empty()) return (mode == 0 ? -1.0 : 2.0);
                    if (mode == 0) {
                        vector<u64> covs;
                        covs.reserve(mc.size());
                        for (u64 q : mc) covs.push_back(G.N1(q));
                        return mwu_wlqk(n, covs, 100);
                    } else {
                        // For alpha<=2, any Q in mc has size 1 or 2; D-pruning checks if any singleton is a QK
                        u64 all = (1ULL << n) - 1;
                        vector<u64> dp;
                        for (u64 q : mc) {
                            if (__builtin_popcountll(q) == 1) { dp.push_back(q); continue; }
                            int u = __builtin_ctzll(q);
                            int v = __builtin_ctzll(q ^ (1ULL << u));
                            bool ku = (G.N2(1ULL << u) == all);
                            bool kv = (G.N2(1ULL << v) == all);
                            if (ku) dp.push_back(1ULL << u);
                            if (kv) dp.push_back(1ULL << v);
                            if (!ku && !kv) dp.push_back(q);
                        }
                        sort(dp.begin(), dp.end());
                        dp.erase(unique(dp.begin(), dp.end()), dp.end());
                        return mwu_fsqk(n, dp, 100);
                    }
                };
                double cur = eval(D);
                for (int step = 0; step < 600; step++) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    u64 ou = D.out[u], ov = D.out[v], iu = D.in[u], iv = D.in[v];
                    int r = rng() % 3;
                    D.out[u] &= ~(1ULL << v); D.in[v] &= ~(1ULL << u);
                    D.out[v] &= ~(1ULL << u); D.in[u] &= ~(1ULL << v);
                    if (r == 1) { D.out[u] |= (1ULL << v); D.in[v] |= (1ULL << u); }
                    else if (r == 2) { D.out[v] |= (1ULL << u); D.in[u] |= (1ULL << v); }
                    double nxt = eval(D);
                    bool better = (mode == 0) ? (nxt <= cur) : (nxt >= cur);
                    if (better || ((rng() % 100) < 3 && (mode == 0 ? nxt < 1.5 : nxt > -0.5))) {
                        cur = nxt;
                        if ((mode == 0 && cur < best_val) || (mode == 1 && cur > best_val)) {
                            best_val = cur;
                            if ((mode == 0 && cur < 0.51) || (mode == 1 && cur > 0.49)) {
                                cout << "[ALERT alpha<=2 mode=" << mode << " n=" << n << "] val=" << cur << " adj=[";
                                for (int i = 0; i < n; i++) cout << (i?",":"") << D.out[i];
                                cout << "]\n";
                            }
                        }
                    } else {
                        D.out[u] = ou; D.out[v] = ov; D.in[u] = iu; D.in[v] = iv;
                    }
                }
            }
            cout << "alpha<=2 " << (mode == 0 ? "WLQK" : "FSQK") << " n=" << n
                 << ": best=" << fixed << setprecision(4) << best_val << "\n";
        }
    }
    return 0;
}
