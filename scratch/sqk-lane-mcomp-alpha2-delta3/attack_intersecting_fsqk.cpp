#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, in;
    Digraph(int n_) : n(n_), out(n_, 0), in(n_, 0) {}
    u64 N2(u64 S) const {
        u64 r = S;
        for (u64 t = S; t; t &= t - 1) {
            int u = __builtin_ctzll(t);
            r |= out[u];
            for (u64 s = out[u]; s; s &= s - 1) r |= out[__builtin_ctzll(s)];
        }
        return r;
    }
    bool is_sf() const {
        for (int u = 0; u < n; u++) if (!in[u]) return false;
        return true;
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
    // EXACT all-V M-Completion QKs (checks ALL QKs of D[M(u)], not just minimal ones!)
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
                if (idx == k) {
                    if (covM == Mu) {
                        u64 covD = 0;
                        for (int i = 0; i < k; i++) if ((chosen >> mv[i]) & 1ULL) covD |= n2d[i];
                        if ((covD & Bu) == Bu) qks.push_back(chosen | (1ULL << u));
                    }
                    return;
                }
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
    vector<u64> get_min_dpruned(const vector<u64>& mcomp) const {
        u64 all = (1ULL << n) - 1;
        vector<u64> res;
        for (u64 Q : mcomp) {
            vector<int> vs;
            for (u64 t = Q; t; t &= t - 1) vs.push_back(__builtin_ctzll(t));
            int sz = vs.size();
            if (sz <= 1) { res.push_back(Q); continue; }
            vector<u64> good;
            int lim = 1 << sz;
            for (int mask = 1; mask < lim; mask++) {
                u64 S = 0;
                for (int i = 0; i < sz; i++) if ((mask >> i) & 1) S |= (1ULL << vs[i]);
                if (N2(S) == all) good.push_back(S);
            }
            for (u64 S : good) {
                bool minimal = true;
                for (u64 T : good) if (T != S && (T & S) == T) { minimal = false; break; }
                if (minimal) res.push_back(S);
            }
        }
        sort(res.begin(), res.end());
        res.erase(unique(res.begin(), res.end()), res.end());
        return res;
    }
};

double mwu_fsqk(int n, const vector<u64>& qks, int iters = 150) {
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
    mt19937_64 rng(88888);
    for (int alpha2_only : {1, 0}) {
        for (int allow_dig : {0, 1}) {
            for (int n : {8, 10, 12}) {
                double best_fsqk = 0.0;
                int min_disj_pairs = 1000000;
                bool found_ce = false;
                for (int restart = 0; restart < 120 && !found_ce; restart++) {
                    Digraph D(n);
                    int half = n / 2;
                    for (int i = 0; i < n; i++) {
                        for (int j = i + 1; j < n; j++) {
                            bool same = alpha2_only && ((i < half && j < half) || (i >= half && j >= half));
                            if (same || (rng() % 100) < (alpha2_only ? 55 : 45)) {
                                int r = allow_dig ? (1 + rng() % 3) : (1 + rng() % 2);
                                if (r == 1 || r == 3) { D.out[i] |= (1ULL << j); D.in[j] |= (1ULL << i); }
                                if (r == 2 || r == 3) { D.out[j] |= (1ULL << i); D.in[i] |= (1ULL << j); }
                            }
                        }
                    }
                    auto eval = [&](const Digraph& G) -> double {
                        if (!G.is_sf()) return -10.0;
                        if (alpha2_only && !G.alpha_le_2()) return -10.0;
                        auto mc = G.get_mcomp_qks();
                        if (mc.empty()) return 100.0;
                        auto dp = G.get_min_dpruned(mc);
                        int disj = 0;
                        for (size_t i = 0; i < dp.size(); i++)
                            for (size_t j = i + 1; j < dp.size(); j++)
                                if ((dp[i] & dp[j]) == 0) disj++;
                        double f = mwu_fsqk(n, dp, 120);
                        return f * 10.0 - min(disj, 50) * 0.01 - (double)dp.size() * 0.005;
                    };
                    double cur = eval(D);
                    for (int step = 0; step < 800 && !found_ce; step++) {
                        int u = rng() % n, v = rng() % n;
                        if (u == v) continue;
                        u64 ou = D.out[u], ov = D.out[v], iu = D.in[u], iv = D.in[v];
                        int r = rng() % (allow_dig ? 4 : 3);
                        D.out[u] &= ~(1ULL << v); D.in[v] &= ~(1ULL << u);
                        D.out[v] &= ~(1ULL << u); D.in[u] &= ~(1ULL << v);
                        if (r == 1 || r == 3) { D.out[u] |= (1ULL << v); D.in[v] |= (1ULL << u); }
                        if (r == 2 || r == 3) { D.out[v] |= (1ULL << u); D.in[u] |= (1ULL << v); }
                        double nxt = eval(D);
                        if (nxt >= cur || (nxt > -5.0 && nxt >= cur - 0.15 && (rng() % 100) < 5)) {
                            cur = nxt;
                            if (cur > 0.0) {
                                auto mc = D.get_mcomp_qks();
                                auto dp = D.get_min_dpruned(mc);
                                int disj = 0;
                                for (size_t i = 0; i < dp.size(); i++)
                                    for (size_t j = i + 1; j < dp.size(); j++)
                                        if ((dp[i] & dp[j]) == 0) disj++;
                                if (disj < min_disj_pairs) min_disj_pairs = disj;
                                double f = mwu_fsqk(n, dp, 200);
                                if (f > best_fsqk) best_fsqk = f;
                                if (disj == 0 || f > 0.502) {
                                    found_ce = true;
                                    cout << "[FOUND FSQK/NO-DISJ CE!!] alpha2=" << alpha2_only
                                         << " dig=" << allow_dig << " n=" << n
                                         << " |dp|=" << dp.size() << " disj=" << disj
                                         << " fsqk=" << f << "\n  adj = [";
                                    for (int i = 0; i < n; i++) cout << (i?",":"") << D.out[i];
                                    cout << "]\n";
                                }
                            }
                        } else {
                            D.out[u] = ou; D.out[v] = ov; D.in[u] = iu; D.in[v] = iv;
                        }
                    }
                }
                cout << "alpha2=" << alpha2_only << " dig=" << allow_dig << " n=" << n
                     << ": best_fsqk=" << fixed << setprecision(4) << best_fsqk
                     << " min_disj_pairs=" << min_disj_pairs << "\n";
            }
        }
    }
    return 0;
}
