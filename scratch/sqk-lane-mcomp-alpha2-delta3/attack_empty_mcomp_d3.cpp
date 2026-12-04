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
    bool is_sc() const {
        u64 all = (1ULL << n) - 1;
        // BFS from 0 in out and in
        auto reach = [&](const vector<u64>& g) {
            u64 vis = 1ULL, q = 1ULL;
            while (q) {
                int u = __builtin_ctzll(q);
                q &= q - 1;
                u64 nxt = g[u] & ~vis;
                vis |= nxt;
                q |= nxt;
            }
            return vis == all;
        };
        return reach(out) && reach(in);
    }
    bool has_valid_mcomp(int u, int* n_valid = nullptr, int* n_total = nullptr) const {
        u64 all = (1ULL << n) - 1;
        u64 N2u = N2(1ULL << u);
        u64 Bu = in[u] & ~N2u;
        if (!Bu) {
            if (n_valid) *n_valid = 1;
            if (n_total) *n_total = 1;
            return true;
        }
        u64 Mu = all & ~(out[u] | in[u] | (1ULL << u));
        if (!Mu) {
            if (n_valid) *n_valid = 0;
            if (n_total) *n_total = 0;
            return false;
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
        bool found = false;
        int vcnt = 0, tcnt = 0;
        function<void(int, u64, u64, u64)> dfs = [&](int idx, u64 chosen, u64 forbidden, u64 covM) {
            if (found && !n_valid) return;
            if (covM == Mu) {
                tcnt++;
                u64 covD = 0;
                for (int i = 0; i < k; i++) if ((chosen >> mv[i]) & 1ULL) covD |= n2d[i];
                if ((covD & Bu) == Bu) { found = true; vcnt++; }
                return;
            }
            if (idx == k) return;
            u64 rem_cov = covM;
            for (int j = idx; j < k; j++) {
                if (!((forbidden >> mv[j]) & 1ULL)) rem_cov |= n2m[j];
            }
            if ((rem_cov & Mu) != Mu) return;

            int v = mv[idx];
            if (!((forbidden >> v) & 1ULL)) {
                dfs(idx + 1, chosen | (1ULL << v), forbidden | adjm[idx] | (1ULL << v), covM | n2m[idx]);
                if (found && !n_valid) return;
            }
            dfs(idx + 1, chosen, forbidden, covM);
        };
        dfs(0, 0, 0, 0);
        if (n_valid) *n_valid = vcnt;
        if (n_total) *n_total = tcnt;
        return found;
    }
};

int main() {
    // 1. Check SC and stats of our n=11 k=2 and n=12 k=4 witnesses
    vector<pair<string, vector<u64>>> wits = {
        {"n11_k2", {112,224,1800,163,1796,340,660,788,1096,1323,235}},
        {"n12_k4", {2304,25,3081,3104,1321,704,662,1046,736,2198,832,1376}}
    };
    for (auto& [name, adj] : wits) {
        Digraph D(adj);
        int n = D.n, valid_all = 0, valid_min = 0, min_d = 100;
        for (int u = 0; u < n; u++) min_d = min(min_d, __builtin_popcountll(D.in[u]));
        for (int u = 0; u < n; u++) {
            bool ok = D.has_valid_mcomp(u);
            if (ok) valid_all++;
            if (__builtin_popcountll(D.in[u]) == min_d && ok) valid_min++;
        }
        cout << name << ": n=" << n << " SC=" << D.is_sc() << " delta^-=" << min_d
             << " valid_min=" << valid_min << " valid_all=" << valid_all << "/" << n << "\n";
    }

    // 2. Push 3-in-regular (k = n) oriented & digon SA for n = 12, 14, 15, 16!
    // Also test n = 12 with k = 6, 8, 10, 12!
    mt19937_64 rng(777);
    for (int allow_dig : {0, 1}) {
        for (int n : {12, 14, 15, 16}) {
            int best_valid = n;
            vector<u64> best_adj;
            for (int restart = 0; restart < 150 && best_valid > 0; restart++) {
                Digraph D(n);
                vector<int> perm(n);
                iota(perm.begin(), perm.end(), 0);
                for (int u = 0; u < n; u++) {
                    shuffle(perm.begin(), perm.end(), rng);
                    int added = 0;
                    for (int v : perm) {
                        if (v == u) continue;
                        if (!allow_dig && ((D.out[u] >> v) & 1ULL)) continue;
                        D.out[v] |= (1ULL << u);
                        D.in[u] |= (1ULL << v);
                        if (++added == 3) break;
                    }
                }
                auto eval = [&](const Digraph& G) -> double {
                    int valid = 0;
                    double smooth = 0.0;
                    for (int u = 0; u < n; u++) {
                        u64 Bu = G.in[u] & ~G.N2(1ULL << u);
                        int bsz = __builtin_popcountll(Bu);
                        if (bsz < 3) {
                            valid++;
                            smooth += 1.0 + (3 - bsz) * 0.2;
                        } else {
                            if (G.has_valid_mcomp(u)) {
                                valid++;
                                smooth += 0.5;
                            }
                        }
                    }
                    return valid * 10.0 + smooth;
                };
                double cur = eval(D);
                int cur_v = (int)(cur / 10.0 + 1e-9);
                if (cur_v < best_valid) { best_valid = cur_v; best_adj = D.out; }

                for (int step = 0; step < 3000 && best_valid > 0; step++) {
                    int u = rng() % n;
                    // Swap one in-neighbor of u, preserving d^-(u) == 3!
                    vector<int> ins, cands;
                    for (int w = 0; w < n; w++) {
                        if (w == u) continue;
                        if ((D.in[u] >> w) & 1ULL) ins.push_back(w);
                        else if (allow_dig || !((D.out[u] >> w) & 1ULL)) cands.push_back(w);
                    }
                    if (ins.empty() || cands.empty()) continue;
                    int rem = ins[rng() % ins.size()];
                    int add = cands[rng() % cands.size()];
                    D.in[u] ^= (1ULL << rem) | (1ULL << add);
                    D.out[rem] ^= (1ULL << u);
                    D.out[add] ^= (1ULL << u);

                    double nxt = eval(D);
                    double T = 1.5 * (1.0 - (double)step / 3000.0) + 0.05;
                    if (nxt <= cur || exp((cur - nxt) / T) > (double)(rng() % 10000) / 10000.0) {
                        cur = nxt;
                        int nv = (int)(cur / 10.0 + 1e-9);
                        if (nv < best_valid) {
                            best_valid = nv;
                            best_adj = D.out;
                            if (best_valid == 0) {
                                cout << "[EMPTY M-COMPLETION FOUND!!] dig=" << allow_dig << " n=" << n << "\n";
                                cout << "  adj = [";
                                for (int i = 0; i < n; i++) cout << (i?",":"") << D.out[i];
                                cout << "]\n";
                            }
                        }
                    } else {
                        D.in[u] ^= (1ULL << rem) | (1ULL << add);
                        D.out[rem] ^= (1ULL << u);
                        D.out[add] ^= (1ULL << u);
                    }
                }
            }
            cout << "3-in-reg dig=" << allow_dig << " n=" << n << ": best_valid=" << best_valid << "/" << n << "\n";
        }
    }
    return 0;
}
