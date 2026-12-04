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
    bool has_valid_mcomp(int u, int* n_qks_out = nullptr) const {
        u64 all = (1ULL << n) - 1;
        u64 N2u = N2(1ULL << u);
        u64 Bu = in[u] & ~N2u;
        if (!Bu) {
            if (n_qks_out) *n_qks_out = 1;
            return true;
        }
        u64 Mu = all & ~(out[u] | in[u] | (1ULL << u));
        if (!Mu) {
            if (n_qks_out) *n_qks_out = 0;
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
        int qk_cnt = 0;
        function<void(int, u64, u64, u64)> dfs = [&](int idx, u64 chosen, u64 forbidden, u64 covM) {
            if (found && !n_qks_out) return;
            if (idx == k) {
                if (covM == Mu) {
                    qk_cnt++;
                    u64 covD = 0;
                    for (int i = 0; i < k; i++) if ((chosen >> mv[i]) & 1ULL) covD |= n2d[i];
                    if ((covD & Bu) == Bu) found = true;
                }
                return;
            }
            u64 rem_cov = covM;
            for (int j = idx; j < k; j++) {
                if (!((forbidden >> mv[j]) & 1ULL)) rem_cov |= n2m[j];
            }
            if ((rem_cov & Mu) != Mu) return;

            int v = mv[idx];
            if (!((forbidden >> v) & 1ULL)) {
                dfs(idx + 1, chosen | (1ULL << v), forbidden | adjm[idx] | (1ULL << v), covM | n2m[idx]);
                if (found && !n_qks_out) return;
            }
            dfs(idx + 1, chosen, forbidden, covM);
        };
        dfs(0, 0, 0, 0);
        if (n_qks_out) *n_qks_out = qk_cnt;
        return found;
    }
};

int main() {
    vector<u64> g11_adj = {512, 461, 1081, 1200, 867, 834, 140, 1072, 204, 1352, 322};
    Digraph G11(g11_adj);
    cout << "=== Dissecting G11_gen_delta3 (n=11) ===\n";
    int min_d = 100;
    for (int u = 0; u < 11; u++) min_d = min(min_d, __builtin_popcountll(G11.in[u]));
    cout << "delta^- = " << min_d << "\n";
    for (int u = 0; u < 11; u++) {
        int din = __builtin_popcountll(G11.in[u]);
        int dout = __builtin_popcountll(G11.out[u]);
        int nq = 0;
        bool ok = G11.has_valid_mcomp(u, &nq);
        cout << "  u=" << u << " d-=" << din << " d+=" << dout
             << " |M|=" << __builtin_popcountll(((1ULL<<11)-1) & ~(G11.out[u]|G11.in[u]|(1ULL<<u)))
             << " #QK(M)=" << nq << " valid_mcomp=" << ok << "\n";
    }

    mt19937_64 rng(12345);
    for (int n : {11, 12, 13, 14}) {
        for (int k : {2, 3, 4}) {
            bool found = false;
            int best_valid = k;
            for (int restart = 0; restart < 200 && !found; restart++) {
                Digraph D(n);
                vector<int> perm(n);
                iota(perm.begin(), perm.end(), 0);
                for (int u = 0; u < n; u++) {
                    shuffle(perm.begin(), perm.end(), rng);
                    int target = (u < k) ? 3 : (4 + (rng() % max(1, min(3, n - 5))));
                    int added = 0;
                    for (int v : perm) {
                        if (v == u) continue;
                        if ((D.out[u] >> v) & 1ULL) continue;
                        D.out[v] |= (1ULL << u);
                        D.in[u] |= (1ULL << v);
                        if (++added == target) break;
                    }
                }
                auto eval = [&](const Digraph& G) -> int {
                    int pen = 0;
                    for (int u = 0; u < n; u++) {
                        int d = __builtin_popcountll(G.in[u]);
                        if (u < k && d != 3) pen += 100 * abs(d - 3);
                        if (u >= k && d < 4) pen += 100 * (4 - d);
                    }
                    if (pen > 0) return 1000 + pen;
                    int valid = 0;
                    int b_pen = 0;
                    for (int u = 0; u < k; u++) {
                        if (G.has_valid_mcomp(u)) valid++;
                        u64 Bu = G.in[u] & ~G.N2(1ULL << u);
                        if (__builtin_popcountll(Bu) < 3) b_pen += (3 - __builtin_popcountll(Bu));
                    }
                    return valid * 10 + b_pen;
                };
                int cur = eval(D);
                for (int step = 0; step < 3000 && !found; step++) {
                    int u = rng() % n;
                    int move_type = (u < k) ? 0 : (rng() % 3);
                    Digraph N = D;
                    if (move_type == 0) {
                        u64 inu = N.in[u];
                        if (!inu) continue;
                        vector<int> ins, outs;
                        for (int w = 0; w < n; w++) {
                            if (w == u) continue;
                            if ((inu >> w) & 1ULL) ins.push_back(w);
                            else if (!((N.out[u] >> w) & 1ULL)) outs.push_back(w);
                        }
                        if (ins.empty() || outs.empty()) continue;
                        int rem = ins[rng() % ins.size()];
                        int add = outs[rng() % outs.size()];
                        N.in[u] ^= (1ULL << rem) | (1ULL << add);
                        N.out[rem] ^= (1ULL << u);
                        N.out[add] ^= (1ULL << u);
                    } else if (move_type == 1) {
                        vector<int> cands;
                        for (int w = 0; w < n; w++) {
                            if (w != u && !((N.in[u] >> w) & 1ULL) && !((N.out[u] >> w) & 1ULL))
                                cands.push_back(w);
                        }
                        if (cands.empty()) continue;
                        int w = cands[rng() % cands.size()];
                        N.in[u] |= (1ULL << w);
                        N.out[w] |= (1ULL << u);
                    } else {
                        if (__builtin_popcountll(N.in[u]) <= 4) continue;
                        vector<int> ins;
                        for (int w = 0; w < n; w++) if ((N.in[u] >> w) & 1ULL) ins.push_back(w);
                        int rem = ins[rng() % ins.size()];
                        N.in[u] ^= (1ULL << rem);
                        N.out[rem] ^= (1ULL << u);
                    }
                    int nxt = eval(N);
                    if (nxt <= cur || (nxt <= cur + 2 && (rng() % 100) < 5)) {
                        D = N;
                        cur = nxt;
                        if (cur < 1000) {
                            int v = cur / 10;
                            if (v < best_valid) best_valid = v;
                            if (v == 0) {
                                found = true;
                                cout << "[REFUTED ANY argmin d^- at delta^-=3!] n=" << n << " k=" << k << "\n";
                                cout << "  adj = [";
                                for (int i = 0; i < n; i++) cout << (i?",":"") << D.out[i];
                                cout << "]\n";
                            }
                        }
                    }
                }
            }
            cout << "ANY-argmin-d3 n=" << n << " k=" << k << ": best_valid=" << best_valid << "/" << k << "\n";
        }
    }
    return 0;
}
