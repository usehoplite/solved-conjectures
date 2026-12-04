#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
    }
};

uint64_t nplus(const Digraph& D, uint64_t Q) {
    uint64_t res = 0;
    for (uint64_t q = Q; q; q &= q - 1) res |= D.out[__builtin_ctzll(q)];
    return res;
}

// Enumerate ALL quasi-kernels of D via fast branch-and-bound on independent sets
void enum_qks_rec(const Digraph& D, int idx, uint64_t cur, uint64_t blocked, vector<uint64_t>& out_qks) {
    if (idx == D.n) {
        uint64_t n1 = nplus(D, cur);
        uint64_t n2 = nplus(D, n1);
        uint64_t all = (1ULL << D.n) - 1ULL;
        if (((cur | n1 | n2) & all) == all) out_qks.push_back(cur);
        return;
    }
    // Option 1: skip idx
    enum_qks_rec(D, idx + 1, cur, blocked, out_qks);
    // Option 2: include idx if not blocked
    if (!((blocked >> idx) & 1ULL)) {
        enum_qks_rec(D, idx + 1, cur | (1ULL << idx), blocked | D.out[idx] | D.in[idx] | (1ULL << idx), out_qks);
    }
}

struct Eval2OKP {
    int num_qks;
    int disj_cover_pairs;
    int max_disj_cov; // max |N+[Q1] u N+[Q2]| over disjoint QKs (0 if no disjoint pair)
};

Eval2OKP eval_2okp(const Digraph& D) {
    vector<uint64_t> qks;
    qks.reserve(256);
    enum_qks_rec(D, 0, 0, 0, qks);
    int m = qks.size();
    vector<uint64_t> cov(m);
    for (int i = 0; i < m; ++i) cov[i] = qks[i] | nplus(D, qks[i]);
    uint64_t all = (1ULL << D.n) - 1ULL;
    int pairs = 0, best_cov = 0;
    for (int i = 0; i < m; ++i) {
        for (int j = i + 1; j < m; ++j) {
            if ((qks[i] & qks[j]) == 0) {
                uint64_t u = cov[i] | cov[j];
                if (u == all) pairs++;
                int c = __builtin_popcountll(u);
                if (c > best_cov) best_cov = c;
            }
        }
    }
    return {m, pairs, best_cov};
}

// SA on 2-acyclic (type=0) or 2-bipartite (type=1), oriented (digons=0) or digons (digons=1),
// sink_free=0 (allow sinks) or sink_free=1 (require sink-free)
void run_sa_2okp(int type, int digons, int sink_free, vector<int> ns, int restarts, int steps) {
    mt19937_64 rng(2026 + type * 101 + digons * 17 + sink_free * 53);
    long long evals = 0;
    int min_pairs = 1e9;
    int min_gap = 1e9; // n - max_disj_cov
    bool found_ce = false;

    for (int n : ns) {
        if (found_ce) break;
        for (int r = 0; r < restarts && !found_ce; ++r) {
            int n1 = max(2, min(n - 2, n / 2 + (int)(rng() % 3) - 1));
            // For 2-bipartite: partition A1 into (A1a, A1b) and A2 into (A2a, A2b)
            int a1a = n1 / 2;
            int a2a = (n - n1) / 2;
            auto valid_arc = [&](int u, int v) -> bool {
                if (u == v) return false;
                bool u1 = (u < n1), v1 = (v < n1);
                if (u1 != v1) return true; // cross arc always allowed
                if (type == 0) return u < v; // acyclic within A1 and A2
                else {
                    // bipartite within A1 and A2
                    if (u1) return (u < a1a) != (v < a1a);
                    else return (u < n1 + a2a) != (v < n1 + a2a);
                }
            };

            auto is_valid_graph = [&](const Digraph& G) -> bool {
                for (int u = 0; u < n; ++u) {
                    if (G.in[u] == 0) return false;
                    if (sink_free && G.out[u] == 0) return false;
                }
                return true;
            };

            Digraph D(n);
            bool init_ok = false;
            for (int tries = 0; tries < 200 && !init_ok; ++tries) {
                D = Digraph(n);
                int p = 25 + (rng() % 50);
                for (int u = 0; u < n; ++u) {
                    for (int v = u + 1; v < n; ++v) {
                        bool uv = valid_arc(u, v), vu = valid_arc(v, u);
                        if (digons) {
                            if (uv && (int)(rng() % 100) < p) D.add_arc(u, v);
                            if (vu && (int)(rng() % 100) < p) D.add_arc(v, u);
                        } else {
                            if (uv && vu) {
                                int x = rng() % 100;
                                if (x < p / 2) D.add_arc(u, v);
                                else if (x < p) D.add_arc(v, u);
                            } else if (uv && (int)(rng() % 100) < p) D.add_arc(u, v);
                            else if (vu && (int)(rng() % 100) < p) D.add_arc(v, u);
                        }
                    }
                }
                if (is_valid_graph(D)) init_ok = true;
            }
            if (!init_ok) continue;

            auto cur = eval_2okp(D);
            evals++;
            auto score_of = [&](const Eval2OKP& e) -> double {
                return (e.max_disj_cov - n) * 100.0 + log(1.0 + e.disj_cover_pairs) * 3.0 + log(1.0 + e.num_qks) * 0.5;
            };
            double cur_sc = score_of(cur);
            if (cur.disj_cover_pairs < min_pairs) min_pairs = cur.disj_cover_pairs;
            if (n - cur.max_disj_cov < min_gap) min_gap = n - cur.max_disj_cov;
            if (cur.disj_cover_pairs == 0) { found_ce = true; }

            for (int step = 0; step < steps && !found_ce; ++step) {
                Digraph N = D;
                int u = rng() % n, v = rng() % n;
                if (u == v || !valid_arc(u, v)) continue;
                bool has_uv = (N.out[u] >> v) & 1ULL;
                bool has_vu = (N.out[v] >> u) & 1ULL;
                if (has_uv) {
                    N.del_arc(u, v);
                } else {
                    if (!digons && has_vu) N.del_arc(v, u);
                    N.add_arc(u, v);
                }
                if (!is_valid_graph(N)) continue;
                auto ne = eval_2okp(N);
                evals++;
                double nsc = score_of(ne);
                double T = 1.5 * pow(0.05, (double)step / steps);
                if (ne.disj_cover_pairs == 0 || nsc <= cur_sc || exp((cur_sc - nsc) / T) > (double)(rng() % 1000000) / 1000000.0) {
                    D = N;
                    cur = ne;
                    cur_sc = nsc;
                    if (cur.disj_cover_pairs < min_pairs) min_pairs = cur.disj_cover_pairs;
                    if (cur.disj_cover_pairs == 0) {
                        found_ce = true;
                        cout << "  [!!! FOUND 2-OKP COUNTEREXAMPLE !!! type=" << type << " digons=" << digons
                             << " sf_sinkfree=" << sink_free << " n=" << n << " n1=" << n1
                             << " #QKs=" << cur.num_qks << " max_disj_cov=" << cur.max_disj_cov << "/" << n << "]\n";
                        for (int i = 0; i < n; ++i) {
                            cout << "    " << i << " -> {";
                            for (int j = 0; j < n; ++j) if ((D.out[i] >> j) & 1ULL) cout << j << ",";
                            cout << "}\n";
                        }
                    }
                }
            }
        }
    }
    cout << "2-OKP SA (type=" << (type == 0 ? "2-acyc" : "2-bip")
         << ", dig=" << digons << ", sinkfree=" << sink_free
         << "): evals=" << evals << " min_pairs=" << min_pairs << " found_ce=" << found_ce << "\n";
}

int main() {
    run_sa_2okp(0, 0, 1, {8, 9, 10, 11, 12, 13}, 10, 2500);
    run_sa_2okp(0, 1, 1, {8, 9, 10, 11, 12, 13}, 10, 2500);
    run_sa_2okp(0, 0, 0, {8, 9, 10, 11, 12}, 8, 2500);
    run_sa_2okp(1, 0, 1, {8, 9, 10, 11, 12, 13}, 10, 2500);
    run_sa_2okp(1, 1, 1, {8, 9, 10, 11, 12, 13}, 10, 2500);
    return 0;
}
