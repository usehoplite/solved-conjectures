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

void enum_qks_rec(const Digraph& D, int idx, uint64_t cur, uint64_t blocked, vector<uint64_t>& out_qks, int limit = 2000) {
    if ((int)out_qks.size() >= limit) return;
    if (idx == D.n) {
        uint64_t n1 = nplus(D, cur);
        uint64_t n2 = nplus(D, n1);
        uint64_t all = (1ULL << D.n) - 1ULL;
        if (((cur | n1 | n2) & all) == all) out_qks.push_back(cur);
        return;
    }
    enum_qks_rec(D, idx + 1, cur, blocked, out_qks, limit);
    if (!((blocked >> idx) & 1ULL)) {
        enum_qks_rec(D, idx + 1, cur | (1ULL << idx), blocked | D.out[idx] | D.in[idx] | (1ULL << idx), out_qks, limit);
    }
}

struct Stats {
    int num_qks;
    int disj_cover_pairs;
    int max_disj_cov;
    int max_single_cov;
};

Stats eval_fast(const Digraph& D) {
    vector<uint64_t> qks;
    qks.reserve(512);
    enum_qks_rec(D, 0, 0, 0, qks, 2000);
    int m = qks.size();
    vector<uint64_t> cov(m);
    int max_s = 0;
    for (int i = 0; i < m; ++i) {
        cov[i] = qks[i] | nplus(D, qks[i]);
        max_s = max(max_s, (int)__builtin_popcountll(cov[i]));
    }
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
    return {m, pairs, best_cov, max_s};
}

// High-pressure SA specifically targeting disj_cover_pairs == 0 on 2-acyclic & 2-bipartite
// using BOTH dense (tournament-like) and medium initializations, n = 9..15
void run_sharp_sa(int type, int digons, vector<int> ns, int restarts, int steps) {
    mt19937_64 rng(7777 + type * 131 + digons * 29);
    long long evals = 0;
    int min_pairs = 1e9;
    bool found = false;

    for (int n : ns) {
        if (found) break;
        for (int r = 0; r < restarts && !found; ++r) {
            int n1 = n / 2;
            int a1a = n1 / 2, a2a = (n - n1) / 2;
            auto valid_arc = [&](int u, int v) -> bool {
                if (u == v) return false;
                bool u1 = (u < n1), v1 = (v < n1);
                if (u1 != v1) return true;
                if (type == 0) return u < v;
                if (u1) return (u < a1a) != (v < a1a);
                return (u < n1 + a2a) != (v < n1 + a2a);
            };
            Digraph D(n);
            bool init_ok = false;
            int p_init = (r % 2 == 0) ? 75 : 45; // half dense (few QKs!), half medium
            for (int tries = 0; tries < 200 && !init_ok; ++tries) {
                D = Digraph(n);
                for (int u = 0; u < n; ++u) {
                    for (int v = u + 1; v < n; ++v) {
                        bool uv = valid_arc(u, v), vu = valid_arc(v, u);
                        if (digons) {
                            if (uv && (int)(rng() % 100) < p_init) D.add_arc(u, v);
                            if (vu && (int)(rng() % 100) < p_init) D.add_arc(v, u);
                        } else {
                            if (uv && vu) {
                                int x = rng() % 100;
                                if (x < p_init / 2) D.add_arc(u, v);
                                else if (x < p_init) D.add_arc(v, u);
                            } else if (uv && (int)(rng() % 100) < p_init) D.add_arc(u, v);
                            else if (vu && (int)(rng() % 100) < p_init) D.add_arc(v, u);
                        }
                    }
                }
                init_ok = true;
                for (int u = 0; u < n; ++u) if (D.in[u] == 0) { init_ok = false; break; }
            }
            if (!init_ok) continue;

            auto cur = eval_fast(D);
            evals++;
            auto score_of = [&](const Stats& s) -> double {
                return (s.max_disj_cov - n) * 200.0 + s.disj_cover_pairs * 2.0 + s.max_single_cov * 1.5 + log(1.0 + s.num_qks);
            };
            double cur_sc = score_of(cur);
            min_pairs = min(min_pairs, cur.disj_cover_pairs);
            if (cur.disj_cover_pairs == 0) found = true;

            for (int step = 0; step < steps && !found; ++step) {
                Digraph N = D;
                int u = rng() % n, v = rng() % n;
                if (u == v || !valid_arc(u, v)) continue;
                if ((N.out[u] >> v) & 1ULL) N.del_arc(u, v);
                else {
                    if (!digons && ((N.out[v] >> u) & 1ULL)) N.del_arc(v, u);
                    N.add_arc(u, v);
                }
                bool ok = true;
                for (int w = 0; w < n; ++w) if (N.in[w] == 0) { ok = false; break; }
                if (!ok) continue;
                auto ne = eval_fast(N);
                evals++;
                double nsc = score_of(ne);
                double T = 3.0 * pow(0.03, (double)step / steps);
                if (ne.disj_cover_pairs == 0 || nsc <= cur_sc || exp((cur_sc - nsc) / T) > (double)(rng() % 1000000) / 1000000.0) {
                    D = N; cur = ne; cur_sc = nsc;
                    min_pairs = min(min_pairs, cur.disj_cover_pairs);
                    if (cur.disj_cover_pairs == 0) {
                        found = true;
                        cout << "  [!!! FOUND CE !!! type=" << (type == 0 ? "2-acyc" : "2-bip")
                             << " dig=" << digons << " n=" << n << " n1=" << n1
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
    cout << "Sharp SA (type=" << (type == 0 ? "2-acyc" : "2-bip") << ", dig=" << digons
         << "): evals=" << evals << " min_pairs=" << min_pairs << " found=" << found << "\n";
}

int main() {
    run_sharp_sa(0, 0, {10, 11, 12, 13, 14, 15}, 8, 2500);
    run_sharp_sa(0, 1, {10, 11, 12, 13, 14}, 8, 2500);
    run_sharp_sa(1, 0, {10, 11, 12, 13, 14}, 8, 2500);
    run_sharp_sa(1, 1, {10, 11, 12, 13, 14}, 8, 2500);
    return 0;
}
