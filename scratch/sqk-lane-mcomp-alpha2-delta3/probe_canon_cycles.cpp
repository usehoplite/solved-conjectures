#include <bits/stdc++.h>
using namespace std;

using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, in;
    Digraph(int n_) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    struct U0Result {
        bool u1_in_B0 = false;
        bool any_king_fails = false;
        bool any_maxdeg_king_fails = false;
        bool all_maxdeg_kings_fail = false;
        bool all_kings_fail = false;
        int n_kings = 0, n_maxdeg = 0, n_kings_fail = 0, n_maxdeg_fail = 0;
    };
    U0Result check_u0(int u0 = 0, int u1 = 1) const {
        U0Result res;
        u64 all = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
        u64 N2_u0 = (1ULL << u0) | out[u0];
        for (u64 t = out[u0]; t; t &= t - 1) N2_u0 |= out[__builtin_ctzll(t)];
        u64 B0 = in[u0] & ~N2_u0;
        if (!((B0 >> u1) & 1ULL)) return res;
        res.u1_in_B0 = true;

        u64 M0 = all & ~(out[u0] | in[u0] | (1ULL << u0));
        if (!M0) return res;
        int max_d = -1;
        vector<int> verts, degs;
        for (u64 t = M0; t; t &= t - 1) {
            int v = __builtin_ctzll(t);
            verts.push_back(v);
            int d = __builtin_popcountll(out[v] & M0);
            degs.push_back(d);
            if (d > max_d) max_d = d;
        }
        for (size_t i = 0; i < verts.size(); i++) {
            int v = verts[i];
            u64 N2_v_M = (1ULL << v) | (out[v] & M0);
            for (u64 t = out[v] & M0; t; t &= t - 1) N2_v_M |= (out[__builtin_ctzll(t)] & M0);
            if ((N2_v_M & M0) != M0) continue;
            res.n_kings++;
            bool is_max = (degs[i] == max_d);
            if (is_max) res.n_maxdeg++;

            u64 N2_v = (1ULL << v) | out[v];
            for (u64 t = out[v]; t; t &= t - 1) N2_v |= out[__builtin_ctzll(t)];
            bool fails_u1 = !((N2_v >> u1) & 1ULL);
            if (fails_u1) {
                res.n_kings_fail++;
                res.any_king_fails = true;
                if (is_max) {
                    res.n_maxdeg_fail++;
                    res.any_maxdeg_king_fails = true;
                }
            }
        }
        if (res.n_kings > 0 && res.n_kings_fail == res.n_kings) res.all_kings_fail = true;
        if (res.n_maxdeg > 0 && res.n_maxdeg_fail == res.n_maxdeg) res.all_maxdeg_kings_fail = true;
        return res;
    }
};

Digraph build_z4(int m, const vector<int>& intra, const vector<int>& inter) {
    Digraph D(4 * m);
    for (int i = 0; i < 4; i++) D.add_arc(i, (i + 3) % 4);
    int idx = 0;
    for (int r = 1; r < m; r++) {
        int r1 = intra[idx++];
        int r2 = intra[idx++];
        for (int i = 0; i < 4; i++) {
            int u = 4 * r + i, v1 = 4 * r + (i + 1) % 4, v2 = 4 * r + (i + 2) % 4;
            if (r1 == 1 || r1 == 3) D.add_arc(u, v1);
            if (r1 == 2 || r1 == 3) D.add_arc(v1, u);
            if (r2 == 1) { D.add_arc(u, v2); D.add_arc(v2, u); }
        }
    }
    int eidx = 0;
    for (int r = 0; r < m; r++) {
        for (int s = r + 1; s < m; s++) {
            for (int d = 0; d < 4; d++) {
                int rel = inter[eidx++];
                for (int i = 0; i < 4; i++) {
                    int u = 4 * r + i, v = 4 * s + (i + d) % 4;
                    if (rel == 1 || rel == 3) D.add_arc(u, v);
                    if (rel == 2 || rel == 3) D.add_arc(v, u);
                }
            }
        }
    }
    return D;
}

int main() {
    mt19937_64 rng(42);
    for (int allow_digons : {0, 1}) {
        int max_rel = allow_digons ? 4 : 3;
        for (int m : {3, 4, 5}) {
            int n_intra = 2 * (m - 1);
            int n_inter = 4 * (m * (m - 1) / 2);
            int found_any_king = 0, found_maxdeg = 0, found_all_maxdeg = 0, found_all_kings = 0;
            bool printed_max = false, printed_all_max = false, printed_all_k = false;

            for (int restart = 0; restart < 300; restart++) {
                vector<int> intra(n_intra), inter(n_inter);
                for (int i = 0; i < n_intra; i++) {
                    if (i % 2 == 0) intra[i] = rng() % max_rel;
                    else intra[i] = allow_digons ? (rng() % 2) : 0;
                }
                for (int i = 0; i < n_inter; i++) inter[i] = rng() % max_rel;

                auto eval = [&](const vector<int>& ia, const vector<int>& ie) -> int {
                    Digraph D = build_z4(m, ia, ie);
                    int bad_triples = 0;
                    u64 all = (1ULL << D.n) - 1;
                    for (int u = 0; u < D.n; u++) {
                        u64 M = all & ~(D.out[u] | D.in[u] | (1ULL << u));
                        for (u64 t = M; t; t &= t - 1) {
                            int v = __builtin_ctzll(t);
                            u64 nonadj = M & ~(D.out[v] | D.in[v] | (1ULL << v));
                            bad_triples += __builtin_popcountll(nonadj);
                        }
                    }
                    if (bad_triples > 0) return -1000 - bad_triples;
                    auto res = D.check_u0(0, 1);
                    if (!res.u1_in_B0) return -100;
                    int score = 0;
                    if (res.any_king_fails) score += 100;
                    if (res.any_maxdeg_king_fails) score += 500;
                    if (res.all_maxdeg_kings_fail) score += 2000;
                    if (res.all_kings_fail) score += 10000;
                    score += res.n_kings_fail * 10 + res.n_maxdeg_fail * 50;
                    return score;
                };

                int cur = eval(intra, inter);
                for (int step = 0; step < 2500; step++) {
                    bool do_intra = (rng() % (n_intra + n_inter)) < (u64)n_intra;
                    int pos, oldv, newv;
                    if (do_intra) {
                        pos = rng() % n_intra;
                        oldv = intra[pos];
                        newv = (pos % 2 == 0) ? (rng() % max_rel) : (allow_digons ? (rng() % 2) : 0);
                        intra[pos] = newv;
                    } else {
                        pos = rng() % n_inter;
                        oldv = inter[pos];
                        newv = rng() % max_rel;
                        inter[pos] = newv;
                    }
                    int nxt = eval(intra, inter);
                    if (nxt >= cur || (nxt > cur - 20 && (rng() % 100) < 5)) {
                        cur = nxt;
                        if (cur >= 100) {
                            Digraph D = build_z4(m, intra, inter);
                            auto res = D.check_u0(0, 1);
                            if (res.any_king_fails) found_any_king++;
                            if (res.any_maxdeg_king_fails) {
                                found_maxdeg++;
                                if (!printed_max) {
                                    printed_max = true;
                                    cout << "[FOUND Z4 MAXDEG-KING 4-CYCLE] dig=" << allow_digons
                                         << " n=" << 4*m << " kings=" << res.n_kings
                                         << " fail=" << res.n_kings_fail
                                         << " maxdeg=" << res.n_maxdeg
                                         << " maxdeg_fail=" << res.n_maxdeg_fail << "\n";
                                    cout << "  adj = [";
                                    for (int i = 0; i < D.n; i++) cout << (i?",":"") << D.out[i];
                                    cout << "]\n";
                                }
                            }
                            if (res.all_maxdeg_kings_fail) {
                                found_all_maxdeg++;
                                if (!printed_all_max) {
                                    printed_all_max = true;
                                    cout << "[FOUND Z4 ALL-MAXDEG-KINGS 4-CYCLE!] dig=" << allow_digons
                                         << " n=" << 4*m << " kings=" << res.n_kings
                                         << " fail=" << res.n_kings_fail
                                         << " maxdeg=" << res.n_maxdeg << "\n";
                                    cout << "  adj = [";
                                    for (int i = 0; i < D.n; i++) cout << (i?",":"") << D.out[i];
                                    cout << "]\n";
                                }
                            }
                            if (res.all_kings_fail) {
                                found_all_kings++;
                                if (!printed_all_k) {
                                    printed_all_k = true;
                                    cout << "[FOUND Z4 ALL-KINGS FAIL!] dig=" << allow_digons
                                         << " n=" << 4*m << " kings=" << res.n_kings << "\n";
                                    cout << "  adj = [";
                                    for (int i = 0; i < D.n; i++) cout << (i?",":"") << D.out[i];
                                    cout << "]\n";
                                }
                            }
                            if (printed_all_max) break;
                        }
                    } else {
                        if (do_intra) intra[pos] = oldv;
                        else inter[pos] = oldv;
                    }
                }
            }
            cout << "Summary dig=" << allow_digons << " m=" << m << " (n=" << 4*m << "): "
                 << "any_king=" << found_any_king << " maxdeg=" << found_maxdeg
                 << " all_maxdeg=" << found_all_maxdeg << " all_kings=" << found_all_kings << "\n";
        }
    }
    return 0;
}
