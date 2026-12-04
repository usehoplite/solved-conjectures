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

void enum_qks_rec(const Digraph& D, int idx, uint64_t cur, uint64_t blocked, vector<uint64_t>& out_qks) {
    if (idx == D.n) {
        uint64_t n1 = nplus(D, cur);
        uint64_t n2 = nplus(D, n1);
        uint64_t all = (1ULL << D.n) - 1ULL;
        if (((cur | n1 | n2) & all) == all) out_qks.push_back(cur);
        return;
    }
    enum_qks_rec(D, idx + 1, cur, blocked, out_qks);
    if (!((blocked >> idx) & 1ULL)) {
        enum_qks_rec(D, idx + 1, cur | (1ULL << idx), blocked | D.out[idx] | D.in[idx] | (1ULL << idx), out_qks);
    }
}

uint64_t out_kernel_acyclic(const Digraph& D, uint64_t mask, int lo, int hi) {
    uint64_t K = 0, dom = 0;
    for (int u = lo; u < hi; ++u) {
        if (!((mask >> u) & 1ULL)) continue;
        if (!((dom >> u) & 1ULL)) {
            K |= (1ULL << u);
            dom |= (1ULL << u) | (D.out[u] & mask);
        }
    }
    return K;
}

uint64_t build_2okp_qk(const Digraph& D, uint64_t M, int n1, bool swap_order) {
    uint64_t all = (1ULL << D.n) - 1ULL;
    uint64_t A1 = (1ULL << n1) - 1ULL;
    uint64_t A2 = all & ~A1;
    if (!swap_order) {
        uint64_t K1 = out_kernel_acyclic(D, M & A1, 0, n1);
        uint64_t K2 = out_kernel_acyclic(D, (M & A2) & ~nplus(D, K1), n1, D.n);
        return (K1 & ~nplus(D, K2)) | K2;
    } else {
        uint64_t K2 = out_kernel_acyclic(D, M & A2, n1, D.n);
        uint64_t K1 = out_kernel_acyclic(D, (M & A1) & ~nplus(D, K2), 0, n1);
        return (K2 & ~nplus(D, K1)) | K1;
    }
}

void print_set(uint64_t m, int n) {
    cout << "{";
    bool first = true;
    for (int i = 0; i < n; ++i) if ((m >> i) & 1ULL) {
        if (!first) cout << ",";
        cout << i;
        first = false;
    }
    cout << "}";
}

int main() {
    mt19937_64 rng(314159);
    for (int digons = 0; digons <= 1; ++digons) {
        long long tot = 0, q1a_fail = 0, both_fail = 0, incmin_fail = 0, ok_k1k2_any_fail = 0, ok_k1k2_all_fail = 0;
        for (int n : {6, 7, 8, 9}) {
            for (int tr = 0; tr < 1500; ++tr) {
                int n1 = 1 + (rng() % (n - 1));
                Digraph D(n);
                int p = 25 + (rng() % 55);
                for (int i = 0; i < n1; ++i)
                    for (int j = i + 1; j < n1; ++j)
                        if ((int)(rng() % 100) < p) D.add_arc(i, j);
                for (int i = n1; i < n; ++i)
                    for (int j = i + 1; j < n; ++j)
                        if ((int)(rng() % 100) < p) D.add_arc(i, j);
                for (int i = 0; i < n1; ++i)
                    for (int j = n1; j < n; ++j) {
                        if (digons) {
                            if ((int)(rng() % 100) < p) D.add_arc(i, j);
                            if ((int)(rng() % 100) < p) D.add_arc(j, i);
                        } else {
                            int r = rng() % 100;
                            if (r < p / 2) D.add_arc(i, j);
                            else if (r < p) D.add_arc(j, i);
                        }
                    }
                bool ok = true;
                for (int u = 0; u < n; ++u) if (D.in[u] == 0 || D.out[u] == 0) ok = false;
                if (!ok) continue;
                tot++;
                uint64_t all = (1ULL << n) - 1ULL;
                vector<uint64_t> qks;
                enum_qks_rec(D, 0, 0, 0, qks);
                vector<uint64_t> cov(qks.size());
                for (size_t i = 0; i < qks.size(); ++i) cov[i] = qks[i] | nplus(D, qks[i]);

                auto has_partner = [&](uint64_t q) -> bool {
                    uint64_t cq = q | nplus(D, q);
                    for (size_t i = 0; i < qks.size(); ++i)
                        if ((qks[i] & q) == 0 && (cq | cov[i]) == all) return true;
                    return false;
                };

                uint64_t Q1a = build_2okp_qk(D, all, n1, false);
                uint64_t Q1b = build_2okp_qk(D, all, n1, true);
                bool pa = has_partner(Q1a), pb = has_partner(Q1b);
                if (!pa) q1a_fail++;
                if (!pa && !pb) both_fail++;

                bool any_im_fail = false;
                for (size_t i = 0; i < qks.size(); ++i) {
                    bool is_min = true;
                    for (size_t j = 0; j < qks.size(); ++j)
                        if (i != j && (qks[j] & qks[i]) == qks[j]) { is_min = false; break; }
                    if (is_min && !has_partner(qks[i])) { any_im_fail = true; break; }
                }
                if (any_im_fail) incmin_fail++;

                uint64_t A1 = (1ULL << n1) - 1ULL, A2 = all & ~A1;
                uint64_t K1 = out_kernel_acyclic(D, A1, 0, n1);
                uint64_t K2 = out_kernel_acyclic(D, A2, n1, n);
                uint64_t K12 = K1 | K2;
                bool any_ok_fail = false, any_ok_pass = false;
                for (auto q : qks) {
                    if ((q & ~K12) == 0) {
                        if (((q | nplus(D, q)) & K12) == K12) {
                            if (has_partner(q)) any_ok_pass = true;
                            else any_ok_fail = true;
                        }
                    }
                }
                if (any_ok_fail) ok_k1k2_any_fail++;
                if (!any_ok_pass) ok_k1k2_all_fail++;
            }
        }
        cout << "Sink-free 2-acyclic (dig=" << digons << ", tot=" << tot << "):"
             << " Q1a_fail=" << q1a_fail
             << " both_Q1a_Q1b_fail=" << both_fail
             << " incmin_fail=" << incmin_fail
             << " ok(K1uK2)_any_fail=" << ok_k1k2_any_fail
             << " ok(K1uK2)_all_fail=" << ok_k1k2_all_fail << "\n";
    }

    for (int digons = 0; digons <= 1; ++digons) {
        int found_both = 0, found_ok_all = 0;
        long long evals = 0;
        for (int n : {7, 8, 9, 10, 11}) {
            for (int r = 0; r < 10 && (!found_both || !found_ok_all); ++r) {
                int n1 = n / 2;
                Digraph D(n);
                bool init_ok = false;
                for (int t = 0; t < 200 && !init_ok; ++t) {
                    D = Digraph(n);
                    int p = 35;
                    for (int i = 0; i < n1; ++i)
                        for (int j = i + 1; j < n1; ++j)
                            if ((int)(rng() % 100) < p) D.add_arc(i, j);
                    for (int i = n1; i < n; ++i)
                        for (int j = i + 1; j < n; ++j)
                            if ((int)(rng() % 100) < p) D.add_arc(i, j);
                    for (int i = 0; i < n1; ++i)
                        for (int j = n1; j < n; ++j) {
                            if (digons) {
                                if ((int)(rng() % 100) < p) D.add_arc(i, j);
                                if ((int)(rng() % 100) < p) D.add_arc(j, i);
                            } else {
                                int x = rng() % 100;
                                if (x < p / 2) D.add_arc(i, j);
                                else if (x < p) D.add_arc(j, i);
                            }
                        }
                    init_ok = true;
                    for (int u = 0; u < n; ++u) if (D.in[u] == 0 || D.out[u] == 0) init_ok = false;
                }
                if (!init_ok) continue;
                uint64_t all = (1ULL << n) - 1ULL;
                uint64_t A1 = (1ULL << n1) - 1ULL, A2 = all & ~A1;

                auto eval_fn = [&](const Digraph& G) -> tuple<int,int,int> {
                    evals++;
                    vector<uint64_t> qks;
                    enum_qks_rec(G, 0, 0, 0, qks);
                    vector<uint64_t> cov(qks.size());
                    for (size_t i = 0; i < qks.size(); ++i) cov[i] = qks[i] | nplus(G, qks[i]);
                    auto count_partners = [&](uint64_t q) -> int {
                        uint64_t cq = q | nplus(G, q);
                        int cnt = 0;
                        for (size_t i = 0; i < qks.size(); ++i)
                            if ((qks[i] & q) == 0 && (cq | cov[i]) == all) cnt++;
                        return cnt;
                    };
                    uint64_t Q1a = build_2okp_qk(G, all, n1, false);
                    uint64_t Q1b = build_2okp_qk(G, all, n1, true);
                    int pa = count_partners(Q1a), pb = count_partners(Q1b);
                    uint64_t K1 = out_kernel_acyclic(G, A1, 0, n1);
                    uint64_t K2 = out_kernel_acyclic(G, A2, n1, n);
                    uint64_t K12 = K1 | K2;
                    int ok_p = 0;
                    for (auto q : qks) {
                        if ((q & ~K12) == 0 && ((q | nplus(G, q)) & K12) == K12)
                            ok_p += count_partners(q);
                    }
                    return {pa + pb, ok_p, (int)qks.size()};
                };

                auto [cur_ab, cur_ok, cur_nq] = eval_fn(D);
                double cur_sc = log(1.0 + cur_ab) * 5.0 + log(1.0 + cur_ok) * 5.0 + log(1.0 + cur_nq) * 0.5;
                for (int step = 0; step < 1500; ++step) {
                    Digraph N = D;
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    bool u1 = u < n1, v1 = v < n1;
                    if (u1 == v1 && u > v) swap(u, v);
                    if ((N.out[u] >> v) & 1ULL) N.del_arc(u, v);
                    else {
                        if (!digons && ((N.out[v] >> u) & 1ULL)) N.del_arc(v, u);
                        N.add_arc(u, v);
                    }
                    bool ok = true;
                    for (int w = 0; w < n; ++w) if (N.in[w] == 0 || N.out[w] == 0) { ok = false; break; }
                    if (!ok) continue;
                    auto [nab, nok, nnq] = eval_fn(N);
                    double nsc = log(1.0 + nab) * 5.0 + log(1.0 + nok) * 5.0 + log(1.0 + nnq) * 0.5;
                    double T = 1.5 * pow(0.05, (double)step / 1500.0);
                    if (nab == 0 || nok == 0 || nsc <= cur_sc || exp((cur_sc - nsc) / T) > (double)(rng() % 1000000) / 1000000.0) {
                        D = N; cur_ab = nab; cur_ok = nok; cur_nq = nnq; cur_sc = nsc;
                        if (nab == 0 && !found_both) {
                            found_both = 1;
                            cout << "  [SA HIT: BOTH Q1a and Q1b have 0 partners! dig=" << digons << " n=" << n << " n1=" << n1 << " ok_p=" << nok << "]\n";
                        }
                        if (nok == 0 && !found_ok_all) {
                            found_ok_all = 1;
                            cout << "  [SA HIT: ALL out-kernels of D[K1uK2] have 0 partners! dig=" << digons << " n=" << n << " n1=" << n1 << " ab=" << nab << "]\n";
                            uint64_t K1 = out_kernel_acyclic(D, A1, 0, n1);
                            uint64_t K2 = out_kernel_acyclic(D, A2, n1, n);
                            cout << "    K1="; print_set(K1, n); cout << " K2="; print_set(K2, n); cout << "\n";
                            for (int i = 0; i < n; ++i) { cout << "    " << i << " -> "; print_set(D.out[i], n); cout << "\n"; }
                        }
                    }
                }
            }
        }
        cout << "SA (dig=" << digons << ", evals=" << evals << "): found_both_fail=" << found_both
             << " found_ok_k1k2_all_fail=" << found_ok_all << "\n";
    }
    return 0;
}
