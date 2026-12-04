#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[20];
    uint32_t in[20];
    int part[20]; // 0, 1, 2 for 3-KP partition

    Digraph(int n_ = 0) : n(n_) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
        memset(part, 0, sizeof(part));
    }

    inline void add_arc(int u, int v) {
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }

    inline void del_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }

    bool is_source_free() const {
        for (int i = 0; i < n; ++i)
            if (in[i] == 0) return false;
        return true;
    }

    uint32_t Nplus(uint32_t mask) const {
        uint32_t res = 0;
        uint32_t m = mask;
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            res |= out[u];
        }
        return res & ~mask;
    }

    bool is_qk(uint32_t Q) const {
        uint32_t m = Q;
        uint32_t n1 = Q;
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            if (out[u] & Q) return false;
            n1 |= out[u];
        }
        uint32_t n2 = n1;
        uint32_t t = n1 & ~Q;
        while (t) {
            int u = __builtin_ctz(t);
            t &= t - 1;
            n2 |= out[u];
        }
        return n2 == ((1u << n) - 1u);
    }

    void enum_kernels(uint32_t sub, vector<uint32_t>& ks, int cap = 64) const {
        ks.clear();
        if (sub == 0) { ks.push_back(0); return; }
        auto bt = [&](auto&& self, uint32_t rem, uint32_t cur, uint32_t dom) -> void {
            if ((int)ks.size() >= cap) return;
            if (dom == sub) {
                ks.push_back(cur);
                return;
            }
            uint32_t undom = sub ^ dom;
            int best_u = -1, best_cnt = 100;
            uint32_t tmp = undom;
            while (tmp) {
                int u = __builtin_ctz(tmp);
                tmp &= tmp - 1;
                uint32_t cands = (in[u] | (1u << u)) & rem;
                int cnt = __builtin_popcount(cands);
                if (cnt == 0) return;
                if (cnt < best_cnt) {
                    best_cnt = cnt;
                    best_u = u;
                    if (cnt == 1) break;
                }
            }
            uint32_t cands = (in[best_u] | (1u << best_u)) & rem;
            while (cands) {
                int c = __builtin_ctz(cands);
                cands &= cands - 1;
                uint32_t bit = 1u << c;
                uint32_t nrem = rem & ~(bit | out[c] | in[c]);
                uint32_t ndom = dom | ((bit | out[c]) & sub);
                self(self, nrem, cur | bit, ndom);
                if ((int)ks.size() >= cap) return;
            }
        };
        bt(bt, sub, 0, 0);
    }

    uint32_t one_kernel(uint32_t sub) const {
        vector<uint32_t> ks;
        enum_kernels(sub, ks, 1);
        return ks.empty() ? 0u : ks[0];
    }

    uint32_t acyclic_kernel(uint32_t sub) const {
        uint32_t K = 0, rem = sub;
        while (rem) {
            uint32_t sources = 0;
            uint32_t t = rem;
            while (t) {
                int u = __builtin_ctz(t);
                t &= t - 1;
                if ((in[u] & rem) == 0) sources |= (1u << u);
            }
            K |= sources;
            uint32_t dom = sources;
            uint32_t s = sources;
            while (s) {
                int u = __builtin_ctz(s);
                s &= s - 1;
                dom |= out[u];
            }
            rem &= ~dom;
        }
        return K;
    }

    uint32_t kls_qk_on_sub(uint32_t sub, uint32_t sub1, uint32_t sub2) const {
        uint32_t S = 0, t = sub;
        while (t) {
            int u = __builtin_ctz(t);
            t &= t - 1;
            if ((in[u] & sub) == 0) S |= (1u << u);
        }
        uint32_t NS = Nplus(S) & sub;
        uint32_t D1 = sub & ~(S | NS);
        uint32_t V1 = sub1 & D1;
        uint32_t V2 = sub2 & D1;
        bool ch = true;
        while (ch) {
            ch = false;
            uint32_t v2 = V2;
            while (v2) {
                int u = __builtin_ctz(v2);
                v2 &= v2 - 1;
                if ((in[u] & V1) == 0) {
                    V2 &= ~(1u << u);
                    V1 |= (1u << u);
                    ch = true;
                }
            }
        }
        uint32_t R = one_kernel(V1);
        uint32_t NR = Nplus(R) & D1;
        uint32_t R0 = R;
        uint32_t rt = R;
        while (rt) {
            int u = __builtin_ctz(rt);
            rt &= rt - 1;
            uint32_t cand = R0 & ~(1u << u);
            if ((Nplus(cand) & D1 & ~R) == NR) R0 = cand;
        }
        uint32_t D2 = D1 & ~(R0 | NR);
        uint32_t S2 = 0, dt = D2;
        while (dt) {
            int u = __builtin_ctz(dt);
            dt &= dt - 1;
            if ((in[u] & D2) == 0) S2 |= (1u << u);
        }
        uint32_t S2p = S2 & (R & ~R0);
        uint32_t T2 = (R & ~R0) & ~S2p;
        uint32_t K1 = S | R0 | T2;
        if (2 * __builtin_popcount(T2) <= __builtin_popcount(D2)) return K1;
        uint32_t W = one_kernel(D2 & ~T2);
        uint32_t NW = Nplus(W);
        uint32_t K2 = S | W | (R0 & ~NW);
        return K2;
    }

    int min_6perm_revlift(bool acyclic_parts, vector<uint32_t>* out_family = nullptr) const {
        uint32_t V[3] = {0, 0, 0};
        for (int i = 0; i < n; ++i) V[part[i]] |= (1u << i);
        int perm[3] = {0, 1, 2};
        int best = n + 1;
        if (out_family) out_family->clear();
        do {
            uint32_t V0 = V[perm[0]], V1 = V[perm[1]], V2 = V[perm[2]];
            if (acyclic_parts) {
                uint32_t K0 = acyclic_kernel(V0);
                uint32_t U1 = V1 & ~Nplus(K0);
                uint32_t K1 = acyclic_kernel(U1);
                uint32_t U2 = V2 & ~Nplus(K0 | K1);
                uint32_t K2 = acyclic_kernel(U2);
                uint32_t Q2 = K2 | (K1 & ~Nplus(K2));
                uint32_t Q = Q2 | (K0 & ~Nplus(Q2));
                best = min(best, __builtin_popcount(Q));
                if (out_family) out_family->push_back(Q);
            } else {
                vector<uint32_t> ks0, ks1, ks2;
                enum_kernels(V0, ks0, 32);
                for (uint32_t K0 : ks0) {
                    uint32_t U1 = V1 & ~Nplus(K0);
                    enum_kernels(U1, ks1, 16);
                    for (uint32_t K1 : ks1) {
                        uint32_t U2 = V2 & ~Nplus(K0 | K1);
                        enum_kernels(U2, ks2, 8);
                        for (uint32_t K2 : ks2) {
                            uint32_t Q2 = K2 | (K1 & ~Nplus(K2));
                            uint32_t Q = Q2 | (K0 & ~Nplus(Q2));
                            best = min(best, __builtin_popcount(Q));
                            if (out_family) out_family->push_back(Q);
                        }
                    }
                }
            }
        } while (next_permutation(perm, perm + 3));
        return best;
    }

    int min_2stage_kls_lift(bool acyclic_parts) const {
        uint32_t V[3] = {0, 0, 0};
        for (int i = 0; i < n; ++i) V[part[i]] |= (1u << i);
        int best = n + 1;
        for (int k = 0; k < 3; ++k) {
            int i = (k + 1) % 3, j = (k + 2) % 3;
            vector<uint32_t> ksk;
            if (acyclic_parts) ksk = {acyclic_kernel(V[k])};
            else enum_kernels(V[k], ksk, 32);
            for (uint32_t Kk : ksk) {
                uint32_t Nk = Nplus(Kk);
                uint32_t Ri = V[i] & ~Nk;
                uint32_t Rj = V[j] & ~Nk;
                uint32_t Rij = Ri | Rj;
                uint32_t Qij1 = kls_qk_on_sub(Rij, Ri, Rj);
                uint32_t Q1 = Qij1 | (Kk & ~Nplus(Qij1));
                best = min(best, __builtin_popcount(Q1));
                uint32_t Qij2 = kls_qk_on_sub(Rij, Rj, Ri);
                uint32_t Q2 = Qij2 | (Kk & ~Nplus(Qij2));
                best = min(best, __builtin_popcount(Q2));
            }
        }
        return best;
    }
};

Digraph random_chivec3(int n, mt19937& rng, bool allow_digons) {
    Digraph D(n);
    for (int i = 0; i < n; ++i) D.part[i] = i % 3;
    uniform_real_distribution<double> U(0.0, 1.0);
    double p_in = 0.2 + 0.5 * U(rng);
    double p_cross = 0.2 + 0.5 * U(rng);
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            if (D.part[i] == D.part[j]) {
                if (U(rng) < p_in) D.add_arc(i, j);
            } else {
                if (U(rng) < p_cross) {
                    if (U(rng) < 0.5) D.add_arc(i, j);
                    else D.add_arc(j, i);
                    if (allow_digons && U(rng) < 0.25) {
                        D.add_arc(i, j); D.add_arc(j, i);
                    }
                }
            }
        }
    }
    for (int v = 0; v < n; ++v) {
        if (D.in[v] == 0) {
            vector<int> cands;
            for (int u = 0; u < n; ++u) {
                if (u == v) continue;
                if (D.part[u] != D.part[v] || u < v) cands.push_back(u);
            }
            int u = cands[rng() % cands.size()];
            D.add_arc(u, v);
        }
    }
    return D;
}

Digraph random_5col(int n, mt19937& rng, bool allow_digons, int col[20]) {
    Digraph D(n);
    for (int i = 0; i < n; ++i) {
        col[i] = i % 5;
        D.part[i] = col[i] / 2;
    }
    uniform_real_distribution<double> U(0.0, 1.0);
    double p = 0.2 + 0.5 * U(rng);
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            if (col[i] == col[j]) continue;
            if (U(rng) < p) {
                if (U(rng) < 0.5) D.add_arc(i, j);
                else D.add_arc(j, i);
                if (allow_digons && U(rng) < 0.25) {
                    D.add_arc(i, j); D.add_arc(j, i);
                }
            }
        }
    }
    for (int v = 0; v < n; ++v) {
        if (D.in[v] == 0) {
            vector<int> cands;
            for (int u = 0; u < n; ++u)
                if (col[u] != col[v]) cands.push_back(u);
            D.add_arc(cands[rng() % cands.size()], v);
        }
    }
    return D;
}

void print_digraph(const Digraph& D, const string& label, int best6, int best2st) {
    cout << "COUNTEREXAMPLE [" << label << "] n=" << D.n
         << " best_6perm=" << best6 << " best_2stage=" << best2st
         << " target=" << (D.n / 2) << "\n";
    cout << "  part = [";
    for (int i = 0; i < D.n; ++i) cout << D.part[i] << (i + 1 < D.n ? "," : "");
    cout << "]\n  arcs = [";
    bool first = true;
    for (int u = 0; u < D.n; ++u)
        for (int v = 0; v < D.n; ++v)
            if (D.out[u] & (1u << v)) {
                if (!first) cout << ", ";
                cout << "(" << u << "," << v << ")";
                first = false;
            }
    cout << "]\n";
}

int main() {
    mt19937 rng(12345);

    for (int mode = 0; mode < 2; ++mode) {
        bool digons = (mode == 1);
        cout << "=== SA on chi_vec <= 3 (digons=" << digons << ") ===\n";
        bool found_6perm = false, found_both = false;
        for (int n = 6; n <= 13 && (!found_6perm || !found_both); ++n) {
            for (int restart = 0; restart < 60 && (!found_6perm || !found_both); ++restart) {
                Digraph D = random_chivec3(n, rng, digons);
                int cur6 = D.min_6perm_revlift(true);
                int cur2 = D.min_2stage_kls_lift(true);
                int cur = min(cur6, cur2);
                for (int step = 0; step < 600; ++step) {
                    if (cur6 > n / 2 && !found_6perm) {
                        found_6perm = true;
                        print_digraph(D, string("chivec3_6perm_dig") + to_string(digons), cur6, cur2);
                    }
                    if (cur > n / 2 && !found_both) {
                        found_both = true;
                        print_digraph(D, string("chivec3_BOTH_dig") + to_string(digons), cur6, cur2);
                        break;
                    }
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    if (D.part[u] == D.part[v] && u > v) swap(u, v);
                    Digraph D2 = D;
                    if (D2.out[u] & (1u << v)) {
                        D2.del_arc(u, v);
                    } else {
                        if (!digons && (D2.out[v] & (1u << u))) D2.del_arc(v, u);
                        D2.add_arc(u, v);
                    }
                    if (!D2.is_source_free()) continue;
                    int n6 = D2.min_6perm_revlift(true);
                    int n2 = D2.min_2stage_kls_lift(true);
                    int nval = min(n6, n2);
                    int old_obj = !found_6perm ? cur6 * 10 + cur2 : cur * 10 + cur6;
                    int new_obj = !found_6perm ? n6 * 10 + n2 : nval * 10 + n6;
                    if (new_obj >= old_obj || (rng() % 100) < 12) {
                        D = D2; cur6 = n6; cur2 = n2; cur = nval;
                    }
                }
            }
        }
        if (!found_6perm) cout << "  No 6perm counterexample found for n<=13\n";
        if (!found_both) cout << "  No BOTH (6perm+2stage) counterexample found for n<=13\n";
    }

    for (int mode = 0; mode < 2; ++mode) {
        bool digons = (mode == 1);
        cout << "=== SA on 5-colorable (digons=" << digons << ") ===\n";
        bool found_6perm = false, found_both = false;
        for (int n = 6; n <= 13 && (!found_6perm || !found_both); ++n) {
            for (int restart = 0; restart < 40 && (!found_6perm || !found_both); ++restart) {
                int col[20];
                Digraph D = random_5col(n, rng, digons, col);
                int cur6 = D.min_6perm_revlift(false);
                int cur2 = D.min_2stage_kls_lift(false);
                int cur = min(cur6, cur2);
                for (int step = 0; step < 300; ++step) {
                    if (cur6 > n / 2 && !found_6perm) {
                        found_6perm = true;
                        print_digraph(D, string("5col_6perm_dig") + to_string(digons), cur6, cur2);
                    }
                    if (cur > n / 2 && !found_both) {
                        found_both = true;
                        print_digraph(D, string("5col_BOTH_dig") + to_string(digons), cur6, cur2);
                        break;
                    }
                    int u = rng() % n, v = rng() % n;
                    if (u == v || col[u] == col[v]) continue;
                    Digraph D2 = D;
                    if (D2.out[u] & (1u << v)) {
                        D2.del_arc(u, v);
                    } else {
                        if (!digons && (D2.out[v] & (1u << u))) D2.del_arc(v, u);
                        D2.add_arc(u, v);
                    }
                    if (!D2.is_source_free()) continue;
                    int n6 = D2.min_6perm_revlift(false);
                    int n2 = D2.min_2stage_kls_lift(false);
                    int nval = min(n6, n2);
                    int old_obj = !found_6perm ? cur6 * 10 + cur2 : cur * 10 + cur6;
                    int new_obj = !found_6perm ? n6 * 10 + n2 : nval * 10 + n6;
                    if (new_obj >= old_obj || (rng() % 100) < 12) {
                        D = D2; cur6 = n6; cur2 = n2; cur = nval;
                    }
                }
            }
        }
        if (!found_6perm) cout << "  No 6perm counterexample found for n<=13\n";
        if (!found_both) cout << "  No BOTH (6perm+2stage) counterexample found for n<=13\n";
    }
    return 0;
}
