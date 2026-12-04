#include <bits/stdc++.h>
using namespace std;

using u32 = uint32_t;

struct Digraph {
    int n;
    u32 out[32]{}, in[32]{};
    int col[32]{};

    void clear(int n_) {
        n = n_;
        for (int i = 0; i < n; ++i) { out[i] = in[i] = 0; col[i] = 0; }
    }
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    u32 Np(u32 S) const {
        u32 res = 0, x = S;
        while (x) { int v = __builtin_ctz(x); x &= x - 1; res |= out[v]; }
        return res;
    }
    u32 Nm(u32 S) const {
        u32 res = 0, x = S;
        while (x) { int v = __builtin_ctz(x); x &= x - 1; res |= in[v]; }
        return res;
    }
    u32 Np_closed(u32 S) const { return S | Np(S); }
    u32 Npp_closed(u32 S) const { return Np_closed(Np_closed(S)); }
    bool is_indep(u32 S) const {
        u32 x = S;
        while (x) { int v = __builtin_ctz(x); x &= x - 1; if (out[v] & S) return false; }
        return true;
    }
    bool is_qk(u32 S) const {
        u32 all = (1u << n) - 1u;
        return is_indep(S) && (Npp_closed(S) == all);
    }
};

void enum_qks(const Digraph& D, vector<u32>& qks) {
    qks.clear();
    u32 all = (1u << D.n) - 1u;
    u32 adj[32];
    for (int i = 0; i < D.n; ++i) adj[i] = D.out[i] | D.in[i];
    function<void(int, u32, u32)> dfs = [&](int idx, u32 cur, u32 avail) {
        if (D.Npp_closed(cur) == all) qks.push_back(cur);
        u32 rem = avail & (~((1u << idx) - 1u));
        while (rem) {
            int v = __builtin_ctz(rem);
            rem &= rem - 1;
            dfs(v + 1, cur | (1u << v), avail & ~adj[v] & ~(1u << v));
        }
    };
    dfs(0, 0, all);
}

void print_digraph_py(const string& name, const Digraph& D) {
    cout << name << "_n = " << D.n << "\n";
    cout << name << "_cols = [";
    for (int i = 0; i < D.n; ++i) cout << D.col[i] << (i + 1 < D.n ? ", " : "");
    cout << "]\n";
    cout << name << "_arcs = [";
    bool first = true;
    for (int u = 0; u < D.n; ++u)
        for (int v = 0; v < D.n; ++v)
            if (D.has_arc(u, v)) {
                if (!first) cout << ", ";
                cout << "(" << u << "," << v << ")";
                first = false;
            }
    cout << "]\n";
}

int count_thmA_case2(const Digraph& D) {
    u32 C[5]{};
    for (int i = 0; i < D.n; ++i) C[D.col[i]] |= (1u << i);
    u32 all = (1u << D.n) - 1u;
    const int pairs[3][4] = {{0,1,2,3}, {0,2,1,3}, {0,3,1,2}};
    int cnt = 0;
    for (int c = 0; c < 5; ++c) {
        int o[4], idx = 0;
        for (int k = 0; k < 5; ++k) if (k != c) o[idx++] = k;
        u32 I = C[c];
        for (int p = 0; p < 3; ++p) {
            u32 A1 = C[o[pairs[p][0]]] | C[o[pairs[p][1]]];
            u32 A2 = C[o[pairs[p][2]]] | C[o[pairs[p][3]]];
            u32 I_rem = 0, x = I;
            while (x) {
                int r = __builtin_ctz(x); x &= x - 1;
                if ((D.in[r] & A1) && (D.out[r] & A1) && (D.in[r] & A2) && (D.out[r] & A2))
                    I_rem |= (1u << r);
            }
            u32 H = all & ~I_rem;
            bool has_src = false;
            u32 y = H;
            while (y) { int v = __builtin_ctz(y); y &= y - 1; if ((D.in[v] & H) == 0) { has_src = true; break; } }
            if (has_src) cnt++;
        }
    }
    return cnt;
}

bool iter_shift_abs_closes_choice(const Digraph& D, u32 A1, u32 A2, u32 I) {
    u32 all = (1u << D.n) - 1u;
    auto run_one = [&](u32 a1, u32 a2, u32 remI, int mode) -> bool {
        for (int it = 0; it < 12; ++it) {
            u32 oldI = remI, oldA1 = a1, oldA2 = a2;
            if (mode == 0) { u32 X = a2 & ~D.Np(a1); a1 |= X; a2 &= ~X; }
            else if (mode == 1) { u32 X = a2 & ~D.Nm(a1); a1 |= X; a2 &= ~X; }
            else if (mode == 2) { u32 X = a1 & ~D.Np(a2); a2 |= X; a1 &= ~X; }
            else if (mode == 3) { u32 X = a1 & ~D.Nm(a2); a2 |= X; a1 &= ~X; }
            u32 z1 = 0, z2 = 0, nextI = 0, x = remI;
            while (x) {
                int r = __builtin_ctz(x); x &= x - 1;
                if ((D.in[r] & a1) == 0 || (D.out[r] & a1) == 0) z1 |= (1u << r);
                else if ((D.in[r] & a2) == 0 || (D.out[r] & a2) == 0) z2 |= (1u << r);
                else nextI |= (1u << r);
            }
            a1 |= z1; a2 |= z2; remI = nextI;
            if (remI == oldI && a1 == oldA1 && a2 == oldA2) break;
        }
        u32 H = all & ~remI;
        u32 y = H;
        while (y) { int v = __builtin_ctz(y); y &= y - 1; if ((D.in[v] & H) == 0) return false; }
        return true;
    };
    for (int m = 0; m < 4; ++m) if (run_one(A1, A2, I, m)) return true;
    return false;
}

int count_iter_case2(const Digraph& D) {
    u32 C[5]{};
    for (int i = 0; i < D.n; ++i) C[D.col[i]] |= (1u << i);
    const int pairs[3][4] = {{0,1,2,3}, {0,2,1,3}, {0,3,1,2}};
    int cnt = 0;
    for (int c = 0; c < 5; ++c) {
        int o[4], idx = 0;
        for (int k = 0; k < 5; ++k) if (k != c) o[idx++] = k;
        for (int p = 0; p < 3; ++p) {
            u32 A1 = C[o[pairs[p][0]]] | C[o[pairs[p][1]]];
            u32 A2 = C[o[pairs[p][2]]] | C[o[pairs[p][3]]];
            if (!iter_shift_abs_closes_choice(D, A1, A2, C[c])) cnt++;
        }
    }
    return cnt;
}

int main() {
    mt19937_64 rng(42);
    vector<u32> qks;

    cout << "=== 1. Extract n=7 oriented 5-col witness: inclusion-minimal QK with 0 disjoint QKs ===\n";
    bool found7 = false;
    for (int t = 0; t < 200000 && !found7; ++t) {
        Digraph D;
        D.clear(7);
        for (int i = 0; i < 7; ++i) D.col[i] = (i < 5) ? i : (int)(rng() % 5);
        for (int u = 0; u < 7; ++u)
            for (int v = u + 1; v < 7; ++v) {
                if (D.col[u] == D.col[v]) continue;
                if (uniform_real_distribution<double>(0,1)(rng) < 0.45) {
                    if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                }
            }
        if (!D.source_free()) continue;
        enum_qks(D, qks);
        for (size_t i = 0; i < qks.size(); ++i) {
            bool minimal = true;
            for (size_t j = 0; j < qks.size(); ++j)
                if (j != i && (qks[j] & qks[i]) == qks[j]) { minimal = false; break; }
            if (!minimal) continue;
            bool has_disj = false;
            for (size_t j = 0; j < qks.size(); ++j)
                if ((qks[i] & qks[j]) == 0) { has_disj = true; break; }
            if (!has_disj) {
                found7 = true;
                print_digraph_py("W7_minqk", D);
                cout << "W7_minqk_Q1 = [";
                bool f = true;
                for (int b = 0; b < 7; ++b) if ((qks[i] >> b) & 1) { if (!f) cout << ", "; cout << b; f = false; }
                cout << "]  # |QKs|=" << qks.size() << "\n";
                break;
            }
        }
    }

    cout << "\n=== 2. Extract n=12 15/15 ThmA-irreducible 5-col closed by Iterated Shift + Absorption ===\n";
    bool found12 = false;
    for (int r = 0; r < 100 && !found12; ++r) {
        Digraph D;
        while (true) {
            D.clear(12);
            for (int i = 0; i < 12; ++i) D.col[i] = i % 5;
            for (int u = 0; u < 12; ++u)
                for (int v = u + 1; v < 12; ++v) {
                    if (D.col[u] == D.col[v]) continue;
                    if (uniform_real_distribution<double>(0,1)(rng) < 0.4) {
                        if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                    }
                }
            if (D.source_free()) break;
        }
        int cur = count_thmA_case2(D);
        for (int s = 0; s < 1500 && cur < 15; ++s) {
            int u = rng() % 12, v = rng() % 12;
            if (u == v || D.col[u] == D.col[v]) continue;
            Digraph N = D;
            int m = rng() % 3;
            if (m == 0) {
                if (N.has_arc(u, v)) { N.del_arc(u, v); N.add_arc(v, u); }
                else if (N.has_arc(v, u)) { N.del_arc(v, u); N.add_arc(u, v); }
                else N.add_arc(u, v);
            } else if (m == 1) {
                if (N.has_arc(u, v)) N.del_arc(u, v);
                else if (!N.has_arc(v, u)) N.add_arc(u, v);
            } else { N.del_arc(u, v); N.del_arc(v, u); }
            if (!N.source_free()) continue;
            int nv = count_thmA_case2(N);
            double T = max(0.05, 2.0 * (1.0 - (double)s / 1500.0));
            if (nv >= cur || uniform_real_distribution<double>(0,1)(rng) < exp((nv - cur) / T)) {
                D = N; cur = nv;
            }
        }
        if (cur == 15) {
            int ic = count_iter_case2(D);
            if (ic < 15) {
                found12 = true;
                print_digraph_py("W12_iter", D);
                cout << "# ThmA_case2=15/15, IterShiftAbs_case2=" << ic << "/15 (closed " << (15 - ic) << " choices!)\n";
            }
        }
    }

    cout << "\n=== 3. SA search to see if Iterated Shift + Absorption can be defeated (15/15 Case-2) ===\n";
    for (int n : {12, 13, 14, 15}) {
        int best_ic = -1;
        for (int r = 0; r < 40 && best_ic < 15; ++r) {
            Digraph D;
            while (true) {
                D.clear(n);
                for (int i = 0; i < n; ++i) D.col[i] = i % 5;
                for (int u = 0; u < n; ++u)
                    for (int v = u + 1; v < n; ++v) {
                        if (D.col[u] == D.col[v]) continue;
                        if (uniform_real_distribution<double>(0,1)(rng) < 0.45) {
                            if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                        }
                    }
                if (D.source_free()) break;
            }
            int cur = count_iter_case2(D);
            best_ic = max(best_ic, cur);
            for (int s = 0; s < 1500 && best_ic < 15; ++s) {
                int u = rng() % n, v = rng() % n;
                if (u == v || D.col[u] == D.col[v]) continue;
                Digraph N = D;
                int m = rng() % 3;
                if (m == 0) {
                    if (N.has_arc(u, v)) { N.del_arc(u, v); N.add_arc(v, u); }
                    else if (N.has_arc(v, u)) { N.del_arc(v, u); N.add_arc(u, v); }
                    else N.add_arc(u, v);
                } else if (m == 1) {
                    if (N.has_arc(u, v)) N.del_arc(u, v);
                    else if (!N.has_arc(v, u)) N.add_arc(u, v);
                } else { N.del_arc(u, v); N.del_arc(v, u); }
                if (!N.source_free()) continue;
                int nv = count_iter_case2(N);
                double T = max(0.05, 2.0 * (1.0 - (double)s / 1500.0));
                if (nv >= cur || uniform_real_distribution<double>(0,1)(rng) < exp((nv - cur) / T)) {
                    D = N; cur = nv;
                    best_ic = max(best_ic, cur);
                }
            }
        }
        cout << "n=" << n << " max IterShiftAbs Case-2 score=" << best_ic << "/15\n";
    }
    return 0;
}
