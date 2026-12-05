#include <bits/stdc++.h>
using namespace std;
using u32 = uint32_t;

struct Digraph {
    int n;
    vector<u32> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool is_sf(u32 mask) const {
        for (u32 m = mask; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            if ((in[v] & mask) == 0) return false;
        }
        return true;
    }
    bool is_sf() const { return is_sf((1u << n) - 1); }
};

bool find_out_kernel(const Digraph& D, u32 mask, u32& ker) {
    function<bool(u32, u32, u32)> dfs = [&](u32 K, u32 dom, u32 avail) -> bool {
        u32 undom = mask & ~dom;
        if (undom == 0) { ker = K; return true; }
        int best_v = -1, best_cnt = 1e9;
        for (u32 m = undom; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            u32 cands = (D.in[v] & avail) | ((avail >> v & 1u) ? (1u << v) : 0u);
            if (cands == 0) return false;
            int cnt = __builtin_popcount(cands);
            if (cnt < best_cnt) { best_cnt = cnt; best_v = v; if (cnt == 1) break; }
        }
        u32 cands = (D.in[best_v] & avail) | ((avail >> best_v & 1u) ? (1u << best_v) : 0u);
        for (u32 m = cands; m; m &= m - 1) {
            int u = __builtin_ctz(m);
            if (dfs(K | (1u << u), dom | (1u << u) | (D.out[u] & mask),
                    avail & ~((1u << u) | D.out[u] | D.in[u]))) return true;
        }
        return false;
    };
    return dfs(0, 0, mask);
}

bool find_two_kp(const Digraph& D, u32& U_out, u32& T_out) {
    int n = D.n;
    u32 all = (1u << n) - 1;
    vector<uint8_t> has_ker(1u << n, 0);
    has_ker[0] = 1;
    for (u32 m = 1; m <= all; ++m) {
        u32 k = 0;
        has_ker[m] = find_out_kernel(D, m, k) ? 1 : 0;
    }
    vector<uint8_t> okp(1u << n, 1);
    for (u32 m = 1; m <= all; ++m) {
        if (!has_ker[m]) { okp[m] = 0; continue; }
        for (int i = 0; i < n; ++i)
            if (((m >> i) & 1u) && !okp[m ^ (1u << i)]) { okp[m] = 0; break; }
    }
    for (u32 u = 0; u <= all; ++u) {
        u32 t = all ^ u;
        if (u > t) continue;
        if (okp[u] && okp[t]) { U_out = u; T_out = t; return true; }
    }
    return false;
}

bool is_indep(const Digraph& D, u32 S) {
    for (u32 m = S; m; m &= m - 1) if (D.out[__builtin_ctz(m)] & S) return false;
    return true;
}
u32 closed_out(const Digraph& D, u32 S, u32 mask) {
    u32 res = S;
    for (u32 m = S; m; m &= m - 1) res |= (D.out[__builtin_ctz(m)] & mask);
    return res;
}
bool is_qk(const Digraph& D, u32 Q, u32 mask) {
    if (!is_indep(D, Q)) return false;
    return closed_out(D, closed_out(D, Q, mask), mask) == mask;
}
bool has_d2(const Digraph& D, u32& Q1_out, u32& Q2_out) {
    int n = D.n;
    u32 all = (1u << n) - 1;
    vector<u32> qks;
    function<void(int, u32)> gen = [&](int idx, u32 cur) {
        if (idx == n) { if (cur && is_qk(D, cur, all)) qks.push_back(cur); return; }
        gen(idx + 1, cur);
        if (((D.out[idx] | D.in[idx]) & cur) == 0) gen(idx + 1, cur | (1u << idx));
    };
    gen(0, 0);
    for (size_t i = 0; i < qks.size(); ++i)
        for (size_t j = i + 1; j < qks.size(); ++j)
            if ((qks[i] & qks[j]) == 0) { Q1_out = qks[i]; Q2_out = qks[j]; return true; }
    return false;
}

int main() {
    mt19937 rng(20261205);

    int qr7[7] = {0, 1, 1, 0, 1, 0, 0};
    int p1_tested = 0, p1_d2_fail = 0, p1_no_alt_sf = 0;
    for (int trial = 0; trial < 5000; ++trial) {
        int kL = 1 + (rng() % 3);
        int kI = rng() % 3;
        int n = 7 + kL + kI;
        Digraph D(n);
        for (int i = 0; i < 7; ++i)
            for (int j = 0; j < 7; ++j)
                if (i != j && qr7[(j - i + 7) % 7]) D.add_arc(i, j);
        u32 I_mask = 1u;
        for (int i = 7 + kL; i < n; ++i) I_mask |= (1u << i);
        u32 H_mask = ((1u << n) - 1) ^ I_mask;
        for (int i = 7; i < 7 + kL; ++i)
            for (int j = i + 1; j < 7 + kL; ++j)
                if ((rng() % 100) < 50) D.add_arc(i, j);
        for (int i = 7; i < 7 + kL; ++i)
            for (int j = 1; j < 7; ++j)
                if ((rng() % 100) < 40) D.add_arc(i, j);
        for (int v = 0; v < n; ++v) {
            if (!((I_mask >> v) & 1)) continue;
            for (int l = 7; l < 7 + kL; ++l) {
                if ((rng() % 100) < 45) D.add_arc(v, l);
                if ((rng() % 100) < 45) D.add_arc(l, v);
            }
            if (v > 0) {
                for (int h = 1; h < 7; ++h) {
                    if ((rng() % 100) < 35) D.add_arc(v, h);
                    if ((rng() % 100) < 35) D.add_arc(h, v);
                }
            }
        }
        for (int i = 7; i < 7 + kL; ++i) {
            if (D.in[i] == 0) D.add_arc(0, i);
        }
        for (int i = 7 + kL; i < n; ++i) {
            if (D.in[i] == 0) D.add_arc(1 + (rng() % (6 + kL)), i);
        }
        if (!D.is_sf() || D.is_sf(H_mask)) continue;
        p1_tested++;
        u32 q1, q2;
        if (!has_d2(D, q1, q2)) p1_d2_fail++;
        if (n <= 10) {
            bool found = false;
            u32 all = (1u << n) - 1;
            for (u32 I2 = 1; I2 < all && !found; ++I2) {
                if (!is_indep(D, I2)) continue;
                u32 H2 = all ^ I2;
                if (!D.is_sf(H2)) continue;
                int m = __builtin_popcount(H2);
                Digraph DH(m);
                vector<int> idx(n, -1); int c = 0;
                for (int i = 0; i < n; ++i) if ((H2 >> i) & 1) idx[i] = c++;
                for (int i = 0; i < n; ++i) if ((H2 >> i) & 1)
                    for (int j = 0; j < n; ++j) if (((H2 >> j) & 1) && ((D.out[i] >> j) & 1))
                        DH.add_arc(idx[i], idx[j]);
                u32 hu, ht;
                if (find_two_kp(DH, hu, ht)) found = true;
            }
            if (!found) p1_no_alt_sf++;
        }
    }
    cout << "[Part 1: P_7 + acyclic L non-SF H] tested=" << p1_tested
         << " d2_fail=" << p1_d2_fail << " no_alt_sf_split(n<=10)=" << p1_no_alt_sf << "\n";

    int d3_tested = 0, d3_non2kp = 0, d3_d2_fail = 0, d3_has_I_2kp = 0, d3_has_I_sf2kp = 0;
    for (int trial = 0; trial < 12000; ++trial) {
        int n = (trial < 4000) ? 7 : ((trial < 8000) ? 8 : 9);
        Digraph D(n);
        bool in_mode = (trial & 1);
        vector<pair<int,int>> pairs;
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j) pairs.push_back({i, j});
        shuffle(pairs.begin(), pairs.end(), rng);
        vector<int> deg(n, 0);
        for (auto [u, v] : pairs) {
            if (rng() & 1) swap(u, v);
            int key = in_mode ? v : u;
            if (deg[key] < 3) {
                D.add_arc(u, v);
                deg[key]++;
            } else {
                int key2 = in_mode ? u : v;
                if (deg[key2] < 3) {
                    D.add_arc(v, u);
                    deg[key2]++;
                }
            }
        }
        if (!D.is_sf()) continue;
        d3_tested++;
        u32 u, t;
        if (!find_two_kp(D, u, t)) {
            d3_non2kp++;
            u32 q1, q2;
            if (!has_d2(D, q1, q2)) d3_d2_fail++;
            bool f2 = false, fsf = false;
            u32 all = (1u << n) - 1;
            for (u32 I = 1; I < all && !fsf; ++I) {
                if (!is_indep(D, I)) continue;
                u32 H = all ^ I;
                int m = __builtin_popcount(H);
                if (m == 0) continue;
                Digraph DH(m);
                vector<int> idx(n, -1); int c = 0;
                for (int i = 0; i < n; ++i) if ((H >> i) & 1) idx[i] = c++;
                for (int i = 0; i < n; ++i) if ((H >> i) & 1)
                    for (int j = 0; j < n; ++j) if (((H >> j) & 1) && ((D.out[i] >> j) & 1))
                        DH.add_arc(idx[i], idx[j]);
                u32 hu, ht;
                if (find_two_kp(DH, hu, ht)) {
                    f2 = true;
                    if (DH.is_sf()) fsf = true;
                }
            }
            if (f2) d3_has_I_2kp++;
            if (fsf) d3_has_I_sf2kp++;
        }
    }
    cout << "[Part 2: Dense Ori Delta^+/-<=3 SF] tested=" << d3_tested << " non2kp=" << d3_non2kp
         << " d2_fail=" << d3_d2_fail << " I_2kp=" << d3_has_I_2kp << " I_sf2kp=" << d3_has_I_sf2kp << "\n";
    return 0;
}
