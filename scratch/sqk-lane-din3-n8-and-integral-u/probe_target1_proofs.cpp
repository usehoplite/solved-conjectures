#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
};

bool is_sc(const Digraph& D) {
    uint32_t full = (1u << D.n) - 1;
    auto reach = [&](const vector<uint32_t>& adj) {
        uint32_t vis = 1u, q = 1u;
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            uint32_t nxt = adj[u] & ~vis;
            vis |= nxt; q |= nxt;
        }
        return vis == full;
    };
    return reach(D.out) && reach(D.in);
}

bool is_acyclic(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask;
    while (rem) {
        uint32_t srcs = 0, m = rem;
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            if ((D.in[v] & rem) == 0) srcs |= (1u << v);
        }
        if (!srcs) return false;
        rem &= ~srcs;
    }
    return true;
}

bool find_2acyclic_partition(const Digraph& D, uint32_t mask, uint32_t& outA1, uint32_t& outA2) {
    vector<int> verts;
    for (int i = 0; i < D.n; ++i) if ((mask >> i) & 1u) verts.push_back(i);
    int k = verts.size();
    if (k == 0) { outA1 = outA2 = 0; return true; }
    uint32_t half = 1u << (k - 1);
    for (uint32_t s = 0; s < half; ++s) {
        uint32_t a1 = (1u << verts[0]);
        for (int i = 1; i < k; ++i) if ((s >> (i - 1)) & 1u) a1 |= (1u << verts[i]);
        uint32_t a2 = mask & ~a1;
        if (is_acyclic(D, a1) && is_acyclic(D, a2)) { outA1 = a1; outA2 = a2; return true; }
    }
    return false;
}

// Out-kernel of acyclic induced subdigraph D[mask] (unique!)
uint32_t ok_acyclic(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask, K = 0;
    while (rem) {
        uint32_t m = rem;
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            if ((D.in[v] & rem) == 0) {
                K |= (1u << v);
                rem &= ~((1u << v) | D.out[v]);
                break;
            }
        }
    }
    return K;
}

uint32_t Nplus_open(const Digraph& D, uint32_t S) {
    uint32_t res = 0, m = S;
    while (m) { int u = __builtin_ctz(m); m &= m - 1; res |= D.out[u]; }
    return res;
}
uint32_t Nplus_closed(const Digraph& D, uint32_t S) { return S | Nplus_open(D, S); }

// Run Lane 129 Thm 2 + Lane 133 Thm 1 on partition (A1, A2, A3) where A1, A2, A3 acyclic, H=A1|A2 sf, A3 <= N+(H)
bool run_lane133_thm1(const Digraph& D, uint32_t A1, uint32_t A2, uint32_t A3, uint32_t& Q1out, uint32_t& Q2out) {
    uint32_t H = A1 | A2;
    // Shift X = A2 \ N+_H(A1)
    uint32_t X = A2 & ~Nplus_open(D, A1);
    uint32_t tA1 = A1 | X;
    uint32_t tA2 = A2 & ~X;
    uint32_t U = tA1 & ~Nplus_open(D, tA2);
    uint32_t W1 = 0;
    for (int r = 0; r < D.n; ++r) {
        if (((A3 >> r) & 1u) && (D.in[r] & (U | tA2)) == 0) W1 |= (1u << r);
    }
    uint32_t R1 = ok_acyclic(D, W1);
    uint32_t Ustar = U & ~Nplus_open(D, R1);
    uint32_t KUstar = ok_acyclic(D, Ustar);
    uint32_t tA2star = tA2 & ~(Nplus_open(D, R1) | Nplus_open(D, KUstar));
    uint32_t K2star = ok_acyclic(D, tA2star);
    uint32_t Q1star = R1 | KUstar | K2star;

    uint32_t B1 = tA1 & ~KUstar;
    uint32_t Y0 = tA2 & ~Nplus_open(D, B1);
    uint32_t W2 = 0;
    for (int r = 0; r < D.n; ++r) {
        if (((A3 & ~R1) >> r) & 1u) {
            if ((D.in[r] & (Y0 | B1)) == 0) W2 |= (1u << r);
        }
    }
    uint32_t R2 = ok_acyclic(D, W2);
    uint32_t Y0p = Y0 & ~Nplus_open(D, R2);
    uint32_t KY0 = ok_acyclic(D, Y0p);
    uint32_t B1p = B1 & ~(Nplus_open(D, R2) | Nplus_open(D, KY0));
    uint32_t KB1 = ok_acyclic(D, B1p);
    uint32_t Q2star = R2 | KY0 | KB1;

    uint32_t cov = Nplus_closed(D, Q1star) | Nplus_closed(D, Q2star);
    uint32_t U3 = A3 & ~cov;
    if (U3 == 0) { Q1out = Q1star; Q2out = Q2star; return true; }
    uint32_t K3 = ok_acyclic(D, U3);
    uint32_t S1 = 0, S2 = 0;
    uint32_t m = K3;
    while (m) {
        int r = __builtin_ctz(m); m &= m - 1;
        if ((D.out[r] & Q1star) == 0) S1 |= (1u << r);
        else if ((D.out[r] & Q2star) == 0) S2 |= (1u << r);
        else return false;
    }
    Q1out = Q1star | S1;
    Q2out = Q2star | S2;
    return true;
}

Digraph random_3inreg_sc(int n, mt19937& rng) {
    while (true) {
        Digraph D(n);
        bool ok = true;
        for (int v = 0; v < n && ok; ++v) {
            vector<int> cands;
            for (int u = 0; u < n; ++u)
                if (u != v && !D.has_arc(v, u)) cands.push_back(u);
            if ((int)cands.size() < 3) { ok = false; break; }
            shuffle(cands.begin(), cands.end(), rng);
            for (int i = 0; i < 3; ++i) D.add_arc(cands[i], v);
        }
        if (ok && is_sc(D)) return D;
    }
}

int main() {
    mt19937 rng(42);
    int n = 8, scanned = 0, non2ac = 0;
    int fail_1v_any_r_first_part = 0;
    int fail_1v_any_r_any_part = 0;
    int fail_1v_minout_first_part = 0;
    int fail_2v_any_pair_first_part = 0;
    int fail_1v_strict_dplus_le2 = 0;
    int count_has_dplus_le2 = 0;

    while (non2ac < 400 && scanned < 60000) {
        Digraph D = random_3inreg_sc(n, rng);
        scanned++;
        uint32_t full = (1u << n) - 1;
        uint32_t a1, a2;
        if (find_2acyclic_partition(D, full, a1, a2)) continue;
        non2ac++;

        int min_dplus = 100, min_r = 0;
        for (int r = 0; r < n; ++r) {
            int dp = __builtin_popcount(D.out[r]);
            if (dp < min_dplus) { min_dplus = dp; min_r = r; }
        }
        if (min_dplus <= 2) count_has_dplus_le2++;

        // Test 1: min_r with first 2-acyclic partition
        uint32_t q1, q2;
        bool ok_minr = false;
        if (find_2acyclic_partition(D, full & ~(1u << min_r), a1, a2)) {
            if (run_lane133_thm1(D, a1, a2, 1u << min_r, q1, q2) ||
                run_lane133_thm1(D, a2, a1, 1u << min_r, q1, q2)) ok_minr = true;
        }
        if (!ok_minr) fail_1v_minout_first_part++;

        // Test 2: ANY r with first 2-acyclic partition (both orders A1,A2 and A2,A1)
        bool ok_any_r = false;
        for (int r = 0; r < n && !ok_any_r; ++r) {
            if (find_2acyclic_partition(D, full & ~(1u << r), a1, a2)) {
                if (run_lane133_thm1(D, a1, a2, 1u << r, q1, q2) ||
                    run_lane133_thm1(D, a2, a1, 1u << r, q1, q2)) ok_any_r = true;
            }
        }
        if (!ok_any_r) fail_1v_any_r_first_part++;

        // Test 3: ANY r with ANY 2-acyclic partition of C - r
        bool ok_any_part = ok_any_r;
        if (!ok_any_part) {
            for (int r = 0; r < n && !ok_any_part; ++r) {
                uint32_t mask = full & ~(1u << r);
                vector<int> verts;
                for (int i = 0; i < n; ++i) if ((mask >> i) & 1u) verts.push_back(i);
                uint32_t half = 1u << (verts.size() - 1);
                for (uint32_t s = 0; s < half && !ok_any_part; ++s) {
                    uint32_t p1 = (1u << verts[0]);
                    for (int i = 1; i < (int)verts.size(); ++i) if ((s >> (i - 1)) & 1u) p1 |= (1u << verts[i]);
                    uint32_t p2 = mask & ~p1;
                    if (is_acyclic(D, p1) && is_acyclic(D, p2)) {
                        if (run_lane133_thm1(D, p1, p2, 1u << r, q1, q2) ||
                            run_lane133_thm1(D, p2, p1, 1u << r, q1, q2)) ok_any_part = true;
                    }
                }
            }
        }
        if (!ok_any_part) fail_1v_any_r_any_part++;

        // Test 4: ANY independent pair {u, v} with first 2-acyclic partition of C - {u,v}
        bool ok_2v = false;
        for (int u = 0; u < n && !ok_2v; ++u) {
            for (int v = u + 1; v < n && !ok_2v; ++v) {
                if (D.has_arc(u, v) || D.has_arc(v, u)) continue;
                uint32_t I = (1u << u) | (1u << v);
                if (find_2acyclic_partition(D, full & ~I, a1, a2)) {
                    if (run_lane133_thm1(D, a1, a2, I, q1, q2) ||
                        run_lane133_thm1(D, a2, a1, I, q1, q2)) ok_2v = true;
                }
            }
        }
        if (!ok_2v) fail_2v_any_pair_first_part++;
    }
    cout << "n=8 non2ac 3-in-reg (scanned=" << scanned << ", non2ac=" << non2ac << "):\n";
    cout << "  has_min_dplus<=2: " << count_has_dplus_le2 << "/" << non2ac << "\n";
    cout << "  fail_1v_minout_first_part: " << fail_1v_minout_first_part << "\n";
    cout << "  fail_1v_any_r_first_part:  " << fail_1v_any_r_first_part << "\n";
    cout << "  fail_1v_any_r_any_part:    " << fail_1v_any_r_any_part << "\n";
    cout << "  fail_2v_any_pair_first:    " << fail_2v_any_pair_first_part << "\n";
    return 0;
}
