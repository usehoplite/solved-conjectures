#include <algorithm>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    uint32_t out[20];
    uint32_t in[20];
    Digraph(int n_ = 0) : n(n_) {
        for (int i = 0; i < 20; i++) out[i] = in[i] = 0;
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    uint32_t out_of(uint32_t S) const {
        uint32_t res = 0, tmp = S;
        while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; res |= out[u]; }
        return res;
    }
    uint32_t closed_out(uint32_t S) const { return S | out_of(S); }
    bool is_qk(uint32_t Q) const {
        uint32_t tmp = Q, n1 = Q;
        while (tmp) {
            int u = __builtin_ctz(tmp); tmp &= tmp - 1;
            if (out[u] & Q) return false;
            n1 |= out[u];
        }
        uint32_t n2 = n1 | out_of(n1 & ~Q);
        return n2 == ((1u << n) - 1u);
    }
};

// Find an out-kernel of an OKP induced subdigraph (exact backtracking)
uint32_t find_ok(const Digraph& D, uint32_t mask) {
    if (mask == 0) return 0;
    int verts[20], k = 0;
    for (int i = 0; i < D.n; i++) if ((mask >> i) & 1u) verts[k++] = i;
    uint32_t ans = 0;
    auto rec = [&](auto& self, int idx, uint32_t K, uint32_t cov, uint32_t forb) -> bool {
        if (cov == mask) { ans = K; return true; }
        if (idx == k) return false;
        int v = verts[idx];
        if (!((forb >> v) & 1u)) {
            uint32_t nforb = forb | D.out[v] | D.in[v] | (1u << v);
            if (self(self, idx + 1, K | (1u << v), cov | (1u << v) | (D.out[v] & mask), nforb)) return true;
        }
        return self(self, idx + 1, K, cov, forb);
    };
    rec(rec, 0, 0, 0, 0);
    return ans;
}

int main() {
    mt19937 rng(42);
    int tested = 0;
    int q1_fail = 0, q2_fail_H = 0, q2_fail_A3 = 0, q2_fail_R1 = 0, both_ok = 0;

    for (int trial = 0; trial < 20000; trial++) {
        int n = 5 + (trial % 8); // 5..12
        int nH = 3 + (rng() % (n - 3));
        int n1 = 1 + (rng() % (nH - 1));
        Digraph D(n);
        bool digons = (trial % 2 == 0);
        // Acyclic A1=[0,n1), A2=[n1,nH), A3=[nH,n)
        for (int u = 0; u < n; u++) {
            for (int v = u + 1; v < n; v++) {
                int cu = (u < n1 ? 0 : (u < nH ? 1 : 2));
                int cv = (v < n1 ? 0 : (v < nH ? 1 : 2));
                if (rng() % 3 != 0) continue;
                if (cu == cv) D.add_arc(u, v);
                else {
                    int r = rng() % (digons ? 3 : 2);
                    if (r == 0) D.add_arc(u, v);
                    else if (r == 1) D.add_arc(v, u);
                    else { D.add_arc(u, v); D.add_arc(v, u); }
                }
            }
        }
        uint32_t A1 = (1u << n1) - 1u;
        uint32_t A2 = ((1u << nH) - 1u) ^ A1;
        uint32_t A3 = ((1u << n) - 1u) ^ ((1u << nH) - 1u);
        uint32_t mH = A1 | A2;

        bool h_sf = true;
        for (int i = 0; i < nH; i++) if ((D.in[i] & mH) == 0) { h_sf = false; break; }
        if (!h_sf || !D.is_source_free()) continue;
        tested++;

        // Shift inside H: X = A2 \ N+_H(A1)
        uint32_t X = A2 & ~D.out_of(A1);
        uint32_t tA1 = A1 | X;
        uint32_t tA2 = A2 & ~X;

        // Q1*
        uint32_t K2 = find_ok(D, tA2);
        uint32_t U = tA1 & ~D.out_of(K2);
        uint32_t R1_set = A3 & ~D.out_of(U | K2);
        uint32_t R1 = find_ok(D, R1_set);
        uint32_t KU = find_ok(D, U & ~D.out_of(R1));
        uint32_t K2s = K2 & ~D.out_of(R1 | KU);
        uint32_t Q1 = R1 | KU | K2s;

        // Q2**
        uint32_t B1 = tA1 & ~KU;
        uint32_t Y0 = tA2 & ~D.out_of(B1);
        uint32_t R2_set = (A3 & ~R1) & ~D.out_of(Y0 | B1);
        uint32_t R2 = find_ok(D, R2_set);
        uint32_t KY0 = find_ok(D, Y0 & ~D.out_of(R2));
        uint32_t KB1 = find_ok(D, B1 & ~D.out_of(R2 | KY0));
        uint32_t Q2 = R2 | KY0 | KB1;

        bool ok1 = D.is_qk(Q1);
        bool ok2 = D.is_qk(Q2);
        bool disj = ((Q1 & Q2) == 0);
        if (!ok1) q1_fail++;
        if (ok1 && ok2 && disj) both_ok++;
        else if (ok1 && !ok2) {
            uint32_t n1_2 = D.closed_out(Q2);
            uint32_t n2_2 = n1_2 | D.out_of(n1_2);
            uint32_t miss = ((1u << n) - 1u) & ~n2_2;
            if (miss & mH) q2_fail_H++;
            if (miss & R1) q2_fail_R1++;
            if (miss & (A3 & ~R1)) q2_fail_A3++;
        }
    }
    cout << "Tested=" << tested << " both_ok=" << both_ok
         << " q1_fail=" << q1_fail
         << " q2_fail_H=" << q2_fail_H
         << " q2_fail_R1=" << q2_fail_R1
         << " q2_fail_A3_other=" << q2_fail_A3 << "\n";
    return 0;
}
