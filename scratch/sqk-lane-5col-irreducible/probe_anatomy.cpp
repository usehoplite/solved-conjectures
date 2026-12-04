#include <bits/stdc++.h>
using namespace std;

struct FastD {
    int n;
    uint32_t out[32], in[32];
    FastD(int n=0) : n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    inline void add(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    inline bool has(int u, int v) const { return (out[u] >> v) & 1u; }
    bool source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    bool source_free_sub(uint32_t mask) const {
        uint32_t t = mask;
        while (t) { int v = __builtin_ctz(t); t &= t - 1; if ((in[v] & mask) == 0) return false; }
        return true;
    }
    inline uint32_t nplus_closed(uint32_t S) const {
        uint32_t res = S, t = S;
        while (t) { int u = __builtin_ctz(t); res |= out[u]; t &= t - 1; }
        return res;
    }
    inline uint32_t nplus_open(uint32_t S) const {
        uint32_t res = 0, t = S;
        while (t) { int u = __builtin_ctz(t); res |= out[u]; t &= t - 1; }
        return res;
    }
    // Enumerate ALL out-kernels of D[mask] (up to cap)
    vector<uint32_t> all_out_kernels(uint32_t mask, int cap = 64) const {
        vector<uint32_t> res;
        if (mask == 0) { res.push_back(0); return res; }
        function<void(uint32_t, uint32_t, uint32_t)> dfs = [&](uint32_t needed, uint32_t allowed, uint32_t cur) {
            if ((int)res.size() >= cap) return;
            if (needed == 0) { res.push_back(cur); return; }
            int bv = -1, bd = 100;
            uint32_t t = needed;
            while (t) {
                int v = __builtin_ctz(t); t &= t - 1;
                uint32_t doms = ((1u << v) | in[v]) & allowed;
                int d = __builtin_popcount(doms);
                if (d == 0) return;
                if (d < bd) { bd = d; bv = v; if (d == 1) break; }
            }
            uint32_t doms = ((1u << bv) | in[bv]) & allowed;
            while (doms) {
                int u = __builtin_ctz(doms); doms &= doms - 1;
                uint32_t nn = needed & ~((1u << u) | out[u]);
                uint32_t na = allowed & ~((1u << u) | out[u] | in[u]);
                dfs(nn, na, cur | (1u << u));
            }
        };
        dfs(mask, mask, 0);
        return res;
    }
    bool has_out_kernel(uint32_t mask) const { return !all_out_kernels(mask, 1).empty(); }
    bool is_qk(uint32_t Q) const {
        uint32_t t = Q;
        while (t) { int u = __builtin_ctz(t); t &= t - 1; if (out[u] & Q) return false; }
        uint32_t d1 = nplus_closed(Q);
        return nplus_closed(d1) == ((1u << n) - 1);
    }
    bool is_disj_pc(uint32_t Q1, uint32_t Q2) const {
        if (Q1 & Q2) return false;
        if (!is_qk(Q1) || !is_qk(Q2)) return false;
        return (nplus_closed(Q1) | nplus_closed(Q2)) == ((1u << n) - 1);
    }
    // Check if ANY choice of out-kernels in Lane 68 on (A1, A2) lifts directly to D
    bool lane68_any_kernel_lifts(uint32_t A1, uint32_t A2) const {
        uint32_t S = A2 & ~nplus_open(A1);
        uint32_t tA1 = A1 | S;
        uint32_t tA2 = A2 & ~S;
        uint32_t U = tA1 & ~nplus_open(tA2);
        auto KUs = all_out_kernels(U, 32);
        for (uint32_t KU : KUs) {
            uint32_t A2p = tA2 & ~nplus_open(KU);
            auto K2ps = all_out_kernels(A2p, 32);
            uint32_t B1 = tA1 & ~KU;
            uint32_t Y = tA2 & ~nplus_open(B1);
            auto KYs = all_out_kernels(Y, 32);
            for (uint32_t K2p : K2ps) {
                uint32_t Q1 = KU | K2p;
                if (!is_qk(Q1)) continue;
                for (uint32_t KY : KYs) {
                    uint32_t B1p = B1 & ~nplus_open(KY);
                    auto KB1ps = all_out_kernels(B1p, 32);
                    for (uint32_t KB1p : KB1ps) {
                        uint32_t Q2 = KY | KB1p;
                        if (is_disj_pc(Q1, Q2)) return true;
                    }
                }
            }
        }
        return false;
    }
    bool is_okp(uint32_t mask) const {
        int verts[32], k = 0;
        for (int i = 0; i < n; ++i) if ((mask >> i) & 1u) verts[k++] = i;
        if (k > 14) return false;
        for (int sub = 1; sub < (1 << k); ++sub) {
            uint32_t m = 0;
            for (int j = 0; j < k; ++j) if ((sub >> j) & 1) m |= (1u << verts[j]);
            if (!has_out_kernel(m)) return false;
        }
        return true;
    }
    // Check if D is 2-KP at all (for n<=10, try all partitions? Too slow. Try all 15 splits + seq_OKP)
    bool reduces_seq_okp(const vector<int>& col) const {
        uint32_t C[5] = {};
        for (int i = 0; i < n; ++i) C[col[i]] |= (1u << i);
        for (int m = 0; m < 5; ++m) {
            int rem[4], idx = 0;
            for (int c = 0; c < 5; ++c) if (c != m) rem[idx++] = c;
            int pairs[3][4] = {{rem[0],rem[1],rem[2],rem[3]},{rem[0],rem[2],rem[1],rem[3]},{rem[0],rem[3],rem[1],rem[2]}};
            for (int p = 0; p < 3; ++p) {
                uint32_t A1 = C[pairs[p][0]] | C[pairs[p][1]];
                uint32_t A2 = C[pairs[p][2]] | C[pairs[p][3]];
                uint32_t R = C[m];
                bool prog = true;
                while (prog && R) {
                    prog = false;
                    uint32_t t = R;
                    while (t) {
                        int x = __builtin_ctz(t); t &= t - 1;
                        if (is_okp(A1 | (1u << x))) { A1 |= (1u << x); R &= ~(1u << x); prog = true; }
                        else if (is_okp(A2 | (1u << x))) { A2 |= (1u << x); R &= ~(1u << x); prog = true; }
                    }
                }
                if (R == 0) return true;
            }
        }
        return false;
    }
};

int main() {
    mt19937_64 rng(777);
    cout << "=== Check 1: All-Kernels 6-Way Lane 68 Lift on 4-Colorable + 1v (ok=0, 3-split-irred, sf(D-r)) ===\n";
    for (int n = 7; n <= 11; ++n) {
        int sf_Dr = 0, first_k_ok = 0, any_k_ok = 0;
        for (int t = 0; t < 20000; ++t) {
            vector<int> col(n);
            col[0] = 4;
            for (int i = 1; i < 5; ++i) col[i] = i - 1;
            for (int i = 5; i < n; ++i) col[i] = rng() % 4;
            FastD D(n);
            double p = 0.60 + 0.35 * ((double)(rng() % 100) / 100.0);
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (col[i] != col[j] && ((double)(rng() % 10000) / 10000.0) < p) {
                        if (rng() & 1) D.add(i, j); else D.add(j, i);
                    }
            if (!D.source_free()) continue;
            uint32_t C[4] = {};
            for (int i = 1; i < n; ++i) C[col[i]] |= (1u << i);
            int pairs[3][4] = {{0,1,2,3},{0,2,1,3},{0,3,1,2}};
            bool irred = true;
            for (int s = 0; s < 3; ++s) {
                uint32_t A1 = C[pairs[s][0]] | C[pairs[s][1]], A2 = C[pairs[s][2]] | C[pairs[s][3]];
                bool to1 = ((D.out[0]|D.in[0])&C[pairs[s][0]])==0 || ((D.out[0]|D.in[0])&C[pairs[s][1]])==0 || (D.in[0]&A1)==0 || (D.out[0]&A1)==0;
                bool to2 = ((D.out[0]|D.in[0])&C[pairs[s][2]])==0 || ((D.out[0]|D.in[0])&C[pairs[s][3]])==0 || (D.in[0]&A2)==0 || (D.out[0]&A2)==0;
                if (to1 || to2) { irred = false; break; }
            }
            if (!irred) continue;
            if (D.has_out_kernel((1u << n) - 1)) continue;
            if (!D.source_free_sub(((1u << n) - 1) ^ 1u)) continue;
            sf_Dr++;
            bool ok_any = false;
            for (int s = 0; s < 3 && !ok_any; ++s) {
                uint32_t A1 = C[pairs[s][0]] | C[pairs[s][1]], A2 = C[pairs[s][2]] | C[pairs[s][3]];
                if (D.lane68_any_kernel_lifts(A1, A2) || D.lane68_any_kernel_lifts(A2, A1)) ok_any = true;
            }
            if (ok_any) any_k_ok++;
            else {
                cout << "  ALL-KERNELS 6-WAY LIFT FAILED at n=" << n << "! d-(0)=" << __builtin_popcount(D.in[0])
                     << " d+(0)=" << __builtin_popcount(D.out[0]) << "\n";
            }
        }
        cout << "n=" << n << ": sf_Dr=" << sf_Dr << " any_kernel_6way_lift=" << any_k_ok << "\n";
    }

    cout << "\n=== Check 2: Search for seq_OKP-irreducible non-complete 5-colorable (ok=0, n=7..10) ===\n";
    for (int n = 7; n <= 10; ++n) {
        int noncomp_nook = 0, seq_okp_irred = 0;
        int trials = (n <= 9 ? 50000 : 15000);
        for (int t = 0; t < trials; ++t) {
            vector<int> col(n);
            for (int i = 0; i < 5; ++i) col[i] = i;
            for (int i = 5; i < n; ++i) col[i] = rng() % 5;
            FastD D(n);
            double p = 0.65 + 0.30 * ((double)(rng() % 100) / 100.0);
            int missing = 0;
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (col[i] != col[j]) {
                        if (((double)(rng() % 10000) / 10000.0) < p) {
                            if (rng() & 1) D.add(i, j); else D.add(j, i);
                        } else missing++;
                    }
            if (missing == 0 || !D.source_free()) continue;
            if (D.has_out_kernel((1u << n) - 1)) continue;
            // Check 15-split-irred first (fast filter)
            uint32_t C[5] = {};
            for (int i = 0; i < n; ++i) C[col[i]] |= (1u << i);
            bool irred15 = true;
            for (int m = 0; m < 5 && irred15; ++m) {
                int rem[4], idx = 0;
                for (int c = 0; c < 5; ++c) if (c != m) rem[idx++] = c;
                int pairs[3][4] = {{rem[0],rem[1],rem[2],rem[3]},{rem[0],rem[2],rem[1],rem[3]},{rem[0],rem[3],rem[1],rem[2]}};
                for (int pp = 0; pp < 3; ++pp) {
                    uint32_t A1 = C[pairs[pp][0]] | C[pairs[pp][1]], A2 = C[pairs[pp][2]] | C[pairs[pp][3]];
                    bool all_sh = true;
                    uint32_t tt = C[m];
                    while (tt) {
                        int x = __builtin_ctz(tt); tt &= tt - 1;
                        uint32_t nb = D.out[x] | D.in[x];
                        bool to1 = ((nb & C[pairs[pp][0]]) == 0) || ((nb & C[pairs[pp][1]]) == 0) || ((D.in[x] & A1) == 0) || ((D.out[x] & A1) == 0);
                        bool to2 = ((nb & C[pairs[pp][2]]) == 0) || ((nb & C[pairs[pp][3]]) == 0) || ((D.in[x] & A2) == 0) || ((D.out[x] & A2) == 0);
                        if (!to1 && !to2) { all_sh = false; break; }
                    }
                    if (all_sh) { irred15 = false; break; }
                }
            }
            if (!irred15) continue;
            noncomp_nook++;
            if (!D.reduces_seq_okp(col)) {
                seq_okp_irred++;
                if (seq_okp_irred == 1) {
                    cout << "  FOUND seq_OKP-irred noncomp ok=0 at n=" << n << " missing=" << missing << "!\n";
                }
            }
        }
        cout << "n=" << n << ": noncomp+15irred+nook=" << noncomp_nook << " seq_okp_irred=" << seq_okp_irred << "\n";
    }
    return 0;
}
