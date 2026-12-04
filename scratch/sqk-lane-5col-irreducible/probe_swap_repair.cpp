#include <bits/stdc++.h>
using namespace std;

struct FastD {
    int n;
    uint32_t out[24], in[24];
    FastD(int n=0) : n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    inline void add(int u, int v) { if (u!=v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    bool source_free() const { for (int i = 0; i < n; ++i) if (!in[i]) return false; return true; }
    bool source_free_sub(uint32_t mask) const {
        for (uint32_t t = mask; t; t &= t - 1) if ((in[__builtin_ctz(t)] & mask) == 0) return false;
        return true;
    }
    inline uint32_t nplus_closed(uint32_t S) const {
        uint32_t r = S; for (uint32_t t = S; t; t &= t - 1) r |= out[__builtin_ctz(t)]; return r;
    }
    inline uint32_t nplus_open(uint32_t S) const {
        uint32_t r = 0; for (uint32_t t = S; t; t &= t - 1) r |= out[__builtin_ctz(t)]; return r;
    }
    uint32_t find_out_kernel(uint32_t mask, bool& found) const {
        if (!mask) { found = true; return 0; }
        uint32_t ans = 0;
        function<bool(uint32_t, uint32_t, uint32_t)> dfs = [&](uint32_t need, uint32_t allow, uint32_t cur) -> bool {
            if (!need) { ans = cur; return true; }
            int bv = -1, bd = 100;
            for (uint32_t t = need; t; t &= t - 1) {
                int v = __builtin_ctz(t);
                uint32_t doms = ((1u << v) | in[v]) & allow;
                int d = __builtin_popcount(doms);
                if (d == 0) return false;
                if (d < bd) { bd = d; bv = v; if (d == 1) break; }
            }
            for (uint32_t doms = ((1u << bv) | in[bv]) & allow; doms; doms &= doms - 1) {
                int u = __builtin_ctz(doms);
                if (dfs(need & ~((1u << u) | out[u]), allow & ~((1u << u) | out[u] | in[u]), cur | (1u << u))) return true;
            }
            return false;
        };
        found = dfs(mask, mask, 0);
        return ans;
    }
    bool is_qk(uint32_t Q) const {
        for (uint32_t t = Q; t; t &= t - 1) if (out[__builtin_ctz(t)] & Q) return false;
        return nplus_closed(nplus_closed(Q)) == ((1u << n) - 1);
    }
    bool is_disj_pc(uint32_t Q1, uint32_t Q2) const {
        return !(Q1 & Q2) && is_qk(Q1) && is_qk(Q2) && ((nplus_closed(Q1) | nplus_closed(Q2)) == ((1u << n) - 1));
    }
    bool lane68_pair(uint32_t A1, uint32_t A2, uint32_t& Q1, uint32_t& Q2) const {
        uint32_t S = A2 & ~nplus_open(A1);
        uint32_t tA1 = A1 | S, tA2 = A2 & ~S;
        uint32_t U = tA1 & ~nplus_open(tA2);
        bool ok;
        uint32_t KU = find_out_kernel(U, ok); if (!ok) return false;
        uint32_t A2p = tA2 & ~nplus_open(KU);
        uint32_t K2p = find_out_kernel(A2p, ok); if (!ok) return false;
        Q1 = KU | K2p;
        uint32_t B1 = tA1 & ~KU;
        uint32_t Y = tA2 & ~nplus_open(B1);
        uint32_t KY = find_out_kernel(Y, ok); if (!ok) return false;
        uint32_t B1p = B1 & ~nplus_open(KY);
        uint32_t KB1p = find_out_kernel(B1p, ok); if (!ok) return false;
        Q2 = KY | KB1p;
        return true;
    }
    bool swap_repair_pair(uint32_t Q1, uint32_t Q2, int r) const {
        if (is_disj_pc(Q1, Q2)) return true;
        uint32_t rbit = 1u << r;
        if ((in[r] & Q1) == 0) {
            uint32_t tQ1 = rbit | (Q1 & ~out[r]);
            if (is_disj_pc(tQ1, Q2)) return true;
        }
        if ((in[r] & Q2) == 0) {
            uint32_t tQ2 = rbit | (Q2 & ~out[r]);
            if (is_disj_pc(Q1, tQ2)) return true;
        }
        return false;
    }
};

int main() {
    mt19937_64 rng(777);
    cout << "=== 6-Way Lane 68 + r-Swap Repair on 4-Colorable + 1v (ALL sf instances incl. non-sf(D-r)!) ===\n";
    for (int n = 6; n <= 12; ++n) {
        int total = 0, direct_ok = 0, swap_ok = 0, sf_Dr = 0, sf_Dr_swap_ok = 0;
        for (int t = 0; t < 25000; ++t) {
            vector<int> col(n);
            col[0] = 4;
            for (int i = 1; i < 5; ++i) col[i] = i - 1;
            for (int i = 5; i < n; ++i) col[i] = rng() % 4;
            FastD D(n);
            double p = 0.50 + 0.45 * ((double)(rng() % 100) / 100.0);
            int allow_dig = (t % 3 == 0);
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (col[i] != col[j] && ((double)(rng() % 10000) / 10000.0) < p) {
                        if (allow_dig && (rng() % 5 == 0)) { D.add(i, j); D.add(j, i); }
                        else if (rng() & 1) D.add(i, j);
                        else D.add(j, i);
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
            bool has_ok; D.find_out_kernel((1u << n) - 1, has_ok);
            if (has_ok) continue;
            total++;
            bool is_sf_Dr = D.source_free_sub(((1u << n) - 1) ^ 1u);
            if (is_sf_Dr) sf_Dr++;
            bool ok_dir = false, ok_sw = false;
            for (int s = 0; s < 3 && !ok_dir; ++s) {
                uint32_t A1 = C[pairs[s][0]] | C[pairs[s][1]], A2 = C[pairs[s][2]] | C[pairs[s][3]];
                for (int d = 0; d < 2 && !ok_dir; ++d) {
                    uint32_t Q1, Q2;
                    if (D.lane68_pair(d ? A2 : A1, d ? A1 : A2, Q1, Q2)) {
                        if (D.is_disj_pc(Q1, Q2)) { ok_dir = true; ok_sw = true; }
                        else if (D.swap_repair_pair(Q1, Q2, 0)) ok_sw = true;
                    }
                }
            }
            if (ok_dir) direct_ok++;
            if (ok_sw) swap_ok++;
            if (is_sf_Dr && ok_sw) sf_Dr_swap_ok++;
        }
        cout << "n=" << n << ": total_hard=" << total
             << " direct_6way=" << direct_ok << " +r_swap=" << swap_ok
             << " | sf(D-r)=" << sf_Dr << " sf+r_swap=" << sf_Dr_swap_ok << "\n";
    }
    return 0;
}
