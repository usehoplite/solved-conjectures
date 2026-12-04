#include <bits/stdc++.h>
using namespace std;

struct FastD {
    int n;
    uint32_t out[24], in[24];
    FastD(int n=0) : n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    inline void add(int u, int v) { if (u!=v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    inline void del(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    inline bool has(int u, int v) const { return (out[u] >> v) & 1u; }
    bool source_free() const { for (int i = 0; i < n; ++i) if (!in[i]) return false; return true; }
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
    // Score how many of the 6 ways succeed with r-swap repair (0 = COUNTEREXAMPLE to 6-way r-swap!)
    int count_6way_rswap(const uint32_t C[4]) const {
        int pairs[3][4] = {{0,1,2,3},{0,2,1,3},{0,3,1,2}};
        int ok_ways = 0;
        for (int s = 0; s < 3; ++s) {
            uint32_t A1 = C[pairs[s][0]] | C[pairs[s][1]];
            uint32_t A2 = C[pairs[s][2]] | C[pairs[s][3]];
            for (int d = 0; d < 2; ++d) {
                uint32_t Q1, Q2;
                if (!lane68_pair(d ? A2 : A1, d ? A1 : A2, Q1, Q2)) continue;
                bool ok = is_disj_pc(Q1, Q2);
                if (!ok && (in[0] & Q1) == 0) ok = is_disj_pc(1u | (Q1 & ~out[0]), Q2);
                if (!ok && (in[0] & Q2) == 0) ok = is_disj_pc(Q1, 1u | (Q2 & ~out[0]));
                if (ok) ok_ways++;
            }
        }
        return ok_ways;
    }
    bool is_3split_irred(const uint32_t C[4]) const {
        int pairs[3][4] = {{0,1,2,3},{0,2,1,3},{0,3,1,2}};
        for (int s = 0; s < 3; ++s) {
            uint32_t A1 = C[pairs[s][0]] | C[pairs[s][1]], A2 = C[pairs[s][2]] | C[pairs[s][3]];
            bool to1 = ((out[0]|in[0])&C[pairs[s][0]])==0 || ((out[0]|in[0])&C[pairs[s][1]])==0 || (in[0]&A1)==0 || (out[0]&A1)==0;
            bool to2 = ((out[0]|in[0])&C[pairs[s][2]])==0 || ((out[0]|in[0])&C[pairs[s][3]])==0 || (in[0]&A2)==0 || (out[0]&A2)==0;
            if (to1 || to2) return false;
        }
        return true;
    }
};

int main() {
    mt19937_64 rng(314159);
    cout << "=== Adversarial SA: Trying to Break 6-Way Lane 68 + r-Swap Repair on 4-Colorable + 1v ===\n";
    for (int n = 6; n <= 13; ++n) {
        int fails_all = 0, fails_irred = 0, restarts = 50, steps = 800;
        FastD sample_fail(n);
        bool got_sample = false;
        for (int r = 0; r < restarts; ++r) {
            vector<int> col(n);
            col[0] = 4;
            for (int i = 1; i < n; ++i) col[i] = (i - 1) % 4;
            uint32_t C[4] = {};
            for (int i = 1; i < n; ++i) C[col[i]] |= (1u << i);
            vector<pair<int,int>> slots;
            FastD D(n);
            double p = (r % 2 == 0) ? 0.35 : 0.70;
            bool allow_dig = (r % 4 == 0);
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v)
                    if (col[u] != col[v]) {
                        slots.push_back({u, v});
                        if (((double)(rng() % 10000) / 10000.0) < p) {
                            if (allow_dig && (rng() % 5 == 0)) { D.add(u, v); D.add(v, u); }
                            else if (rng() & 1) D.add(u, v);
                            else D.add(v, u);
                        }
                    }
            for (int v = 0; v < n; ++v) if (D.in[v] == 0) {
                for (auto [u1, u2] : slots) if (u2 == v) { D.add(u1, u2); break; } else if (u1 == v) { D.add(u2, u1); break; }
            }
            int cur = D.count_6way_rswap(C);
            if (cur == 0) {
                fails_all++;
                if (D.is_3split_irred(C)) { fails_irred++; if (!got_sample) { sample_fail = D; got_sample = true; } }
                continue;
            }
            for (int st = 0; st < steps; ++st) {
                int k = rng() % slots.size();
                auto [u, v] = slots[k];
                bool o1 = D.has(u, v), o2 = D.has(v, u);
                int max_s = allow_dig ? 4 : 3;
                int st_c = (o1 ? 1 : 0) + (o2 ? 2 : 0);
                int ch = (st_c + 1 + (rng() % (max_s - 1))) % max_s;
                D.del(u, v); D.del(v, u);
                if (ch & 1) D.add(u, v);
                if (ch & 2) D.add(v, u);
                if (!D.source_free()) { D.del(u,v); D.del(v,u); if(o1)D.add(u,v); if(o2)D.add(v,u); continue; }
                int nxt = D.count_6way_rswap(C);
                if (nxt == 0) {
                    fails_all++;
                    if (D.is_3split_irred(C)) { fails_irred++; if (!got_sample) { sample_fail = D; got_sample = true; } }
                    break;
                }
                if (nxt <= cur || (rng() % 100 < 5)) cur = nxt;
                else { D.del(u,v); D.del(v,u); if(o1)D.add(u,v); if(o2)D.add(v,u); }
            }
        }
        cout << "n=" << n << ": fails_6way_rswap=" << fails_all << "/" << restarts
             << " (of which 3-split-irred=" << fails_irred << ")\n";
    }
    return 0;
}
