#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[20], in[20];
    Digraph(int n=0) : n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    void add(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    bool source_free() const { for (int i = 0; i < n; ++i) if (!in[i]) return false; return true; }
    bool source_free_sub(uint32_t mask) const {
        for (uint32_t t = mask; t; t &= t - 1) if ((in[__builtin_ctz(t)] & mask) == 0) return false;
        return true;
    }
    uint32_t nplus_closed(uint32_t S) const {
        uint32_t r = S; for (uint32_t t = S; t; t &= t - 1) r |= out[__builtin_ctz(t)]; return r;
    }
    uint32_t nplus_open(uint32_t S) const {
        uint32_t r = 0; for (uint32_t t = S; t; t &= t - 1) r |= out[__builtin_ctz(t)]; return r;
    }
    bool has_ok(uint32_t mask) const {
        if (!mask) return true;
        function<bool(uint32_t, uint32_t)> dfs = [&](uint32_t need, uint32_t allow) -> bool {
            if (!need) return true;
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
                if (dfs(need & ~((1u << u) | out[u]), allow & ~((1u << u) | out[u] | in[u]))) return true;
            }
            return false;
        };
        return dfs(mask, mask);
    }
    bool is_2kp() const {
        int N = 1 << n;
        vector<uint8_t> okp(N, 1);
        for (int m = 1; m < N; ++m) {
            bool sub_ok = true;
            for (int i = 0; i < n; ++i) if ((m >> i) & 1) { if (!okp[m ^ (1 << i)]) { sub_ok = false; break; } }
            if (!sub_ok) { okp[m] = 0; continue; }
            if (!has_ok(m)) okp[m] = 0;
        }
        int full = N - 1;
        for (int m = 0; m < N; ++m) if (okp[m] && okp[full ^ m]) return true;
        return false;
    }
    bool is_qk(uint32_t Q) const {
        for (uint32_t t = Q; t; t &= t - 1) if (out[__builtin_ctz(t)] & Q) return false;
        return nplus_closed(nplus_closed(Q)) == ((1u << n) - 1);
    }
    bool is_disj_pc(uint32_t Q1, uint32_t Q2) const {
        return !(Q1 & Q2) && is_qk(Q1) && is_qk(Q2) && ((nplus_closed(Q1) | nplus_closed(Q2)) == ((1u << n) - 1));
    }
    void print_mask(uint32_t m) const {
        cout << "{"; bool f = true;
        for (int i = 0; i < n; ++i) if ((m >> i) & 1u) { if (!f) cout << ","; cout << i; f = false; }
        cout << "}";
    }
    // Check exact parity-cycle-free shift for C1, C2, S
};

int main() {
    mt19937_64 rng(12345);
    int n = 9;
    int found = 0;
    for (int t = 0; t < 20000 && found < 5; ++t) {
        vector<int> col(n);
        col[0] = 4;
        for (int i = 1; i < 5; ++i) col[i] = i - 1;
        for (int i = 5; i < n; ++i) col[i] = rng() % 4;
        Digraph D(n);
        double p = 0.75 + 0.25 * ((double)(rng() % 100) / 100.0);
        int missing = 0;
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                if (col[i] != col[j]) {
                    if (((double)(rng() % 10000) / 10000.0) < p) {
                        if (rng() & 1) D.add(i, j); else D.add(j, i);
                    } else missing++;
                }
        if (!D.source_free() || D.has_ok((1u << n) - 1)) continue;
        if (!D.is_2kp()) {
            found++;
            cout << "=== Non-2-KP 4-col+1v #" << found << " (n=9, missing=" << missing << ") ===\n";
            cout << "Colors: "; for (int i = 0; i < n; ++i) cout << i << ":C" << col[i] << " "; cout << "\n";
            for (int i = 0; i < n; ++i) {
                cout << "  " << i << " -> "; D.print_mask(D.out[i]); cout << "\n";
            }
            uint32_t R2_0 = D.nplus_closed(D.nplus_closed(1u));
            cout << "  0 is local king of N^-[0]? " << ((D.in[0] & R2_0) == D.in[0]) << " | R2(0)="; D.print_mask(R2_0); cout << "\n";
            cout << "  sf(D-0)=" << D.source_free_sub(((1u << n) - 1) ^ 1u) << "\n";
            // Check how many disjoint covering pairs exist, and how many use color classes
            vector<uint32_t> qks;
            uint32_t full = (1u << n) - 1;
            function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t S, uint32_t ban) {
                if (idx == n) { if (D.nplus_closed(D.nplus_closed(S)) == full) qks.push_back(S); return; }
                dfs(idx + 1, S, ban);
                if (!((ban >> idx) & 1u)) dfs(idx + 1, S | (1u << idx), ban | D.out[idx] | D.in[idx]);
            };
            dfs(0, 0, 0);
            int disj_pc = 0, disj_pc_r = 0;
            for (size_t i = 0; i < qks.size(); ++i)
                for (size_t j = i + 1; j < qks.size(); ++j)
                    if (D.is_disj_pc(qks[i], qks[j])) {
                        disj_pc++;
                        if ((qks[i] | qks[j]) & 1u) disj_pc_r++;
                    }
            cout << "  #QKs=" << qks.size() << " #disj_pc=" << disj_pc << " (with_r=" << disj_pc_r << ")\n";
        }
    }
    return 0;
}
