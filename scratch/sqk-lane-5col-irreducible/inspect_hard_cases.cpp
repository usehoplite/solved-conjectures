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
    vector<uint32_t> all_qks() const {
        uint32_t full = (1u << n) - 1;
        vector<uint32_t> res;
        function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t S, uint32_t banned) {
            if (idx == n) {
                uint32_t d1 = nplus_closed(S);
                if (nplus_closed(d1) == full) res.push_back(S);
                return;
            }
            dfs(idx + 1, S, banned);
            if (!((banned >> idx) & 1u)) dfs(idx + 1, S | (1u << idx), banned | out[idx] | in[idx]);
        };
        dfs(0, 0, 0);
        return res;
    }
    void print_mask(uint32_t m) const {
        cout << "{";
        bool first = true;
        for (int i = 0; i < n; ++i) if ((m >> i) & 1u) { if (!first) cout << ","; cout << i; first = false; }
        cout << "}";
    }
};

int main() {
    mt19937_64 rng(777);
    // Reproduce the n=7 failure from Check 1
    int n = 7;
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
        bool ok_any = false;
        for (int s = 0; s < 3 && !ok_any; ++s) {
            uint32_t A1 = C[pairs[s][0]] | C[pairs[s][1]], A2 = C[pairs[s][2]] | C[pairs[s][3]];
            if (D.lane68_any_kernel_lifts(A1, A2) || D.lane68_any_kernel_lifts(A2, A1)) ok_any = true;
        }
        if (!ok_any) {
            cout << "=== FOUND n=7 6-way Lane 68 Lift Failure (t=" << t << ") ===\n";
            cout << "Colors: "; for (int i = 0; i < n; ++i) cout << i << ":C" << col[i] << " "; cout << "\n";
            for (int i = 0; i < n; ++i) {
                cout << "  " << i << " -> "; D.print_mask(D.out[i]); cout << "\n";
            }
            auto qks = D.all_qks();
            cout << "All QKs (" << qks.size() << "): ";
            for (auto q : qks) { D.print_mask(q); cout << " "; } cout << "\n";
            cout << "Disjoint covering pairs:\n";
            for (size_t i = 0; i < qks.size(); ++i)
                for (size_t j = i + 1; j < qks.size(); ++j)
                    if (D.is_disj_pc(qks[i], qks[j])) {
                        cout << "  "; D.print_mask(qks[i]); cout << " & "; D.print_mask(qks[j]); cout << "\n";
                    }
            break;
        }
    }
    return 0;
}
