#include <bits/stdc++.h>
using namespace std;

struct FastD {
    int n;
    uint32_t out[32], in[32];
    FastD(int n=0) : n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    inline void add(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    inline void del(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    inline bool has(int u, int v) const { return (out[u] >> v) & 1u; }
    bool source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    bool source_free_sub(uint32_t mask) const {
        for (uint32_t t = mask; t; t &= t - 1) {
            int v = __builtin_ctz(t);
            if ((in[v] & mask) == 0) return false;
        }
        return true;
    }
    inline uint32_t nplus_closed(uint32_t S) const {
        uint32_t res = S;
        for (uint32_t t = S; t; t &= t - 1) res |= out[__builtin_ctz(t)];
        return res;
    }
    inline uint32_t nplus_open(uint32_t S) const {
        uint32_t res = 0;
        for (uint32_t t = S; t; t &= t - 1) res |= out[__builtin_ctz(t)];
        return res;
    }
    uint32_t find_out_kernel(uint32_t mask, bool& found) const {
        if (mask == 0) { found = true; return 0; }
        uint32_t ans = 0;
        function<bool(uint32_t, uint32_t, uint32_t)> dfs = [&](uint32_t needed, uint32_t allowed, uint32_t cur) -> bool {
            if (needed == 0) { ans = cur; return true; }
            int bv = -1, bd = 100;
            for (uint32_t t = needed; t; t &= t - 1) {
                int v = __builtin_ctz(t);
                uint32_t doms = ((1u << v) | in[v]) & allowed;
                int d = __builtin_popcount(doms);
                if (d == 0) return false;
                if (d < bd) { bd = d; bv = v; if (d == 1) break; }
            }
            for (uint32_t doms = ((1u << bv) | in[bv]) & allowed; doms; doms &= doms - 1) {
                int u = __builtin_ctz(doms);
                if (dfs(needed & ~((1u << u) | out[u]), allowed & ~((1u << u) | out[u] | in[u]), cur | (1u << u))) return true;
            }
            return false;
        };
        found = dfs(mask, mask, 0);
        return ans;
    }
    bool is_qk(uint32_t Q) const {
        for (uint32_t t = Q; t; t &= t - 1) if (out[__builtin_ctz(t)] & Q) return false;
        uint32_t d1 = nplus_closed(Q);
        return nplus_closed(d1) == ((1u << n) - 1);
    }
    bool is_disj_pc(uint32_t Q1, uint32_t Q2) const {
        if (Q1 & Q2) return false;
        return is_qk(Q1) && is_qk(Q2) && ((nplus_closed(Q1) | nplus_closed(Q2)) == ((1u << n) - 1));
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
    // Greedy repair of Q with independent set R: add any r in R not in N^+[Q] U N^-(Q)
    uint32_t greedy_repair(uint32_t Q, uint32_t R) const {
        uint32_t bad = nplus_closed(Q);
        for (uint32_t t = Q; t; t &= t - 1) bad |= in[__builtin_ctz(t)];
        uint32_t addable = R & ~bad;
        return Q | addable;
    }
    bool is_15_split_irred(const uint32_t C[5]) const {
        for (int m = 0; m < 5; ++m) {
            int rem[4], idx = 0;
            for (int c = 0; c < 5; ++c) if (c != m) rem[idx++] = c;
            int pairs[3][4] = {{rem[0],rem[1],rem[2],rem[3]},{rem[0],rem[2],rem[1],rem[3]},{rem[0],rem[3],rem[1],rem[2]}};
            for (int p = 0; p < 3; ++p) {
                uint32_t A1 = C[pairs[p][0]] | C[pairs[p][1]], A2 = C[pairs[p][2]] | C[pairs[p][3]];
                bool all_sh = true;
                for (uint32_t t = C[m]; t; t &= t - 1) {
                    int x = __builtin_ctz(t);
                    uint32_t nb = out[x] | in[x];
                    bool to1 = ((nb & C[pairs[p][0]]) == 0) || ((nb & C[pairs[p][1]]) == 0) || ((in[x] & A1) == 0) || ((out[x] & A1) == 0);
                    bool to2 = ((nb & C[pairs[p][2]]) == 0) || ((nb & C[pairs[p][3]]) == 0) || ((in[x] & A2) == 0) || ((out[x] & A2) == 0);
                    if (!to1 && !to2) { all_sh = false; break; }
                }
                if (all_sh) return false;
            }
        }
        return true;
    }
};

int main() {
    mt19937_64 rng(2026);
    cout << "=== Part 1: 30-Way 2-KP-Lift & Greedy R-Repair + Extended Class-Dom on 15-Split-Irreducible 5-Col (ok=0, non-complete) ===\n";
    for (int n = 8; n <= 13; ++n) {
        int zoo = 0, direct_lift = 0, repaired_lift = 0, class_or_bip_pair = 0, combined = 0;
        int trials = (n <= 10 ? 35000 : 15000);
        for (int t = 0; t < trials; ++t) {
            vector<int> col(n);
            for (int i = 0; i < 5; ++i) col[i] = i;
            for (int i = 5; i < n; ++i) col[i] = rng() % 5;
            FastD D(n);
            double p = 0.55 + 0.40 * ((double)(rng() % 100) / 100.0);
            int allow_dig = (t % 3 == 0);
            int missing = 0;
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (col[i] != col[j]) {
                        if (((double)(rng() % 10000) / 10000.0) < p) {
                            if (allow_dig && (rng() % 5 == 0)) { D.add(i, j); D.add(j, i); }
                            else if (rng() & 1) D.add(i, j);
                            else D.add(j, i);
                        } else missing++;
                    }
            if (missing == 0 || !D.source_free()) continue;
            uint32_t C[5] = {};
            for (int i = 0; i < n; ++i) C[col[i]] |= (1u << i);
            if (!D.is_15_split_irred(C)) continue;
            bool has_ok; D.find_out_kernel((1u << n) - 1, has_ok);
            if (has_ok) continue;
            zoo++;

            // 1. Try 30-way Lane 68 lift from D - C[m]
            bool ok_dir = false, ok_rep = false;
            for (int m = 0; m < 5 && !ok_dir; ++m) {
                uint32_t mask = ((1u << n) - 1) ^ C[m];
                if (!D.source_free_sub(mask)) continue;
                int rem[4], idx = 0;
                for (int c = 0; c < 5; ++c) if (c != m) rem[idx++] = c;
                int pairs[3][4] = {{rem[0],rem[1],rem[2],rem[3]},{rem[0],rem[2],rem[1],rem[3]},{rem[0],rem[3],rem[1],rem[2]}};
                for (int sp = 0; sp < 3 && !ok_dir; ++sp) {
                    uint32_t A1 = C[pairs[sp][0]] | C[pairs[sp][1]];
                    uint32_t A2 = C[pairs[sp][2]] | C[pairs[sp][3]];
                    for (int d = 0; d < 2 && !ok_dir; ++d) {
                        uint32_t Q1, Q2;
                        if (D.lane68_pair(d ? A2 : A1, d ? A1 : A2, Q1, Q2)) {
                            if (D.is_disj_pc(Q1, Q2)) { ok_dir = true; ok_rep = true; }
                            else {
                                uint32_t R1 = D.greedy_repair(Q1, C[m]);
                                uint32_t R2 = D.greedy_repair(Q2, C[m]);
                                if (D.is_disj_pc(R1, Q2) || D.is_disj_pc(Q1, R2) || D.is_disj_pc(R1, R2 & ~R1)) {
                                    ok_rep = true;
                                }
                            }
                        }
                    }
                }
            }
            if (ok_dir) direct_lift++;
            if (ok_rep) repaired_lift++;

            // 2. Collect all singleton-class QKs C[i] AND bipartite-pair-kernel QKs K(C[i]|C[j])
            vector<uint32_t> struct_qks;
            for (int i = 0; i < 5; ++i) if (D.is_qk(C[i])) struct_qks.push_back(C[i]);
            for (int i = 0; i < 5; ++i)
                for (int j = i + 1; j < 5; ++j) {
                    bool ok;
                    uint32_t K = D.find_out_kernel(C[i] | C[j], ok);
                    if (ok && D.is_qk(K)) struct_qks.push_back(K);
                }
            bool ok_struct = false;
            for (size_t i = 0; i < struct_qks.size() && !ok_struct; ++i)
                for (size_t j = i + 1; j < struct_qks.size() && !ok_struct; ++j)
                    if (D.is_disj_pc(struct_qks[i], struct_qks[j])) ok_struct = true;
            if (ok_struct) class_or_bip_pair++;
            if (ok_rep || ok_struct) combined++;
        }
        cout << "n=" << n << ": zoo=" << zoo
             << " direct_30way=" << direct_lift
             << " +greedy_rep=" << repaired_lift
             << " class_or_bip=" << class_or_bip_pair
             << " combined=" << combined << "\n";
    }

    cout << "\n=== Part 2: Bipartite + Acyclic + IS SA at n=16, 17, 18 ===\n";
    for (int n : {16, 17, 18}) {
        int restarts = 12, steps = 350;
        int ce = 0, best_cov = n + 1, min_pairs = 1e9;
        for (int r = 0; r < restarts; ++r) {
            int szI = 1 + (rng() % 3);
            int rem = n - szI;
            int szA = rem / 2 + 1;
            int szB = rem - szA;
            int szB0 = szB / 2, szB1 = szB - szB0;
            vector<int> grp(n);
            int idx = 0;
            for (int i = 0; i < szB0; ++i) grp[idx++] = 0;
            for (int i = 0; i < szB1; ++i) grp[idx++] = 1;
            for (int i = 0; i < szA; ++i) grp[idx++] = 2;
            for (int i = 0; i < szI; ++i) grp[idx++] = 3;
            vector<pair<int,int>> slots;
            vector<bool> fwd_only;
            FastD D(n);
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v) {
                    if (grp[u] == 3 && grp[v] == 3) continue;
                    if (grp[u] == 0 && grp[v] == 0) continue;
                    if (grp[u] == 1 && grp[v] == 1) continue;
                    bool fo = (grp[u] == 2 && grp[v] == 2);
                    slots.push_back({u, v});
                    fwd_only.push_back(fo);
                    if (fo) { if ((rng() % 100) < 85) D.add(u, v); }
                    else if ((rng() % 100) < 92) { if (rng() & 1) D.add(u, v); else D.add(v, u); }
                }
            for (int v = 0; v < n; ++v) if (D.in[v] == 0) {
                for (size_t k = 0; k < slots.size(); ++k) {
                    auto [u1, u2] = slots[k];
                    if (u2 == v) { D.add(u1, u2); break; }
                    if (u1 == v && !fwd_only[k]) { D.add(u2, u1); break; }
                }
            }
            if (!D.source_free()) continue;
            auto eval_d = [&](const FastD& G) -> pair<int,int> {
                uint32_t full = (1u << n) - 1;
                vector<pair<uint32_t,uint32_t>> qks;
                qks.reserve(512);
                function<void(int, uint32_t, uint32_t)> dfs = [&](int id, uint32_t S, uint32_t ban) {
                    if (qks.size() > 2500) return;
                    if (id == n) {
                        uint32_t d1 = G.nplus_closed(S);
                        if (G.nplus_closed(d1) == full) qks.push_back({S, d1});
                        return;
                    }
                    dfs(id + 1, S, ban);
                    if (!((ban >> id) & 1u)) dfs(id + 1, S | (1u << id), ban | G.out[id] | G.in[id]);
                };
                dfs(0, 0, 0);
                int best = 0, pairs = 0;
                for (size_t i = 0; i < qks.size(); ++i)
                    for (size_t j = i + 1; j < qks.size(); ++j) {
                        if (qks[i].first & qks[j].first) continue;
                        int c = __builtin_popcount(qks[i].second | qks[j].second);
                        if (c > best) best = c;
                        if (c == n) { pairs++; if (pairs >= 30) return {n, pairs}; }
                    }
                return {best, pairs};
            };
            auto cur = eval_d(D);
            if (cur.first < best_cov || (cur.first == best_cov && cur.second < min_pairs)) { best_cov = cur.first; min_pairs = cur.second; }
            if (cur.first < n) { ce++; continue; }
            for (int st = 0; st < steps; ++st) {
                double T = 10.0 * pow(0.05, (double)st / steps);
                int k = rng() % slots.size();
                auto [u, v] = slots[k];
                bool o1 = D.has(u, v), o2 = D.has(v, u);
                if (fwd_only[k]) { if (o1) D.del(u, v); else D.add(u, v); }
                else {
                    int st_c = (o1 ? 1 : 0) + (o2 ? 2 : 0);
                    int ch = (st_c + 1 + (rng() % 2)) % 3;
                    D.del(u, v); D.del(v, u);
                    if (ch & 1) D.add(u, v);
                    if (ch & 2) D.add(v, u);
                }
                if (!D.source_free()) { D.del(u,v); D.del(v,u); if(o1)D.add(u,v); if(o2)D.add(v,u); continue; }
                auto nxt = eval_d(D);
                if (nxt.first < best_cov || (nxt.first == best_cov && nxt.second < min_pairs)) { best_cov = nxt.first; min_pairs = nxt.second; }
                if (nxt.first < n) { ce++; break; }
                double delta = 10.0 * (nxt.second - cur.second);
                if (delta <= 0 || exp(-delta / T) > ((double)(rng() % 100000) / 100000.0)) cur = nxt;
                else { D.del(u,v); D.del(v,u); if(o1)D.add(u,v); if(o2)D.add(v,u); }
            }
        }
        cout << "Bip+Acyc+IS n=" << n << ": CEs=" << ce << "/" << restarts
             << " best_cov=" << best_cov << "/" << n << " min_pairs=" << min_pairs << "\n";
    }
    return 0;
}
