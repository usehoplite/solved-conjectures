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
        uint32_t t = mask;
        while (t) {
            int v = __builtin_ctz(t); t &= t - 1;
            if ((in[v] & mask) == 0) return false;
        }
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
    uint32_t find_out_kernel(uint32_t mask, bool& found) const {
        if (mask == 0) { found = true; return 0; }
        uint32_t ans = 0;
        function<bool(uint32_t, uint32_t, uint32_t)> dfs = [&](uint32_t needed, uint32_t allowed, uint32_t cur) -> bool {
            if (needed == 0) { ans = cur; return true; }
            int bv = -1, bd = 100;
            uint32_t t = needed;
            while (t) {
                int v = __builtin_ctz(t); t &= t - 1;
                uint32_t doms = ((1u << v) | in[v]) & allowed;
                int d = __builtin_popcount(doms);
                if (d == 0) return false;
                if (d < bd) { bd = d; bv = v; if (d == 1) break; }
            }
            uint32_t doms = ((1u << bv) | in[bv]) & allowed;
            while (doms) {
                int u = __builtin_ctz(doms); doms &= doms - 1;
                uint32_t nn = needed & ~((1u << u) | out[u]);
                uint32_t na = allowed & ~((1u << u) | out[u] | in[u]);
                if (dfs(nn, na, cur | (1u << u))) return true;
            }
            return false;
        };
        found = dfs(mask, mask, 0);
        return ans;
    }
    bool is_qk(uint32_t Q) const {
        uint32_t t = Q;
        while (t) { int u = __builtin_ctz(t); t &= t - 1; if (out[u] & Q) return false; }
        uint32_t d1 = nplus_closed(Q);
        uint32_t d2 = nplus_closed(d1);
        return d2 == ((1u << n) - 1);
    }
    bool lane68_pair(uint32_t A1, uint32_t A2, uint32_t& Q1, uint32_t& Q2) const {
        uint32_t S = A2 & ~nplus_open(A1);
        uint32_t tA1 = A1 | S;
        uint32_t tA2 = A2 & ~S;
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
    bool is_disj_pc(uint32_t Q1, uint32_t Q2) const {
        if (Q1 & Q2) return false;
        if (!is_qk(Q1) || !is_qk(Q2)) return false;
        return (nplus_closed(Q1) | nplus_closed(Q2)) == ((1u << n) - 1);
    }
    vector<pair<uint32_t,uint32_t>> all_qks_with_cov() const {
        uint32_t full = (1u << n) - 1;
        vector<pair<uint32_t,uint32_t>> res;
        function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t S, uint32_t banned) {
            if (res.size() > 5000) return;
            if (idx == n) {
                uint32_t d1 = nplus_closed(S);
                if (nplus_closed(d1) == full) res.push_back({S, d1});
                return;
            }
            dfs(idx + 1, S, banned);
            if (!((banned >> idx) & 1u)) {
                dfs(idx + 1, S | (1u << idx), banned | out[idx] | in[idx]);
            }
        };
        dfs(0, 0, 0);
        return res;
    }
};

int main() {
    mt19937_64 rng(777);

    cout << "=== Exp 1: SA Attack on 'r_in_neither' for 4-Colorable + 1 Vertex (n=6..12) ===\n";
    for (int n = 6; n <= 12; ++n) {
        int ce_r_neither = 0, ce_any = 0, restarts = 30, steps = 500;
        FastD ce_D(n);
        for (int r = 0; r < restarts; ++r) {
            vector<int> col(n);
            col[0] = 4;
            for (int i = 1; i < n; ++i) col[i] = (i - 1) % 4;
            vector<pair<int,int>> slots;
            FastD D(n);
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v)
                    if (col[u] != col[v]) {
                        slots.push_back({u, v});
                        if ((rng() % 100) < 80) {
                            if (rng() & 1) D.add(u, v); else D.add(v, u);
                        }
                    }
            for (int v = 0; v < n; ++v) if (D.in[v] == 0) {
                for (auto [u1, u2] : slots) if (u2 == v) { D.add(u1, u2); break; } else if (u1 == v) { D.add(u2, u1); break; }
            }
            auto eval_rn = [&](const FastD& G) -> pair<int,int> {
                auto qks = G.all_qks_with_cov();
                uint32_t full = (1u << n) - 1;
                int rn_pairs = 0, any_pairs = 0;
                for (size_t i = 0; i < qks.size(); ++i) {
                    for (size_t j = i + 1; j < qks.size(); ++j) {
                        if (qks[i].first & qks[j].first) continue;
                        if ((qks[i].second | qks[j].second) == full) {
                            any_pairs++;
                            if (!((qks[i].first | qks[j].first) & 1u)) rn_pairs++;
                            if (rn_pairs >= 30) return {rn_pairs, any_pairs};
                        }
                    }
                }
                return {rn_pairs, any_pairs};
            };
            auto cur = eval_rn(D);
            if (cur.second == 0) ce_any++;
            if (cur.first == 0) { ce_r_neither++; ce_D = D; continue; }
            for (int st = 0; st < steps; ++st) {
                int k = rng() % slots.size();
                auto [u, v] = slots[k];
                bool o1 = D.has(u, v), o2 = D.has(v, u);
                int st_cur = (o1 ? 1 : 0) + (o2 ? 2 : 0);
                int choice = (st_cur + 1 + (rng() % 2)) % 3;
                D.del(u, v); D.del(v, u);
                if (choice & 1) D.add(u, v);
                if (choice & 2) D.add(v, u);
                if (!D.source_free()) { D.del(u,v); D.del(v,u); if(o1)D.add(u,v); if(o2)D.add(v,u); continue; }
                auto nxt = eval_rn(D);
                if (nxt.second == 0) ce_any++;
                if (nxt.first == 0) { ce_r_neither++; ce_D = D; break; }
                if (nxt.first <= cur.first || (rng() % 100 < 5)) cur = nxt;
                else { D.del(u,v); D.del(v,u); if(o1)D.add(u,v); if(o2)D.add(v,u); }
            }
        }
        cout << "n=" << n << ": ce_r_neither=" << ce_r_neither << "/" << restarts << " ce_any=" << ce_any << "\n";
        if (ce_r_neither > 0 && n <= 8) {
            cout << "  Sample CE to r_in_neither (n=" << n << "): d-(0)=" << __builtin_popcount(ce_D.in[0])
                 << " d+(0)=" << __builtin_popcount(ce_D.out[0])
                 << " sf(D-0)=" << ce_D.source_free_sub(((1u<<n)-1)^1u) << "\n";
        }
    }

    cout << "\n=== Exp 2: 6-Way Lane 68 Direct Lift from D-r on 4-Colorable + 1v (ok=0, 3-split-irred) ===\n";
    for (int n = 6; n <= 11; ++n) {
        int total = 0, sf_Dr = 0, direct_lift_ok = 0, lift_plus_add_r = 0;
        for (int t = 0; t < 15000; ++t) {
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
            uint32_t C[4] = {0,0,0,0};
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
            if (!D.source_free_sub(((1u << n) - 1) ^ 1u)) continue;
            sf_Dr++;
            bool ok_direct = false, ok_repair = false;
            for (int s = 0; s < 3 && !ok_direct; ++s) {
                uint32_t A1 = C[pairs[s][0]] | C[pairs[s][1]], A2 = C[pairs[s][2]] | C[pairs[s][3]];
                for (int dir = 0; dir < 2 && !ok_direct; ++dir) {
                    uint32_t Q1, Q2;
                    if (D.lane68_pair(dir ? A2 : A1, dir ? A1 : A2, Q1, Q2)) {
                        if (D.is_disj_pc(Q1, Q2)) { ok_direct = true; ok_repair = true; }
                        else if (D.is_disj_pc(Q1 | 1u, Q2) || D.is_disj_pc(Q1, Q2 | 1u)) ok_repair = true;
                    }
                }
            }
            if (ok_direct) direct_lift_ok++;
            if (ok_repair) lift_plus_add_r++;
        }
        cout << "n=" << n << ": total_hard=" << total << " sf(D-r)=" << sf_Dr
             << " direct_6way_lift=" << direct_lift_ok << " (+add_r=" << lift_plus_add_r << ")\n";
    }

    cout << "\n=== Exp 3: Deeper SA on Bipartite + Acyclic + IS (n=8,10,11,12,13,15) ===\n";
    for (int n : {8, 10, 11, 12, 13, 15}) {
        int restarts = (n <= 12 ? 60 : 25);
        int steps = (n <= 12 ? 1200 : 600);
        int ce = 0, min_pairs = 1e9, best_cov = n + 1;
        for (int r = 0; r < restarts; ++r) {
            int szI = (r % 3 == 0) ? 1 : (1 + (rng() % max(1, n / 4)));
            int rem = n - szI;
            int szA = max(3, (rem * 2) / 3);
            if (rem - szA < 2) szA = rem - 2;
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
                    else if ((rng() % 100) < 90) { if (rng() & 1) D.add(u, v); else D.add(v, u); }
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
                auto qks = G.all_qks_with_cov();
                int best = 0, pairs = 0;
                for (size_t i = 0; i < qks.size(); ++i)
                    for (size_t j = i + 1; j < qks.size(); ++j) {
                        if (qks[i].first & qks[j].first) continue;
                        int c = __builtin_popcount(qks[i].second | qks[j].second);
                        if (c > best) best = c;
                        if (c == n) { pairs++; if (pairs >= 40) return {n, pairs}; }
                    }
                return {best, pairs};
            };
            auto cur = eval_d(D);
            if (cur.first < best_cov || (cur.first == best_cov && cur.second < min_pairs)) {
                best_cov = cur.first; min_pairs = cur.second;
            }
            if (cur.first < n) { ce++; continue; }
            for (int st = 0; st < steps; ++st) {
                double T = 15.0 * pow(0.02, (double)st / steps);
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
                if (nxt.first < best_cov || (nxt.first == best_cov && nxt.second < min_pairs)) {
                    best_cov = nxt.first; min_pairs = nxt.second;
                }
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
