#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[16], in[16];
    Digraph(int n=0): n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    void add(int u, int v) { if (u!=v) { out[u]|=(1u<<v); in[v]|=(1u<<u); } }
    void rem(int u, int v) { out[u]&=~(1u<<v); in[v]&=~(1u<<u); }
    bool has(int u, int v) const { return (out[u]>>v)&1; }
    bool is_sf() const { for (int i=0;i<n;i++) if (!in[i]) return false; return true; }
    bool is_is(uint32_t S) const {
        uint32_t x = S;
        while (x) { int u = __builtin_ctz(x); if (out[u] & S) return false; x &= x-1; }
        return true;
    }
    uint32_t Np(uint32_t S) const {
        uint32_t res = S, x = S;
        while (x) { int u = __builtin_ctz(x); res |= out[u]; x &= x-1; }
        return res;
    }
    bool is_qk(uint32_t Q, uint32_t mask) const {
        if ((Q & mask) != Q || !is_is(Q)) return false;
        uint32_t d1 = Np(Q) & mask;
        return (Np(d1) & mask) == mask;
    }
    bool is_t01_qk(uint32_t Q, int v, uint32_t mask) const {
        if (!is_qk(Q, mask)) return false;
        return ((Np(Q) & mask) >> v) & 1;
    }
    uint32_t find_t01_sqk(int v, uint32_t mask, uint32_t allowed, int max_sz) const {
        vector<int> verts;
        for (int i=0;i<n;i++) if ((allowed>>i)&1) verts.push_back(i);
        int m = verts.size();
        uint32_t best = 0;
        function<void(int, uint32_t, uint32_t, int)> dfs = [&](int idx, uint32_t cur, uint32_t forb, int sz) {
            if (best) return;
            if (cur && is_t01_qk(cur, v, mask)) { best = cur; return; }
            if (sz == max_sz || idx == m) return;
            int u = verts[idx];
            if (!((forb >> u) & 1)) dfs(idx+1, cur|(1u<<u), forb|out[u]|in[u]|(1u<<u), sz+1);
            dfs(idx+1, cur, forb, sz);
        };
        dfs(0, 0, 0, 0);
        return best;
    }
    uint32_t find_out_kernel(uint32_t mask) const {
        if (mask == 0) return 0;
        vector<int> verts;
        for (int i=0;i<n;i++) if ((mask>>i)&1) verts.push_back(i);
        int m = verts.size();
        uint32_t found = 0; bool ok = false;
        function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forb) {
            if (ok) return;
            if ((Np(cur) & mask) == mask) { found = cur; ok = true; return; }
            if (idx == m) return;
            int u = verts[idx];
            if (!((forb >> u) & 1)) dfs(idx+1, cur|(1u<<u), forb|out[u]|in[u]|(1u<<u));
            dfs(idx+1, cur, forb);
        };
        dfs(0, 0, 0);
        return ok ? found : (1u<<30);
    }
    uint32_t build_2kp_qk(uint32_t X1, uint32_t X2) const {
        uint32_t K1 = find_out_kernel(X1);
        if (K1 & (1u<<30)) return (1u<<30);
        uint32_t K2 = find_out_kernel(X2 & ~Np(K1));
        if (K2 & (1u<<30)) return (1u<<30);
        return (K1 & ~Np(K2)) | K2;
    }
};

mt19937 rng(2026);

// Exhaustively search for a 2-acyclic digraph with a minimal T01-QK I of size > m/2
// where Rv = (V \ I) U {v} has NO T01-SQK, OR where build_2kp_qk fails!
void sa_2kp_complement() {
    cout << "=== SA SEARCH ON 2-KP COMPLEMENT ===" << endl;
    int total_big = 0, rv_fail = 0, r_fail = 0, both_2kp_fail = 0, t01_fail = 0;
    for (int m = 5; m <= 11; m++) {
        int k = m / 2 + 1;
        for (int restarts = 0; restarts < 200; restarts++) {
            // Fixed partition A1 = 0..s1-1 (acyclic i<j), A2 = s1..m-1 (acyclic i<j)
            int s1 = 1 + rng() % (m - 1);
            uint32_t mA1 = (1u << s1) - 1;
            uint32_t mA2 = ((1u << m) - 1) ^ mA1;
            // Pick I of size k
            vector<int> perm(m); iota(perm.begin(), perm.end(), 0);
            shuffle(perm.begin(), perm.end(), rng);
            uint32_t I = 0;
            for (int i = 0; i < k; i++) I |= (1u << perm[i]);
            uint32_t R = ((1u << m) - 1) ^ I;
            int v = perm[0]; // v in I
            uint32_t Rv = R | (1u << v);
            uint32_t full = (1u << m) - 1;

            // Initialize G as a valid 2-acyclic digraph where I is IS
            Digraph G(m);
            vector<pair<int,int>> allowed_arcs;
            for (int u = 0; u < m; u++) {
                for (int w = 0; w < m; w++) {
                    if (u == w) continue;
                    if (((I >> u) & 1) && ((I >> w) & 1)) continue; // keep I independent
                    bool u1 = (mA1 >> u) & 1, w1 = (mA1 >> w) & 1;
                    if (u1 == w1 && u > w) continue; // keep A1, A2 acyclic
                    allowed_arcs.push_back({u, w});
                    if (rng() % 3 == 0) G.add(u, w);
                }
            }
            if (allowed_arcs.empty()) continue;

            // Energy: want G source-free, I minimal T01-QK for v, AND minimize # of T01-SQKs in Rv
            auto energy = [&](const Digraph &D) -> int {
                int E = 0;
                for (int i = 0; i < m; i++) if (!D.in[i]) E += 20;
                uint32_t d1 = D.Np(I);
                if (!((d1 >> v) & 1)) E += 20;
                uint32_t d2 = D.Np(d1);
                E += 15 * __builtin_popcount(full ^ d2);
                if (E > 0) return E + 100;
                // Check minimality of I
                int rem_ok = 0;
                for (int i = 0; i < m; i++) {
                    if (((I >> i) & 1) && D.is_t01_qk(I ^ (1u << i), v, full)) rem_ok++;
                }
                if (rem_ok > 0) return 30 * rem_ok + 50;
                // Now I IS a minimal T01-QK of size > m/2!
                // Count how many T01-SQKs exist in Rv (want 0!)
                int cnt = 0;
                for (uint32_t sub = Rv; sub; sub = (sub - 1) & Rv) {
                    if (__builtin_popcount(sub) <= m / 2 && D.is_t01_qk(sub, v, full)) {
                        cnt++;
                        if (cnt >= 15) break;
                    }
                }
                return cnt;
            };

            int curE = energy(G);
            for (int step = 0; step < 600; step++) {
                if (curE <= 15) {
                    total_big++;
                    if (curE == 0) {
                        rv_fail++;
                        bool has_any = G.find_t01_sqk(v, full, full, m / 2) != 0;
                        if (!has_any) t01_fail++;
                        if (rv_fail <= 3) {
                            cout << "FOUND Rv_FAIL! m=" << m << " k=" << k << " v=" << v
                                 << " has_any_t01sqk=" << has_any << endl;
                            cout << "  I=" << bitset<12>(I) << " A1=" << bitset<12>(mA1) << endl;
                            cout << "  arcs: ";
                            for (int a=0;a<m;a++) for (int b=0;b<m;b++) if (G.has(a,b)) cout << a << "->" << b << " ";
                            cout << endl;
                        }
                        break;
                    }
                    // Also check 2kp constructions on Rv
                    uint32_t c1 = G.build_2kp_qk(Rv & mA1, Rv & mA2);
                    uint32_t c2 = G.build_2kp_qk(Rv & mA2, Rv & mA1);
                    uint32_t c3 = G.build_2kp_qk(R & mA1, R & mA2);
                    uint32_t c4 = G.build_2kp_qk(R & mA2, R & mA1);
                    bool ok2kp = (__builtin_popcount(c1) <= m/2 && G.is_t01_qk(c1, v, full)) ||
                                 (__builtin_popcount(c2) <= m/2 && G.is_t01_qk(c2, v, full)) ||
                                 (__builtin_popcount(c3) <= m/2 && G.is_t01_qk(c3, v, full)) ||
                                 (__builtin_popcount(c4) <= m/2 && G.is_t01_qk(c4, v, full));
                    if (!ok2kp) both_2kp_fail++;
                }
                auto [u, w] = allowed_arcs[rng() % allowed_arcs.size()];
                if (G.has(u, w)) G.rem(u, w); else G.add(u, w);
                int newE = energy(G);
                if (newE <= curE || (rng() % 100 < 5 && newE <= curE + 2)) {
                    curE = newE;
                } else {
                    if (G.has(u, w)) G.rem(u, w); else G.add(u, w);
                }
            }
        }
    }
    cout << "SA 2-KP summary: total_big_steps=" << total_big
         << " rv_fail=" << rv_fail
         << " t01_fail=" << t01_fail
         << " 4_2kp_constructions_fail=" << both_2kp_fail << endl;
}

int main() {
    sa_2kp_complement();
    return 0;
}
