#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    bool is_indep(uint32_t mask) const {
        uint32_t m = mask;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; if (out[u] & mask) return false; }
        return true;
    }
    uint32_t Nplus(uint32_t mask) const {
        uint32_t res = 0, m = mask;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; res |= out[u]; }
        return res;
    }
    uint32_t Nplus_closed(uint32_t mask) const { return mask | Nplus(mask); }
    uint32_t Npp_closed(uint32_t mask) const {
        uint32_t np = Nplus_closed(mask);
        return np | Nplus(np);
    }
    bool is_qk(uint32_t mask, uint32_t sub) const {
        if ((mask & ~sub) != 0 || !is_indep(mask)) return false;
        uint32_t np = mask, m = mask;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; np |= (out[u] & sub); }
        uint32_t npp = np; m = np;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; npp |= (out[u] & sub); }
        return (npp & sub) == sub;
    }
};

bool is_acyclic_and_kernel(const Digraph& D, uint32_t sub, uint32_t& R) {
    int cnt = __builtin_popcount(sub);
    vector<int> indeg(D.n, 0);
    for (int i = 0; i < D.n; ++i) if (sub & (1u << i)) indeg[i] = __builtin_popcount(D.in[i] & sub);
    vector<int> order;
    queue<int> q;
    for (int i = 0; i < D.n; ++i) if ((sub & (1u << i)) && indeg[i] == 0) q.push(i);
    while (!q.empty()) {
        int u = q.front(); q.pop();
        order.push_back(u);
        uint32_t nb = D.out[u] & sub;
        while (nb) { int v = __builtin_ctz(nb); nb &= nb - 1; if (--indeg[v] == 0) q.push(v); }
    }
    if ((int)order.size() != cnt) return false;
    R = 0; uint32_t dom = 0;
    for (int u : order) {
        if (!(dom & (1u << u))) { R |= (1u << u); dom |= (1u << u) | (D.out[u] & sub); }
    }
    return true;
}

int eval_maxY_K1(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    vector<char> acyc(1u << n, 0);
    vector<uint32_t> ker(1u << n, 0);
    for (uint32_t m = 1; m <= all; ++m) {
        uint32_t R = 0;
        if (is_acyclic_and_kernel(D, m, R)) { acyc[m] = 1; ker[m] = R; }
    }
    int bestY = -1, worst_k1_at_maxY = 0;
    for (uint32_t m = 1; m <= all; ++m) if (acyc[m]) {
        bool maximal = true;
        for (int i = 0; i < n; ++i) if (!(m & (1u << i)) && acyc[m | (1u << i)]) { maximal = false; break; }
        if (!maximal) continue;
        uint32_t R = ker[m], Y = D.Nplus(R);
        int ysz = __builtin_popcount(Y);
        uint32_t R0 = R;
        for (int i = 0; i < n; ++i) if (R0 & (1u << i)) if (D.Nplus(R0 & ~(1u << i)) == Y) R0 &= ~(1u << i);
        uint32_t Rrem = R & ~R0, T2 = 0;
        for (int i = 0; i < n; ++i) if ((Rrem & (1u << i)) && !(D.in[i] & Y)) T2 |= (1u << i);
        int k1 = __builtin_popcount(R0 | T2);
        if (ysz > bestY) { bestY = ysz; worst_k1_at_maxY = k1; }
        else if (ysz == bestY) worst_k1_at_maxY = max(worst_k1_at_maxY, k1);
    }
    return worst_k1_at_maxY;
}

int main() {
    mt19937 rng(999);
    cout << "=== Adversarial SA for Max-|Y| K1 > floor(n/2) (n=7..11) ===" << endl;
    for (int n = 7; n <= 11; n += 2) {
        int half = n / 2;
        for (int oriented = 1; oriented >= 0; --oriented) {
            bool found = false;
            for (int r = 0; r < 25 && !found; ++r) {
                Digraph D(n);
                for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
                int cur = eval_maxY_K1(D);
                for (int step = 0; step < 300; ++step) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    Digraph D2 = D;
                    if (D2.has_arc(u, v)) D2.del_arc(u, v);
                    else {
                        D2.add_arc(u, v);
                        if (oriented && D2.has_arc(v, u)) D2.del_arc(v, u);
                    }
                    if (!D2.is_source_free()) continue;
                    int sc = eval_maxY_K1(D2);
                    if (sc >= cur || (rng() % 100 < 5)) {
                        D = D2; cur = sc;
                        if (cur > half) {
                            cout << "[FOUND Max-|Y| K1 failure!] n=" << n << " oriented=" << oriented
                                 << " half=" << half << " K1_at_maxY=" << cur << "\n";
                            found = true; break;
                        }
                    }
                }
            }
            if (!found) cout << "n=" << n << " oriented=" << oriented << ": 0 failures for Max-|Y| K1\n";
        }
    }
    return 0;
}
