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

void enum_qks(const Digraph& D, uint32_t sub, vector<uint32_t>& qks, int cap = 1000) {
    qks.clear();
    vector<int> verts;
    for (int i = 0; i < D.n; ++i) if (sub & (1u << i)) verts.push_back(i);
    int k = verts.size();
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forb) {
        if ((int)qks.size() >= cap) return;
        if (idx == k) { if (D.is_qk(cur, sub)) qks.push_back(cur); return; }
        int v = verts[idx];
        dfs(idx + 1, cur, forb);
        if (!(forb & (1u << v))) {
            uint32_t nforb = forb | (D.out[v] & sub) | (D.in[v] & sub) | (1u << v);
            dfs(idx + 1, cur | (1u << v), nforb);
        }
    };
    dfs(0, 0, 0);
}

// For a digraph D (n <= 12), enumerate ALL maximal acyclic subdigraphs B
// and check: max-|Y| B, min-|S2'| B, min-|U| B, and best-over-all-B!
int main() {
    mt19937 rng(777);
    cout << "=== Testing Max-|Y|, Min-|S2'|, Min-|U| KLS Selection on Random SF Digraphs (n=6..10) ===" << endl;
    int total = 0, fail_maxY_K1 = 0, fail_maxY_K1QW = 0, fail_minS2_K1QW = 0, fail_minU_K1QW = 0;
    for (int n = 6; n <= 10; ++n) {
        int half = n / 2;
        uint32_t all = (1u << n) - 1;
        for (int oriented = 0; oriented <= 1; ++oriented) {
            for (int trial = 0; trial < 150; ++trial) {
                double p = 0.25 + 0.5 * (trial % 4) / 3.0;
                Digraph D(n);
                while (true) {
                    D = Digraph(n);
                    uniform_real_distribution<double> dist(0, 1);
                    if (oriented) {
                        for (int i = 0; i < n; ++i)
                            for (int j = i + 1; j < n; ++j)
                                if (dist(rng) < p) { if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i); }
                    } else {
                        for (int i = 0; i < n; ++i)
                            for (int j = 0; j < n; ++j)
                                if (i != j && dist(rng) < p) D.add_arc(i, j);
                    }
                    if (D.is_source_free()) break;
                }
                total++;
                // Find all acyclic masks
                vector<char> acyc(1u << n, 0);
                vector<uint32_t> ker(1u << n, 0);
                for (uint32_t m = 1; m <= all; ++m) {
                    uint32_t R = 0;
                    if (is_acyclic_and_kernel(D, m, R)) { acyc[m] = 1; ker[m] = R; }
                }
                int bestY = -1, bestS2 = 1e9, bestU = 1e9;
                uint32_t B_maxY = 0, B_minS2 = 0, B_minU = 0;
                for (uint32_t m = 1; m <= all; ++m) if (acyc[m]) {
                    bool maximal = true;
                    for (int i = 0; i < n; ++i) if (!(m & (1u << i)) && acyc[m | (1u << i)]) { maximal = false; break; }
                    if (!maximal) continue;
                    uint32_t R = ker[m];
                    uint32_t Y = D.Nplus(R);
                    uint32_t U = all & ~(R | Y);
                    uint32_t R0 = R;
                    for (int i = 0; i < n; ++i) if (R0 & (1u << i)) if (D.Nplus(R0 & ~(1u << i)) == Y) R0 &= ~(1u << i);
                    uint32_t Rrem = R & ~R0;
                    int s2 = 0;
                    for (int i = 0; i < n; ++i) if ((Rrem & (1u << i)) && (D.in[i] & Y)) s2++;
                    int ysz = __builtin_popcount(Y), usz = __builtin_popcount(U);
                    if (ysz > bestY) { bestY = ysz; B_maxY = m; }
                    if (s2 < bestS2) { bestS2 = s2; B_minS2 = m; }
                    if (usz < bestU) { bestU = usz; B_minU = m; }
                }
                auto eval_K1QW = [&](uint32_t B) -> pair<int, int> {
                    uint32_t R = ker[B], Y = D.Nplus(R), U = all & ~(R | Y);
                    uint32_t R0 = R;
                    for (int i = 0; i < n; ++i) if (R0 & (1u << i)) if (D.Nplus(R0 & ~(1u << i)) == Y) R0 &= ~(1u << i);
                    uint32_t Rrem = R & ~R0, T2 = 0;
                    for (int i = 0; i < n; ++i) if ((Rrem & (1u << i)) && !(D.in[i] & Y)) T2 |= (1u << i);
                    int k1 = __builtin_popcount(R0 | T2);
                    int mqw = 1e9;
                    vector<uint32_t> qU; enum_qks(D, U, qU);
                    for (uint32_t W : qU) {
                        uint32_t R1 = R0 & ~D.Nplus(W);
                        uint32_t Slost = Rrem & ~D.Npp_closed(W | R1);
                        mqw = min(mqw, __builtin_popcount(W | R1 | Slost));
                    }
                    return {k1, mqw};
                };
                auto [k1y, qwy] = eval_K1QW(B_maxY);
                if (k1y > half) fail_maxY_K1++;
                if (min(k1y, qwy) > half) fail_maxY_K1QW++;
                auto [k1s, qws] = eval_K1QW(B_minS2);
                if (min(k1s, qws) > half) fail_minS2_K1QW++;
                auto [k1u, qwu] = eval_K1QW(B_minU);
                if (min(k1u, qwu) > half) fail_minU_K1QW++;
            }
        }
    }
    cout << "Total=" << total << " fail_maxY_K1=" << fail_maxY_K1
         << " fail_maxY_K1QW=" << fail_maxY_K1QW
         << " fail_minS2_K1QW=" << fail_minS2_K1QW
         << " fail_minU_K1QW=" << fail_minU_K1QW << endl;
    return 0;
}
