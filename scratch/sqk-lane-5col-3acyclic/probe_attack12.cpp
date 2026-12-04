#include <bits/stdc++.h>
using namespace std;

// 1. Check max odd-dicycle-free / OKP subset in random orientation of K_{m,m,m,m,m}
// A subset A is OKP => A has no induced directed C_3!
// So max_OKP_size <= max_C3_free_size! Let's compute exact max_C3_free_size on K_{4,4,4,4,4} (n=20)
// and K_{5,5,5,5,5} (n=25) via fast branch-and-bound!
int max_c3_free_size(int n, const uint32_t out[32]) {
    // Precompute directed C3s as triples? Better: branch and bound on vertices 0..n-1
    // Actually, for n=20..25, let's collect all directed C3s: u->v->w->u (u < v, u < w)
    // Wait: in an oriented graph, u->v->w->u is a C3 iff (out[u]>>v)&1 && (out[v]>>w)&1 && (out[w]>>u)&1.
    // For any vertex v, if we include v in A, we check if v closes a C3 with two vertices already in A:
    // i.e. exists x, y in A with (x->y && y->v && v->x) or (y->x && x->v && v->y),
    // equivalently (out[v] & A) has an out-arc to (in[v] & A)!
    uint32_t in[32] = {0};
    for (int u = 0; u < n; u++)
        for (int v = 0; v < n; v++)
            if ((out[u] >> v) & 1u) in[v] |= (1u << u);

    int best = 0;
    auto dfs = [&](auto&& self, int idx, uint32_t cur, int sz) -> void {
        if (sz + (n - idx) <= best) return;
        if (idx == n) { best = sz; return; }
        // Check if idx can be added without creating a directed C3
        uint32_t ov = out[idx] & cur;
        uint32_t iv = in[idx] & cur;
        bool bad = false;
        uint32_t m = ov;
        while (m) {
            int x = __builtin_ctz(m);
            if (out[x] & iv) { bad = true; break; }
            m &= m - 1;
        }
        if (!bad) self(self, idx + 1, cur | (1u << idx), sz + 1);
        self(self, idx + 1, cur, sz);
    };
    dfs(dfs, 0, 0, 0);
    return best;
}

struct Digraph {
    int n;
    uint32_t out[24], in[24];
    int col[24];
    uint32_t full;
    Digraph(int n_ = 0) : n(n_), full((1u << n_) - 1u) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
        memset(col, 0, sizeof(col));
    }
    inline void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    inline bool source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    inline uint32_t closed_out(uint32_t S) const {
        uint32_t r = S, m = S;
        while (m) { int v = __builtin_ctz(m); r |= out[v]; m &= m - 1; }
        return r;
    }
    void enum_qks(vector<uint32_t>& qks, int cap = 10000) const {
        qks.clear();
        auto dfs = [&](auto&& self, int idx, uint32_t cur, uint32_t forbid) -> void {
            if ((int)qks.size() >= cap) return;
            if (idx == n) {
                uint32_t n1 = closed_out(cur);
                uint32_t n2 = closed_out(n1);
                if (n2 == full) qks.push_back(cur);
                return;
            }
            self(self, idx + 1, cur, forbid);
            if (!((forbid >> idx) & 1u))
                self(self, idx + 1, cur | (1u << idx), forbid | out[idx] | in[idx] | (1u << idx));
        };
        dfs(dfs, 0, 0, 0);
    }
};

void enum_out_kernels(const Digraph& D, uint32_t mask, vector<uint32_t>& ks, int cap = 500) {
    ks.clear();
    vector<int> vs;
    for (int i = 0; i < D.n; i++) if ((mask >> i) & 1u) vs.push_back(i);
    int k = (int)vs.size();
    auto dfs = [&](auto&& self, int idx, uint32_t cur, uint32_t forbid) -> void {
        if ((int)ks.size() >= cap) return;
        if (idx == k) {
            if ((D.closed_out(cur) & mask) == mask) ks.push_back(cur);
            return;
        }
        int v = vs[idx];
        self(self, idx + 1, cur, forbid);
        if (!((forbid >> v) & 1u))
            self(self, idx + 1, cur | (1u << v), forbid | D.out[v] | D.in[v] | (1u << v));
    };
    dfs(dfs, 0, 0, 0);
}

int main() {
    mt19937 rng(1337);

    // Part 1: Max C3-free (hence >= max OKP) subset size in random orientation of K_{m,m,m,m,m}
    cout << "=== Part 1: Max C3-free (upper bound on max OKP) in 5-colorable K_{m,m,m,m,m} ===\n";
    for (int m : {3, 4, 5}) {
        int n = 5 * m;
        int min_best = n;
        uint32_t best_out[32] = {0};
        for (int t = 0; t < (m == 5 ? 10 : 40); t++) {
            uint32_t out[32] = {0};
            for (int u = 0; u < n; u++)
                for (int v = u + 1; v < n; v++) {
                    if (u % 5 == v % 5) continue;
                    if (rng() % 2) out[u] |= (1u << v);
                    else out[v] |= (1u << u);
                }
            int sz = max_c3_free_size(n, out);
            if (sz < min_best) {
                min_best = sz;
                memcpy(best_out, out, sizeof(out));
            }
        }
        cout << "K_{" << m << "^5} (n=" << n << "): min max-C3-free = " << min_best
             << " (ratio " << fixed << setprecision(4) << (double)min_best / n << ")\n" << flush;
    }

    // Part 2: 3-colorable source-free: does EVERY out-kernel K1 of C1 U C2 have a disjoint QK Q2 in Q(D)?
    cout << "\n=== Part 2: 3-colorable sf: does every out-kernel K1 of C1 U C2 have a disjoint QK? ===\n";
    for (int n : {7, 9, 11}) {
        int found = 0;
        for (int t = 0; t < 2000 && !found; t++) {
            Digraph D(n);
            uint32_t C[3] = {0,0,0};
            for (int i = 0; i < n; i++) { D.col[i] = i % 3; C[D.col[i]] |= (1u << i); }
            for (int u = 0; u < n; u++)
                for (int v = u + 1; v < n; v++) {
                    if (D.col[u] == D.col[v]) continue;
                    int r = rng() % 3;
                    if (r == 0) D.add_arc(u, v);
                    else if (r == 1) D.add_arc(v, u);
                }
            if (!D.source_free()) continue;
            vector<uint32_t> qks; D.enum_qks(qks, 5000);
            vector<uint32_t> ks; enum_out_kernels(D, C[0] | C[1], ks, 200);
            for (uint32_t k1 : ks) {
                bool ok = false;
                for (uint32_t q : qks) if ((q & k1) == 0) { ok = true; break; }
                if (!ok) {
                    found = 1;
                    cout << "FOUND 3-col sf n=" << n << " where out-kernel K1 of C0 U C1 has NO disjoint QK!\n";
                    cout << "K1:";
                    for (int i = 0; i < n; i++) if ((k1 >> i) & 1u) cout << " " << i;
                    cout << "\nArcs:";
                    for (int u = 0; u < n; u++)
                        for (int v = 0; v < n; v++)
                            if ((D.out[u] >> v) & 1u) cout << " (" << u << "," << v << ")";
                    cout << "\n" << flush;
                    break;
                }
            }
        }
        if (!found) cout << "3-col sf n=" << n << ": 0 fails in 2000 random\n" << flush;
    }

    // Part 3: 5-colorable Pair-Covering (WITH sources allowed!) SA n=9, 11, 13
    cout << "\n=== Part 3: 5-colorable Pair-Covering (sources allowed) SA ===\n";
    for (int n : {9, 11, 13}) {
        int found = 0, min_good = 1e9;
        for (int trial = 0; trial < 25 && !found; trial++) {
            Digraph D(n);
            for (int i = 0; i < n; i++) D.col[i] = i % 5;
            for (int u = 0; u < n; u++)
                for (int v = u + 1; v < n; v++) {
                    if (D.col[u] == D.col[v]) continue;
                    int r = rng() % 3;
                    if (r == 0) D.add_arc(u, v);
                    else if (r == 1) D.add_arc(v, u);
                }
            auto eval = [&](const Digraph& G) -> double {
                vector<uint32_t> qks; G.enum_qks(qks, 4000);
                if (qks.empty() || (int)qks.size() >= 4000) return 1e8;
                int m = (int)qks.size();
                vector<uint32_t> cov(m);
                for (int i = 0; i < m; i++) cov[i] = G.closed_out(qks[i]);
                int good = 0, min_u = 99;
                for (int i = 0; i < m; i++)
                    for (int j = i; j < m; j++) {
                        int u = __builtin_popcount(G.full & ~(cov[i] | cov[j]));
                        if (u < min_u) min_u = u;
                        if (u == 0) good++;
                    }
                if (good == 0) return -1000.0 * min_u;
                return (double)good;
            };
            double cur = eval(D);
            for (int s = 0; s < 600; s++) {
                if (cur < 0) {
                    found = 1;
                    cout << "!!! 5-COL PAIR-COVERING CE !!! n=" << n << "\n";
                    for (int u = 0; u < n; u++)
                        for (int v = 0; v < n; v++)
                            if ((D.out[u] >> v) & 1u) cout << " (" << u << "," << v << ")";
                    cout << "\n" << flush;
                    break;
                }
                Digraph cand = D;
                int u = rng() % n, v = rng() % n;
                if (u == v || cand.col[u] == cand.col[v]) continue;
                cand.out[u] &= ~(1u << v); cand.in[v] &= ~(1u << u);
                cand.out[v] &= ~(1u << u); cand.in[u] &= ~(1u << v);
                int op = rng() % 3;
                if (op == 0) cand.add_arc(u, v);
                else if (op == 1) cand.add_arc(v, u);
                double ns = eval(cand);
                if (ns < 1e7) {
                    double temp = 1.5 * (1.0 - (double)s / 600.0) + 0.04;
                    if (ns <= cur || exp((cur - ns) / temp) > (double)rng() / rng.max()) {
                        D = cand; cur = ns;
                    }
                }
            }
            if (cur >= 0 && (int)cur < min_good) min_good = (int)cur;
        }
        if (!found) cout << "5-col Pair-Covering (sources ok) n=" << n << " no CE (min_good=" << min_good << ")\n" << flush;
    }
    return 0;
}
