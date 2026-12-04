#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <random>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    uint32_t out[20];
    uint32_t in[20];
    Digraph(int n_ = 0) : n(n_) {
        for (int i = 0; i < 20; i++) out[i] = in[i] = 0;
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_sc() const {
        if (n <= 1) return true;
        uint32_t vis = 1u, q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = out[u] & ~vis; vis |= nxt; q |= nxt; }
        if (vis != ((1u << n) - 1u)) return false;
        vis = 1u; q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = in[u] & ~vis; vis |= nxt; q |= nxt; }
        return vis == ((1u << n) - 1u);
    }
    uint32_t closed_out(uint32_t S) const {
        uint32_t res = S, tmp = S;
        while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; res |= out[u]; }
        return res;
    }
    bool is_qk(uint32_t Q) const {
        uint32_t tmp = Q, n1 = Q;
        while (tmp) {
            int u = __builtin_ctz(tmp); tmp &= tmp - 1;
            if (out[u] & Q) return false;
            n1 |= out[u];
        }
        uint32_t n2 = n1, d1 = n1 & ~Q;
        while (d1) { int u = __builtin_ctz(d1); d1 &= d1 - 1; n2 |= out[u]; }
        return n2 == ((1u << n) - 1u);
    }
};

void enum_qks_rec(const Digraph& D, int idx, uint32_t Q, uint32_t forbidden, vector<uint32_t>& qks) {
    if (idx == D.n) {
        if (Q != 0 && D.is_qk(Q)) qks.push_back(Q);
        return;
    }
    enum_qks_rec(D, idx + 1, Q, forbidden, qks);
    if (!((forbidden >> idx) & 1u)) {
        uint32_t nf = forbidden | D.out[idx] | D.in[idx] | (1u << idx);
        enum_qks_rec(D, idx + 1, Q | (1u << idx), nf, qks);
    }
}

vector<uint32_t> get_qks(const Digraph& D) {
    vector<uint32_t> qks;
    enum_qks_rec(D, 0, 0, 0, qks);
    return qks;
}

// Return max |N+[Q1] U N+[Q2]| over disjoint QK pairs (Q1, Q2)
int max_2disj_cover(const Digraph& D) {
    auto qks = get_qks(D);
    int k = (int)qks.size();
    vector<uint32_t> cov(k);
    for (int i = 0; i < k; i++) cov[i] = D.closed_out(qks[i]);
    int best = 0;
    for (int i = 0; i < k; i++)
        for (int j = i + 1; j < k; j++)
            if ((qks[i] & qks[j]) == 0)
                best = max(best, __builtin_popcount(cov[i] | cov[j]));
    return best;
}

void gen_cograph_rec(int l, int r, bool want_join, vector<vector<int>>& adj, mt19937& rng) {
    int len = r - l;
    if (len <= 1) return;
    int mid = l + 1 + (rng() % (len - 1));
    if (want_join) {
        for (int u = l; u < mid; u++)
            for (int v = mid; v < r; v++)
                adj[u][v] = adj[v][u] = 1;
    }
    gen_cograph_rec(l, mid, !want_join, adj, rng);
    gen_cograph_rec(mid, r, !want_join, adj, rng);
}

int main() {
    mt19937 rng(77777);

    // 1. Aggressive SA for SC Delta^- <= 3 (n = 7..13) minimizing max_2disj_cover!
    cout << "=== TEST 1: SA on SC Delta^- <= 3 minimizing max |N+[Q1] U N+[Q2]| ===\n";
    for (int n = 7; n <= 13; n++) {
        int worst = n;
        Digraph best_D(n);
        int evals = 0;
        for (int r = 0; r < 60; r++) {
            Digraph D(n);
            for (int i = 0; i < n; i++) D.add_arc(i, (i + 1) % n);
            bool digons = (r % 3 == 0);
            // Make it dense (close to 3-in-regular!)
            for (int v = 0; v < n; v++) {
                int tries = 0;
                while (__builtin_popcount(D.in[v]) < 3 && tries < 30) {
                    tries++;
                    int u = rng() % n;
                    if (u == v || D.has_arc(u, v)) continue;
                    if (!digons && D.has_arc(v, u)) continue;
                    D.add_arc(u, v);
                }
            }
            if (!D.is_sc()) continue;
            int cur = max_2disj_cover(D);
            evals++;
            if (cur < worst) { worst = cur; best_D = D; }
            for (int s = 0; s < 120; s++) {
                Digraph cand = D;
                int v = rng() % n, u = rng() % n;
                if (u == v) continue;
                if (cand.has_arc(u, v)) {
                    cand.del_arc(u, v);
                    // optionally add another in-arc to v
                    if (rng() % 2) {
                        int u2 = rng() % n;
                        if (u2 != v && !cand.has_arc(u2, v) && (digons || !cand.has_arc(v, u2)))
                            cand.add_arc(u2, v);
                    }
                } else {
                    if (!digons && cand.has_arc(v, u)) continue;
                    if (__builtin_popcount(cand.in[v]) >= 3) {
                        // swap an existing in-arc
                        vector<int> ins;
                        for (int w = 0; w < n; w++) if (cand.has_arc(w, v)) ins.push_back(w);
                        cand.del_arc(ins[rng() % ins.size()], v);
                    }
                    cand.add_arc(u, v);
                }
                if (!cand.is_sc()) continue;
                int cr = max_2disj_cover(cand);
                evals++;
                if (cr < worst) { worst = cr; best_D = cand; }
                if (cr <= cur || ((double)(rng() % 1000) / 1000.0 < 0.05)) {
                    D = cand; cur = cr;
                }
                if (worst < n) break;
            }
            if (worst < n) break;
        }
        cout << "  n=" << n << " evals=" << evals << " min_max2cover=" << worst << "/" << n;
        if (worst < n) {
            cout << "  <<< FOUND NO-2COVER! >>> arcs: ";
            for (int u = 0; u < n; u++)
                for (int v = 0; v < n; v++)
                    if (best_D.has_arc(u, v)) cout << "(" << u << "," << v << ") ";
            cout << "\n";
        } else cout << "\n";
    }

    // 2. Check ALL one-sided SC cographs (Q2_C = empty): do ALL of them have an out-kernel in C?!
    cout << "\n=== TEST 2: Do ALL one-sided SC cographs (Q2_C = empty) have an out-kernel in C? ===\n";
    int one_sided = 0, has_ok = 0, no_ok = 0;
    for (int trial = 0; trial < 20000; trial++) {
        int n = 5 + (trial % 6); // 5..10
        int n1 = 2 + (rng() % (n - 3));
        vector<vector<int>> adj(n, vector<int>(n, 0));
        for (int u = 0; u < n1; u++)
            for (int v = n1; v < n; v++)
                adj[u][v] = adj[v][u] = 1;
        gen_cograph_rec(0, n1, rng() % 2, adj, rng);
        gen_cograph_rec(n1, n, rng() % 2, adj, rng);

        Digraph D(n);
        bool digons = (trial % 3 == 0);
        for (int u = 0; u < n; u++)
            for (int v = u + 1; v < n; v++)
                if (adj[u][v]) {
                    int r = rng() % (digons ? 5 : 2);
                    if (r == 0 || r == 3) D.add_arc(u, v);
                    else if (r == 1 || r == 4) D.add_arc(v, u);
                    else { D.add_arc(u, v); D.add_arc(v, u); }
                }
        if (!D.is_sc()) continue;

        auto qks = get_qks(D);
        uint32_t m1 = (1u << n1) - 1u, m2 = ((1u << n) - 1u) ^ m1;
        int c1 = 0, c2 = 0;
        for (uint32_t Q : qks) {
            if ((Q & m2) == 0) c1++;
            else if ((Q & m1) == 0) c2++;
        }
        if (c1 == 0 || c2 == 0) {
            one_sided++;
            bool ok = false;
            for (uint32_t Q : qks) if (D.closed_out(Q) == ((1u << n) - 1u)) { ok = true; break; }
            if (ok) has_ok++;
            else {
                no_ok++;
                if (no_ok <= 3) {
                    cout << "  ONE-SIDED SC COGRAPH WITHOUT OUT-KERNEL! n=" << n << " n1=" << n1
                         << " |Q1|=" << c1 << " |Q2|=" << c2 << "\n";
                }
            }
        }
    }
    cout << "One-sided SC cographs: total=" << one_sided << " has_OK=" << has_ok << " no_OK=" << no_ok << "\n";
    return 0;
}
