#include <bits/stdc++.h>
using namespace std;

// Search for oriented source-free digraphs D with an out-kernel K
// that FAIL Strong P (no pair of disjoint QKs Q1, Q2)!
// Notice: K itself IS a QK of D!
// So if D has ANY QK Q2 disjoint from K, then (K, Q2) is a disjoint QK pair => Strong P holds!
// Therefore, a Strong P counterexample MUST have:
//   1) ZERO QKs disjoint from K, AND
//   2) ZERO disjoint QK pairs among all QKs!
// Let's search specifically for oriented source-free kernel-bearing D with:
//   - |K| = 2, 3, 4, 5, 6, n = 5..14
//   - minimizing the number of disjoint QK pairs (and QKs disjoint from K)!

struct Digraph {
    int n;
    uint32_t out[16];
    uint32_t in[16];
};

bool is_source_free(const Digraph& D) {
    for (int i = 0; i < D.n; i++) if (D.in[i] == 0) return false;
    return true;
}

bool is_sc(const Digraph& D) {
    uint32_t full = (1u << D.n) - 1;
    uint32_t vis = 1, q = 1;
    while (q) {
        int u = __builtin_ctz(q); q &= q - 1;
        uint32_t nxt = D.out[u] & ~vis;
        vis |= nxt; q |= nxt;
    }
    if (vis != full) return false;
    vis = 1; q = 1;
    while (q) {
        int u = __builtin_ctz(q); q &= q - 1;
        uint32_t nxt = D.in[u] & ~vis;
        vis |= nxt; q |= nxt;
    }
    return vis == full;
}

void enum_qks(const Digraph& D, vector<uint32_t>& qks, int cap = 2000) {
    qks.clear();
    int n = D.n;
    uint32_t full = (1u << n) - 1;
    uint32_t npp[16];
    for (int u = 0; u < n; u++) {
        uint32_t s = (1u << u) | D.out[u];
        uint32_t m = D.out[u];
        while (m) {
            int w = __builtin_ctz(m); m &= m - 1;
            s |= D.out[w];
        }
        npp[u] = s;
    }
    function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forbid, uint32_t cov2) {
        if ((int)qks.size() > cap) return;
        if (cov2 == full) qks.push_back(cur);
        if (idx == n) return;
        uint32_t rem = cov2;
        for (int i = idx; i < n; i++) if (!(forbid & (1u << i))) rem |= npp[i];
        if (rem != full) return;
        for (int i = idx; i < n; i++) {
            if (!(forbid & (1u << i))) {
                dfs(i + 1, cur | (1u << i), forbid | (1u << i) | D.out[i] | D.in[i], cov2 | npp[i]);
            }
        }
    };
    dfs(0, 0, 0, 0);
}

// Check if K = {0..k-1} is an out-kernel of D
bool has_kernel(const Digraph& D, int k) {
    uint32_t K = (1u << k) - 1;
    for (int i = 0; i < k; i++) if (D.out[i] & K) return false;
    uint32_t cov = K;
    for (int i = 0; i < k; i++) cov |= D.out[i];
    return cov == ((1u << D.n) - 1);
}

bool is_oriented(const Digraph& D) {
    for (int i = 0; i < D.n; i++) if (D.out[i] & D.in[i]) return false;
    return true;
}

int main() {
    mt19937 rng(2026);
    auto t0 = chrono::steady_clock::now();
    int total = 0, no_disj_from_K = 0, sp_ce = 0;

    for (int round = 0; round < 20000; round++) {
        auto now = chrono::steady_clock::now();
        if (chrono::duration<double>(now - t0).count() > 18.0) break;

        int n = 5 + (round % 10); // n = 5..14
        int k = 2 + (rng() % min(6, n - 2)); // |K| = 2..min(7, n-1)
        uint32_t Kmask = (1u << k) - 1;

        Digraph D;
        D.n = n;
        memset(D.out, 0, sizeof(D.out));
        memset(D.in, 0, sizeof(D.in));
        auto add_e = [&](int u, int v) {
            D.out[u] |= (1u << v);
            D.in[v] |= (1u << u);
        };

        // Ensure every v in V\K has at least one in-neighbor in K
        for (int v = k; v < n; v++) {
            int u = rng() % k;
            add_e(u, v);
        }
        // Ensure every u in K has at least one in-neighbor in V\K (and not a digon)
        bool ok = true;
        for (int u = 0; u < k; u++) {
            vector<int> cands;
            for (int v = k; v < n; v++) if (!(D.out[u] & (1u << v))) cands.push_back(v);
            if (cands.empty()) { ok = false; break; }
            int v = cands[rng() % cands.size()];
            add_e(v, u);
        }
        if (!ok) continue;

        // Add random oriented arcs between K and V\K, and inside V\K
        double p_kv = 0.25 + 0.5 * (rng() % 100) / 100.0;
        double p_vv = 0.3 + 0.6 * (rng() % 100) / 100.0;
        for (int u = 0; u < k; u++) {
            for (int v = k; v < n; v++) {
                if ((D.out[u] & (1u << v)) || (D.out[v] & (1u << u))) continue;
                if ((rng() % 1000) < p_kv * 1000) {
                    if (rng() & 1) add_e(u, v); else add_e(v, u);
                }
            }
        }
        for (int u = k; u < n; u++) {
            for (int v = u + 1; v < n; v++) {
                if ((rng() % 1000) < p_vv * 1000) {
                    if (rng() & 1) add_e(u, v); else add_e(v, u);
                }
            }
        }
        if (!is_source_free(D) || !has_kernel(D, k) || !is_oriented(D)) continue;

        auto eval = [&](const Digraph& G) -> pair<int, int> {
            vector<uint32_t> qks;
            enum_qks(G, qks, 1500);
            if ((int)qks.size() > 1500) return {999999, 999999};
            int disjK = 0;
            for (uint32_t q : qks) if ((q & Kmask) == 0) disjK++;
            int disj_pairs = 0;
            int m = (int)qks.size();
            for (int i = 0; i < m; i++) {
                for (int j = i + 1; j < m; j++) {
                    if ((qks[i] & qks[j]) == 0) {
                        disj_pairs++;
                        if (disj_pairs > 50) break;
                    }
                }
                if (disj_pairs > 50) break;
            }
            return {disj_pairs, disjK};
        };

        auto cur = eval(D);
        total++;
        if (cur.second == 0) no_disj_from_K++;
        if (cur.first == 0) {
            sp_ce++;
            cout << "FOUND ORI-KERNEL STRONG P CE!! n=" << n << " k=" << k << " sc=" << is_sc(D) << "\nEdges: [";
            bool first = true;
            for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (D.out[i] & (1u << j)) {
                if (!first) cout << ", ";
                cout << "(" << i << "," << j << ")";
                first = false;
            }
            cout << "]\n" << flush;
            return 0;
        }

        // Short SA to drive disj_pairs -> 0
        for (int step = 0; step < 50; step++) {
            Digraph D2 = D;
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            if (u < k && v < k) continue; // keep K independent
            if (D2.out[u] & (1u << v)) {
                D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
            } else {
                if (D2.out[v] & (1u << u)) {
                    D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
                }
                D2.out[u] |= (1u << v); D2.in[v] |= (1u << u);
            }
            if (!is_source_free(D2) || !has_kernel(D2, k)) continue;
            auto nxt = eval(D2);
            total++;
            if (nxt.second == 0) no_disj_from_K++;
            if (nxt.first == 0) {
                sp_ce++;
                cout << "FOUND ORI-KERNEL STRONG P CE (SA)!! n=" << n << " k=" << k << " sc=" << is_sc(D2) << "\nEdges: [";
                bool first = true;
                for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (D2.out[i] & (1u << j)) {
                    if (!first) cout << ", ";
                    cout << "(" << i << "," << j << ")";
                    first = false;
                }
                cout << "]\n" << flush;
                return 0;
            }
            if (nxt.first <= cur.first && (nxt.first < cur.first || nxt.second <= cur.second)) {
                D = D2; cur = nxt;
            } else if ((rng() % 100) < 15) {
                D = D2; cur = nxt;
            }
        }
    }
    cout << "Done ori_kernel_sp. total=" << total << " no_disj_from_K=" << no_disj_from_K << " sp_ce=" << sp_ce << "\n";
    return 0;
}
