#include <bits/stdc++.h>
using namespace std;

// Probe oriented SC Delta^- <= 3 digraphs on n = 10, 11, 12
// Check: 2-acyclicity, 3-acyclicity, 2-Disjoint-QK N^+-Cover, and min QK size / cover pairs.

struct Digraph {
    int n;
    uint16_t out[16], in[16];
    int dout[16], din[16];
};

bool is_acyclic(int n, const uint16_t out[16], uint16_t mask) {
    uint16_t cur = mask;
    while (cur) {
        uint16_t next = 0;
        uint16_t m = cur;
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            if ((out[u] & cur) != 0) next |= (1 << u);
        }
        if (next == cur) return false;
        cur = next;
    }
    return true;
}

bool is_2_acyclic(const Digraph &D) {
    int n = D.n;
    uint16_t full = (1 << n) - 1;
    // Fix vertex 0 in A1 by symmetry
    for (int mask = 1; mask < (1 << n); mask += 2) {
        if (is_acyclic(n, D.out, mask) && is_acyclic(n, D.out, full ^ mask))
            return true;
    }
    return false;
}

bool is_sc(const Digraph &D) {
    int n = D.n;
    uint16_t full = (1 << n) - 1;
    // Forward BFS from 0
    uint16_t vis = 1, q = 1;
    while (q) {
        int u = __builtin_ctz(q);
        q &= q - 1;
        uint16_t nxt = D.out[u] & ~vis;
        vis |= nxt;
        q |= nxt;
    }
    if (vis != full) return false;
    // Backward BFS from 0
    vis = 1; q = 1;
    while (q) {
        int u = __builtin_ctz(q);
        q &= q - 1;
        uint16_t nxt = D.in[u] & ~vis;
        vis |= nxt;
        q |= nxt;
    }
    return vis == full;
}

vector<uint16_t> get_all_qks(const Digraph &D) {
    int n = D.n;
    uint16_t full = (1 << n) - 1;
    uint16_t reach2[16];
    for (int u = 0; u < n; u++) {
        uint16_t r = (1 << u) | D.out[u];
        uint16_t m = D.out[u];
        while (m) {
            int w = __builtin_ctz(m);
            m &= m - 1;
            r |= D.out[w];
        }
        reach2[u] = r;
    }
    vector<uint16_t> qks;
    function<void(int, uint16_t, uint16_t)> dfs = [&](int idx, uint16_t q, uint16_t cov) {
        if (cov == full) {
            qks.push_back(q);
            // Also check supersets? No, a superset of an independent set that's still independent is also a QK!
            // Keep recursing to get ALL QKs.
        }
        for (int u = idx; u < n; u++) {
            if (((D.out[u] | D.in[u]) & q) == 0) {
                dfs(u + 1, q | (1 << u), cov | reach2[u]);
            }
        }
    };
    dfs(0, 0, 0);
    return qks;
}

int count_2cover_pairs(const Digraph &D, const vector<uint16_t> &qks) {
    int n = D.n;
    uint16_t full = (1 << n) - 1;
    vector<uint16_t> nplus(qks.size());
    for (size_t i = 0; i < qks.size(); i++) {
        uint16_t np = qks[i];
        uint16_t m = qks[i];
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            np |= D.out[u];
        }
        nplus[i] = np;
    }
    int pairs = 0;
    for (size_t i = 0; i < qks.size(); i++) {
        for (size_t j = i + 1; j < qks.size(); j++) {
            if ((qks[i] & qks[j]) == 0 && (nplus[i] | nplus[j]) == full) {
                pairs++;
            }
        }
    }
    return pairs;
}

// Check if vertex-critical (non-2-acyclic and every D-v is 2-acyclic)
bool is_vcrit(const Digraph &D) {
    int n = D.n;
    uint16_t full = (1 << n) - 1;
    for (int v = 0; v < n; v++) {
        uint16_t sub = full ^ (1 << v);
        bool ok = false;
        int first = (v == 0) ? 1 : 0;
        for (int mask = 0; mask < (1 << n); mask++) {
            if ((mask & ~sub) != 0) continue;
            if (!((mask >> first) & 1)) continue;
            if (is_acyclic(n, D.out, mask) && is_acyclic(n, D.out, sub ^ mask)) {
                ok = true; break;
            }
        }
        if (!ok) return false;
    }
    return true;
}

int main() {
    mt19937 rng(20261204);
    for (int n : {10, 11, 12}) {
        int trials = (n == 10) ? 80000 : (n == 11 ? 50000 : 25000);
        int sc_cnt = 0, non2_cnt = 0, vcrit_cnt = 0, fail_2cov = 0;
        int min_pairs = 1e9;
        Digraph tightest{};
        bool has_tight = false;

        for (int t = 0; t < trials; t++) {
            Digraph D{};
            D.n = n;
            // Generate random oriented digraph with d_in(v) = 3 for all v (or 1 vertex with d_in=2)
            bool case2 = (t % 5 == 0);
            bool ok = true;
            for (int v = 0; v < n; v++) {
                int target_din = (case2 && v == 0) ? 2 : 3;
                vector<int> cands;
                for (int u = 0; u < n; u++) {
                    if (u != v && !((D.out[u] | D.in[u]) & (1 << v))) cands.push_back(u);
                }
                if ((int)cands.size() < target_din) { ok = false; break; }
                shuffle(cands.begin(), cands.end(), rng);
                for (int i = 0; i < target_din; i++) {
                    int u = cands[i];
                    D.out[u] |= (1 << v);
                    D.in[v] |= (1 << u);
                    D.dout[u]++; D.din[v]++;
                }
            }
            if (!ok) continue;
            // Require delta^+ >= 2
            bool dmin_ok = true;
            for (int u = 0; u < n; u++) if (D.dout[u] < 2) { dmin_ok = false; break; }
            if (!dmin_ok || !is_sc(D)) continue;
            sc_cnt++;
            if (is_2_acyclic(D)) continue;
            non2_cnt++;
            auto qks = get_all_qks(D);
            int pairs = count_2cover_pairs(D, qks);
            if (pairs == 0) fail_2cov++;
            bool vc = (n <= 11) ? is_vcrit(D) : false;
            if (vc) vcrit_cnt++;
            if (pairs < min_pairs) {
                min_pairs = pairs;
                tightest = D;
                has_tight = true;
            }
        }
        cout << "n=" << n << ": SC=" << sc_cnt << ", non2=" << non2_cnt
             << ", vcrit=" << vcrit_cnt << ", fail_2cov=" << fail_2cov
             << ", min_2cov_pairs=" << (has_tight ? min_pairs : -1) << "\n";
        if (has_tight) {
            cout << "  tightest adj: [";
            for (int u = 0; u < n; u++) {
                cout << tightest.out[u] << (u + 1 < n ? "," : "");
            }
            cout << "] d_out=[";
            for (int u = 0; u < n; u++) cout << tightest.dout[u] << (u + 1 < n ? "," : "");
            cout << "]\n";
        }
    }
    return 0;
}
