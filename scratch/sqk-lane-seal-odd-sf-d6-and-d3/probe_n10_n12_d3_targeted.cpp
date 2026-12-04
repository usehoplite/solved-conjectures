#include <bits/stdc++.h>
using namespace std;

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

int count_2acyc_parts(const Digraph &D) {
    int n = D.n;
    uint16_t full = (1 << n) - 1;
    int cnt = 0;
    for (int mask = 1; mask < (1 << n); mask += 2) {
        if (is_acyclic(n, D.out, mask) && is_acyclic(n, D.out, full ^ mask))
            cnt++;
    }
    return cnt;
}

bool is_sc(const Digraph &D) {
    int n = D.n;
    uint16_t full = (1 << n) - 1;
    uint16_t vis = 1, q = 1;
    while (q) {
        int u = __builtin_ctz(q); q &= q - 1;
        uint16_t nxt = D.out[u] & ~vis;
        vis |= nxt; q |= nxt;
    }
    if (vis != full) return false;
    vis = 1; q = 1;
    while (q) {
        int u = __builtin_ctz(q); q &= q - 1;
        uint16_t nxt = D.in[u] & ~vis;
        vis |= nxt; q |= nxt;
    }
    return vis == full;
}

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

vector<uint16_t> get_all_qks(const Digraph &D) {
    int n = D.n;
    uint16_t full = (1 << n) - 1;
    uint16_t reach2[16];
    for (int u = 0; u < n; u++) {
        uint16_t r = (1 << u) | D.out[u];
        uint16_t m = D.out[u];
        while (m) {
            int w = __builtin_ctz(m); m &= m - 1;
            r |= D.out[w];
        }
        reach2[u] = r;
    }
    vector<uint16_t> qks;
    function<void(int, uint16_t, uint16_t)> dfs = [&](int idx, uint16_t q, uint16_t cov) {
        if (cov == full) qks.push_back(q);
        for (int u = idx; u < n; u++) {
            if (((D.out[u] | D.in[u]) & q) == 0)
                dfs(u + 1, q | (1 << u), cov | reach2[u]);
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
        while (m) { int u = __builtin_ctz(m); m &= m - 1; np |= D.out[u]; }
        nplus[i] = np;
    }
    int pairs = 0;
    for (size_t i = 0; i < qks.size(); i++)
        for (size_t j = i + 1; j < qks.size(); j++)
            if ((qks[i] & qks[j]) == 0 && (nplus[i] | nplus[j]) == full)
                pairs++;
    return pairs;
}

// Find a 3-acyclic partition and test 6-perm peeling QKs
uint16_t dag_out_kernel(int n, const uint16_t out[16], const uint16_t in[16], uint16_t mask) {
    // Sources-first peeling on DAG D[mask]: gives independent K with mask <= K u N^+(K)
    uint16_t cur = mask, K = 0;
    while (cur) {
        uint16_t m = cur;
        int src = -1;
        while (m) {
            int u = __builtin_ctz(m); m &= m - 1;
            if ((in[u] & cur) == 0) { src = u; break; }
        }
        K |= (1 << src);
        cur &= ~((1 << src) | out[src]);
    }
    return K;
}

bool find_3acyc_and_test_peel(const Digraph &D, int &best_peel_pairs) {
    int n = D.n;
    uint16_t full = (1 << n) - 1;
    // Find a 3-acyclic partition by splitting into A1 + (A2, A3)
    uint16_t A[3] = {0, 0, 0};
    bool found = false;
    for (int m1 = 1; m1 < (1 << n) && !found; m1 += 2) {
        if (!is_acyclic(n, D.out, m1)) continue;
        uint16_t rem = full ^ m1;
        // Iterate submasks of rem
        for (int m2 = rem; m2 > 0; m2 = (m2 - 1) & rem) {
            int m3 = rem ^ m2;
            if (m3 == 0) continue;
            if (is_acyclic(n, D.out, m2) && is_acyclic(n, D.out, m3)) {
                A[0] = m1; A[1] = m2; A[2] = m3;
                found = true; break;
            }
        }
    }
    if (!found) return false;
    // Build 6 QKs from 6 permutations of {0, 1, 2}:
    // Q_pi: K1 = out_kernel(A[p0]), R2 = A[p1] \ N^+(K1), K2 = out_kernel(R2),
    //       Q12 = K2 u (K1 \ N^+(K2)), R3 = A[p2] \ N^+(Q12), K3 = out_kernel(R3),
    //       Q = K3 u (Q12 \ N^+(K3)) -- wait: check if Q is always a QK!
    // Careful: if k3 -> k2 -> k1, k3 reaches k1 in 2 steps, N^+(k1) in 3 steps!
    // Instead use standard iterated kernel-peeling from A[p2] back to A[p0] (Chvatal-Lovasz style)
    // or test whether Q is a valid QK.
    int perm[3] = {0, 1, 2};
    vector<uint16_t> peel_qks;
    do {
        uint16_t K0 = dag_out_kernel(n, D.out, D.in, A[perm[0]]);
        uint16_t np0 = K0;
        for (int u = 0; u < n; u++) if ((K0 >> u) & 1) np0 |= D.out[u];
        uint16_t K1 = dag_out_kernel(n, D.out, D.in, A[perm[1]] & ~np0);
        uint16_t np1 = K1;
        for (int u = 0; u < n; u++) if ((K1 >> u) & 1) np1 |= D.out[u];
        uint16_t Q12 = K1 | (K0 & ~np1);
        uint16_t np12 = Q12;
        for (int u = 0; u < n; u++) if ((Q12 >> u) & 1) np12 |= D.out[u];
        uint16_t K2 = dag_out_kernel(n, D.out, D.in, A[perm[2]] & ~np12);
        uint16_t np2 = K2;
        for (int u = 0; u < n; u++) if ((K2 >> u) & 1) np2 |= D.out[u];
        uint16_t Q = K2 | (Q12 & ~np2);
        // Check if Q is a valid QK
        bool indep = true;
        uint16_t r1 = Q;
        for (int u = 0; u < n; u++) if ((Q >> u) & 1) {
            if (D.out[u] & Q) indep = false;
            r1 |= D.out[u];
        }
        uint16_t r2 = r1;
        for (int u = 0; u < n; u++) if ((r1 >> u) & 1) r2 |= D.out[u];
        if (indep && r2 == full) peel_qks.push_back(Q);
    } while (next_permutation(perm, perm + 3));
    best_peel_pairs = count_2cover_pairs(D, peel_qks);
    return true;
}

int main() {
    mt19937 rng(987654321);
    for (int n : {10, 11, 12}) {
        int restarts = (n == 10) ? 120 : (n == 11 ? 60 : 25);
        int non2_found = 0, vcrit_found = 0, fail_3acyc = 0, fail_2cov = 0;
        int peel_has_2cov = 0;
        int min_pairs = 1e9;
        Digraph tightest{};
        bool has_tight = false;
        set<vector<uint16_t>> seen;

        for (int r = 0; r < restarts; r++) {
            Digraph D{};
            D.n = n;
            // Start from random 3-in-regular oriented digraph
            bool ok = true;
            for (int v = 0; v < n; v++) {
                vector<int> cands;
                for (int u = 0; u < n; u++)
                    if (u != v && !((D.out[u] | D.in[u]) & (1 << v))) cands.push_back(u);
                if ((int)cands.size() < 3) { ok = false; break; }
                shuffle(cands.begin(), cands.end(), rng);
                for (int i = 0; i < 3; i++) {
                    int u = cands[i];
                    D.out[u] |= (1 << v); D.in[v] |= (1 << u);
                    D.dout[u]++; D.din[v]++;
                }
            }
            if (!ok) continue;
            int cur = count_2acyc_parts(D);
            int max_steps = (n == 10) ? 1500 : (n == 11 ? 800 : 350);
            for (int step = 0; step < max_steps && cur > 0; step++) {
                // Move: replace one in-arc u->v with w->v (keeping d_in(v)=3 and oriented)
                int v = rng() % n;
                vector<int> ins, avails;
                for (int u = 0; u < n; u++) {
                    if (u == v) continue;
                    if ((D.in[v] >> u) & 1) ins.push_back(u);
                    else if (!((D.out[v] >> u) & 1)) avails.push_back(u);
                }
                if (ins.empty() || avails.empty()) continue;
                int u_old = ins[rng() % ins.size()];
                int u_new = avails[rng() % avails.size()];
                Digraph D2 = D;
                D2.out[u_old] ^= (1 << v); D2.in[v] ^= (1 << u_old); D2.dout[u_old]--;
                D2.out[u_new] |= (1 << v); D2.in[v] |= (1 << u_new); D2.dout[u_new]++;
                int nxt = count_2acyc_parts(D2);
                if (nxt <= cur) {
                    D = D2; cur = nxt;
                }
            }
            if (cur == 0 && is_sc(D)) {
                vector<uint16_t> key(D.out, D.out + n);
                if (seen.count(key)) continue;
                seen.insert(key);
                non2_found++;
                auto qks = get_all_qks(D);
                int pairs = count_2cover_pairs(D, qks);
                if (pairs == 0) fail_2cov++;
                int peel_pairs = 0;
                bool is3 = find_3acyc_and_test_peel(D, peel_pairs);
                if (!is3) fail_3acyc++;
                if (peel_pairs > 0) peel_has_2cov++;
                bool vc = (n <= 11) ? is_vcrit(D) : false;
                if (vc) vcrit_found++;
                if (pairs < min_pairs) {
                    min_pairs = pairs;
                    tightest = D;
                    has_tight = true;
                }
            }
        }
        cout << "n=" << n << ": non2_SC=" << non2_found << ", vcrit=" << vcrit_found
             << ", fail_3acyc=" << fail_3acyc << ", fail_2cov=" << fail_2cov
             << ", peel6_has_2cov=" << peel_has_2cov << "/" << non2_found
             << ", min_2cov_pairs=" << (has_tight ? min_pairs : -1) << "\n";
        if (has_tight) {
            cout << "  tightest adj: [";
            for (int u = 0; u < n; u++) cout << tightest.out[u] << (u + 1 < n ? "," : "");
            cout << "] d_out=[";
            for (int u = 0; u < n; u++) cout << tightest.dout[u] << (u + 1 < n ? "," : "");
            cout << "]\n";
        }
    }
    return 0;
}
