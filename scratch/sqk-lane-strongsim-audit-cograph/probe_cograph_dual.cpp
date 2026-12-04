#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_sc() const {
        if (n <= 1) return true;
        auto reach = [&](const vector<uint32_t>& adj) {
            uint32_t vis = 1u;
            queue<int> q; q.push(0);
            while (!q.empty()) {
                int u = q.front(); q.pop();
                uint32_t nb = adj[u] & ~vis;
                while (nb) {
                    int v = __builtin_ctz(nb);
                    nb &= nb - 1;
                    vis |= (1u << v);
                    q.push(v);
                }
            }
            return vis == ((1u << n) - 1);
        };
        return reach(out) && reach(in);
    }
    uint32_t closed_out(uint32_t mask) const {
        uint32_t s = mask, tmp = mask;
        while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; s |= out[u]; }
        return s;
    }
    Digraph induced(uint32_t mask, vector<int>& new_to_old) const {
        new_to_old.clear();
        for (int i = 0; i < n; ++i) if ((mask >> i) & 1u) new_to_old.push_back(i);
        int m = new_to_old.size();
        Digraph H(m);
        for (int i = 0; i < m; ++i)
            for (int j = 0; j < m; ++j)
                if (has_arc(new_to_old[i], new_to_old[j])) H.add_arc(i, j);
        return H;
    }
};

static vector<uint32_t> enumerate_qks(const Digraph& D) {
    int n = D.n;
    if (n == 0) return {0};
    uint32_t full = (1u << n) - 1;
    vector<uint32_t> qks;
    vector<uint32_t> sym(n, 0);
    for (int i = 0; i < n; ++i) sym[i] = D.out[i] | D.in[i] | (1u << i);
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t avail) {
        uint32_t n1 = D.closed_out(cur);
        uint32_t n2 = D.closed_out(n1);
        if (n2 == full) qks.push_back(cur);
        uint32_t rem = avail;
        while (rem) {
            int u = __builtin_ctz(rem);
            rem &= rem - 1;
            if (u < idx) continue;
            dfs(u + 1, cur | (1u << u), rem & ~sym[u]);
        }
    };
    dfs(0, 0, full);
    return qks;
}

mt19937 rng(999);

Digraph gen_cograph(int n, bool allow_dig) {
    Digraph D(n);
    function<void(vector<int>, int)> build = [&](vector<int> vs, int type) {
        int m = vs.size();
        if (m <= 1) return;
        int parts = 2;
        if (m >= 4 && (rng() % 3 == 0)) parts = 3;
        vector<vector<int>> groups(parts);
        for (int i = 0; i < parts; ++i) groups[i].push_back(vs[i]);
        for (int i = parts; i < m; ++i) groups[rng() % parts].push_back(vs[i]);
        for (auto& g : groups) build(g, 1 - type);
        if (type == 1) {
            for (int a = 0; a < parts; ++a)
                for (int b = a + 1; b < parts; ++b)
                    for (int u : groups[a])
                        for (int v : groups[b]) {
                            int r = rng() % (allow_dig ? 3 : 2);
                            if (r == 0) D.add_arc(u, v);
                            else if (r == 1) D.add_arc(v, u);
                            else { D.add_arc(u, v); D.add_arc(v, u); }
                        }
        }
    };
    vector<int> vs(n); iota(vs.begin(), vs.end(), 0);
    build(vs, 1);
    return D;
}

// Check if a vertex set is a cograph (P4-free) — we generate cographs directly.
vector<vector<int>> get_cocomps(const Digraph& D) {
    int n = D.n;
    vector<int> vis(n, 0);
    vector<vector<int>> comps;
    for (int i = 0; i < n; ++i) {
        if (vis[i]) continue;
        vector<int> comp;
        queue<int> q; q.push(i); vis[i] = 1;
        while (!q.empty()) {
            int u = q.front(); q.pop(); comp.push_back(u);
            for (int v = 0; v < n; ++v)
                if (!vis[v] && v != u && !D.has_arc(u, v) && !D.has_arc(v, u)) { vis[v] = 1; q.push(v); }
        }
        comps.push_back(comp);
    }
    return comps;
}

int main() {
    // TEST A: On depth>=3 SC cographs, test the (w, c)-Farkas dual!
    // Specifically: for random (w, c) >= 0, let Q* = argmax_{Q in Q(C)} (w(N+[Q]) - c(Q)).
    // Check:
    // 1. Does Q* ALWAYS satisfy Psi(Q*) >= 0? (Of course! That's literally StrongSim!)
    // 2. What if we pick Q1 = argmax_{Q in Q(C)} w(N+[Q]) (ignoring c!) and check:
    //    does there ALWAYS exist Q2 in Q(C[U]) (where U = V \ N+[Q1]) such that
    //    Psi(Q1) >= 0 OR Psi(Q2_hat) >= 0?!
    // 3. Even better: what if we test whether EVERY depth>=3 SC cograph C = H1 bowtie ... bowtie Hk
    //    has a "quotient-lifted" StrongSim distribution!
    //    WAIT: What is the SIMPLEST property of C = H1 bowtie ... bowtie Hk?
    //    Let's test: for ANY (D, w) on depth>=3 SC cographs, pick Q1 maximizing w(N+[Q]).
    //    Does there ALWAYS exist Q2 in Q(C) DISJOINT from Q1 with w(N+[Q1]) + w(N+[Q2]) >= w(V)?
    //    (We already know NO for C6* = I1 bowtie T3! Because Q1 = I1 has 0 disjoint QKs!)
    //    What about Q1 = argmax_{Q in Q(C)} (w(N+[Q]) - c(Q))?
    //    Wait: if Q1 is NOT chosen by maximizing w(N+[Q]), how did Lane 124 handle C6*?
    //    In C6*, I1 was an OUT-KERNEL (N+[I1] = V), so Theorem D applied!
    //    WAIT A SECOND!!
    //    Check: on a depth>=3 SC cograph, if NO co-component H_i has a QK Q with N+[Q] = V (no out-kernel!),
    //    does EVERY Q1 in Q(C) have a DISJOINT Q2 in Q(C) with w(N+[Q1]) + w(N+[Q2]) >= w(V)??
    cout << "=== TEST A: Out-Kernel vs Disjoint-Partner for Q* = argmax w(N+[Q]) on SC Cographs ===\n";
    int tested = 0, has_outkernel = 0, no_ok_tested = 0;
    int no_ok_no_disj = 0, no_ok_pair_fail = 0;
    int ok_exists_disj_qk_fails = 0;
    int q2hat_fail = 0;

    for (int trial = 0; trial < 8000 && tested < 1500; ++trial) {
        int n = 6 + (trial % 5);
        bool dig = (trial % 4 == 0);
        Digraph D = gen_cograph(n, dig);
        if (!D.is_sc()) continue;
        auto comps = get_cocomps(D);
        if (comps.size() < 2) continue;
        bool has_nonindep = false;
        for (auto& comp : comps)
            for (int u : comp) for (int v : comp) if (D.has_arc(u, v)) has_nonindep = true;
        if (!has_nonindep) continue;
        tested++;

        uint32_t full = (1u << n) - 1;
        auto qks = enumerate_qks(D);
        vector<uint32_t> n1s(qks.size());
        bool has_ok = false;
        for (size_t i = 0; i < qks.size(); ++i) {
            n1s[i] = D.closed_out(qks[i]);
            if (n1s[i] == full) has_ok = true;
        }
        if (has_ok) {
            has_outkernel++;
            // Check if out-kernel K has a disjoint QK (Lane 129 Thm 4!)
            bool any_ok_has_disj = false;
            for (size_t i = 0; i < qks.size(); ++i) {
                if (n1s[i] != full) continue;
                for (size_t j = 0; j < qks.size(); ++j)
                    if ((qks[i] & qks[j]) == 0) { any_ok_has_disj = true; break; }
                if (any_ok_has_disj) break;
            }
            if (!any_ok_has_disj) ok_exists_disj_qk_fails++;
            continue;
        }
        no_ok_tested++;
        // Test 20 random weights w
        for (int wt = 0; wt < 20; ++wt) {
            vector<int> w(n), c(n);
            int W = 0, Csum = 0;
            for (int i = 0; i < n; ++i) {
                w[i] = (rng() % 3 == 0) ? (rng() % 10) : 0;
                c[i] = (rng() % 3 == 0) ? (rng() % 10) : 0;
                W += w[i]; Csum += c[i];
            }
            if (W == 0) { w[0] = 1; W = 1; }
            // Find Q* maximizing w(N+[Q])
            int best_w = -1, best_i = -1;
            for (size_t i = 0; i < qks.size(); ++i) {
                int s = 0;
                for (int v = 0; v < n; ++v) if ((n1s[i] >> v) & 1u) s += w[v];
                if (s > best_w) { best_w = s; best_i = i; }
            }
            // Check if there is a disjoint Q2 with w(N+[Q*]) + w(N+[Q2]) >= W
            int best_disj = -1;
            for (size_t j = 0; j < qks.size(); ++j) {
                if ((qks[best_i] & qks[j]) != 0) continue;
                int s = 0;
                for (int v = 0; v < n; ++v) if ((n1s[j] >> v) & 1u) s += w[v];
                best_disj = max(best_disj, s);
            }
            if (best_disj == -1) no_ok_no_disj++;
            else if (best_w + best_disj < W) no_ok_pair_fail++;

            // Also check Q* -> Q2_hat for (w, c):
            // Find Q1 maximizing 2*w(N+[Q]) - 2*c(Q) - W + Csum? No, that's tautological.
            // Check if Q1 = argmax w(N+[Q]) has Psi(Q1) >= 0 OR exists Q2 in Q(C[U]) with Psi(Q2_hat) >= 0:
            auto psi = [&](uint32_t q) {
                uint32_t n1 = D.closed_out(q);
                int sw = 0, sc = 0;
                for (int v = 0; v < n; ++v) {
                    if ((n1 >> v) & 1u) sw += w[v];
                    if ((q >> v) & 1u) sc += c[v];
                }
                return 2 * sw - W + Csum - 2 * sc;
            };
            if (psi(qks[best_i]) < 0) {
                uint32_t U = (~n1s[best_i]) & full;
                vector<int> n2o;
                Digraph HU = D.induced(U, n2o);
                auto uqks = enumerate_qks(HU);
                bool found = false;
                for (uint32_t qu : uqks) {
                    uint32_t q2 = 0;
                    for (int j = 0; j < HU.n; ++j) if ((qu >> j) & 1u) q2 |= (1u << n2o[j]);
                    uint32_t q2hat = q2 | (qks[best_i] & ~D.closed_out(q2));
                    if (psi(q2hat) >= 0) { found = true; break; }
                }
                if (!found) q2hat_fail++;
            }
        }
    }
    cout << "tested=" << tested << ", has_outkernel=" << has_outkernel
         << " (ok_no_disj_qk=" << ok_exists_disj_qk_fails << ")\n";
    cout << "no_ok_tested=" << no_ok_tested
         << ", no_ok_no_disj=" << no_ok_no_disj
         << ", no_ok_pair_fail=" << no_ok_pair_fail
         << ", q2hat_fail=" << q2hat_fail << "\n";
    return 0;
}
