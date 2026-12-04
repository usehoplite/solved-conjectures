#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
};

bool is_sc(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    uint32_t vis = 1, q = 1;
    while (q) {
        int u = __builtin_ctz(q); q &= q - 1;
        uint32_t nxt = D.out[u] & ~vis;
        vis |= nxt; q |= nxt;
    }
    if (vis != all) return false;
    vis = 1; q = 1;
    while (q) {
        int u = __builtin_ctz(q); q &= q - 1;
        uint32_t nxt = D.in[u] & ~vis;
        vis |= nxt; q |= nxt;
    }
    return vis == all;
}

bool is_2conn(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    for (int skip = 0; skip < n; ++skip) {
        int start = (skip == 0 ? 1 : 0);
        uint32_t vis = (1u << start), q = (1u << start);
        uint32_t forbid = (1u << skip);
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            uint32_t nxt = (D.out[u] | D.in[u]) & ~vis & ~forbid;
            vis |= nxt; q |= nxt;
        }
        if ((vis | forbid) != all) return false;
    }
    return true;
}

bool is_acyclic_mask(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask;
    while (rem) {
        uint32_t sinks = 0;
        for (uint32_t m = rem; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            if ((D.out[v] & rem) == 0) sinks |= (1u << v);
        }
        if (!sinks) return false;
        rem ^= sinks;
    }
    return true;
}

bool is_2acyclic(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    for (uint32_t A = 1; A < (1u << n); A += 2) {
        if (is_acyclic_mask(D, A) && is_acyclic_mask(D, all ^ A)) return true;
    }
    return false;
}

vector<uint32_t> get_all_qks(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    vector<uint32_t> res;
    function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t Q, uint32_t forbidden, uint32_t n1) {
        if (idx == n) {
            uint32_t cov = Q | n1;
            uint32_t n2 = 0;
            for (uint32_t m = n1; m; m &= m - 1) n2 |= D.out[__builtin_ctz(m)];
            if ((cov | n2) == all) res.push_back(Q);
            return;
        }
        dfs(idx + 1, Q, forbidden, n1);
        if (!((forbidden >> idx) & 1u)) {
            dfs(idx + 1, Q | (1u << idx), forbidden | (1u << idx) | D.out[idx] | D.in[idx], n1 | D.out[idx]);
        }
    };
    dfs(0, 0, 0, 0);
    return res;
}

struct Q1Stats {
    int num_qks = 0;
    int num_good_general = 0;
    int num_good_pure_k2 = 0;
    bool max_size_good = false;
    bool all_max_size_good = true;
    bool max_L1_good = false;
    bool all_max_L1_good = true;
    bool min_L2_good = false;
    bool all_min_L2_good = true;
    bool min_size_good = false;
    bool all_min_size_good = true;
    bool max_L2_good = false;
    bool all_max_L2_good = true;
};

Q1Stats analyze_graph(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    auto qks = get_all_qks(D);
    int m = (int)qks.size();
    vector<uint32_t> np(m);
    vector<int> sz(m), l1sz(m), l2sz(m);
    int max_sz = 0, min_sz = n+1, max_l1 = -1, min_l2 = n+1, max_l2 = -1;
    for (int i = 0; i < m; ++i) {
        uint32_t c = qks[i];
        for (uint32_t x = qks[i]; x; x &= x - 1) c |= D.out[__builtin_ctz(x)];
        np[i] = c;
        sz[i] = __builtin_popcount(qks[i]);
        l1sz[i] = __builtin_popcount(c ^ qks[i]);
        l2sz[i] = n - __builtin_popcount(c);
        max_sz = max(max_sz, sz[i]);
        min_sz = min(min_sz, sz[i]);
        max_l1 = max(max_l1, l1sz[i]);
        min_l2 = min(min_l2, l2sz[i]);
        max_l2 = max(max_l2, l2sz[i]);
    }
    Q1Stats st;
    st.num_qks = m;
    for (int i = 0; i < m; ++i) {
        uint32_t L2 = all ^ np[i];
        bool good_gen = false, good_pure = false;
        for (int j = 0; j < m; ++j) {
            if ((qks[i] & qks[j]) == 0 && (np[i] | np[j]) == all) {
                good_gen = true;
                uint32_t K2 = qks[j] & L2;
                uint32_t npK2 = K2;
                for (uint32_t x = K2; x; x &= x - 1) npK2 |= D.out[__builtin_ctz(x)];
                if ((L2 & ~npK2) == 0) {
                    good_pure = true;
                    break;
                }
            }
        }
        if (good_gen) st.num_good_general++;
        if (good_pure) st.num_good_pure_k2++;
        if (sz[i] == max_sz) { if (good_gen) st.max_size_good = true; else st.all_max_size_good = false; }
        if (sz[i] == min_sz) { if (good_gen) st.min_size_good = true; else st.all_min_size_good = false; }
        if (l1sz[i] == max_l1) { if (good_gen) st.max_L1_good = true; else st.all_max_L1_good = false; }
        if (l2sz[i] == min_l2) { if (good_gen) st.min_L2_good = true; else st.all_min_L2_good = false; }
        if (l2sz[i] == max_l2) { if (good_gen) st.max_L2_good = true; else st.all_max_L2_good = false; }
    }
    return st;
}

Digraph rand_3inreg(int n, mt19937& rng) {
    while (true) {
        Digraph D(n);
        bool ok = true;
        vector<int> cand(n);
        iota(cand.begin(), cand.end(), 0);
        for (int v = 0; v < n; ++v) {
            shuffle(cand.begin(), cand.end(), rng);
            int added = 0;
            for (int u : cand) {
                if (u == v) continue;
                if ((D.out[v] >> u) & 1u) continue;
                D.add_arc(u, v);
                if (++added == 3) break;
            }
            if (added < 3) { ok = false; break; }
        }
        if (ok && is_sc(D) && is_2conn(D)) return D;
    }
}

int main() {
    mt19937 rng(42);
    for (int n : {9, 10, 11, 12}) {
        int trials = (n <= 10 ? 15000 : 10000);
        int min_good_gen = 1e9, min_good_pure = 1e9;
        int fail_max_sz = 0, fail_all_max_sz = 0;
        int fail_min_sz = 0, fail_all_min_sz = 0;
        int fail_max_L1 = 0, fail_all_max_L1 = 0;
        int fail_min_L2 = 0, fail_all_min_L2 = 0;
        int fail_max_L2 = 0, fail_all_max_L2 = 0;
        Digraph worst;
        for (int t = 0; t < trials; ++t) {
            auto D = rand_3inreg(n, rng);
            auto st = analyze_graph(D);
            if (st.num_good_general < min_good_gen) {
                min_good_gen = st.num_good_general;
                worst = D;
            }
            min_good_pure = min(min_good_pure, st.num_good_pure_k2);
            if (!st.max_size_good) fail_max_sz++;
            if (!st.all_max_size_good) fail_all_max_sz++;
            if (!st.min_size_good) fail_min_sz++;
            if (!st.all_min_size_good) fail_all_min_sz++;
            if (!st.max_L1_good) fail_max_L1++;
            if (!st.all_max_L1_good) fail_all_max_L1++;
            if (!st.min_L2_good) fail_min_L2++;
            if (!st.all_min_L2_good) fail_all_min_L2++;
            if (!st.max_L2_good) fail_max_L2++;
            if (!st.all_max_L2_good) fail_all_max_L2++;
        }
        cout << "n=" << n << " (" << trials << " 2-conn SC 3-in-reg):"
             << " min_good_gen=" << min_good_gen
             << " min_good_pureK2=" << min_good_pure
             << " | fails(exists/all): max|Q|=" << fail_max_sz << "/" << fail_all_max_sz
             << " min|Q|=" << fail_min_sz << "/" << fail_all_min_sz
             << " max|L1|=" << fail_max_L1 << "/" << fail_all_max_L1
             << " min|L2|=" << fail_min_L2 << "/" << fail_all_min_L2
             << " max|L2|=" << fail_max_L2 << "/" << fail_all_max_L2 << "\n";
        if (n <= 10) {
            cout << "  worst n=" << n << " (2acyc=" << is_2acyclic(worst) << ") out-masks: ";
            for (int i = 0; i < n; ++i) cout << worst.out[i] << (i+1<n?",":"");
            cout << "\n";
        }
    }
    return 0;
}
