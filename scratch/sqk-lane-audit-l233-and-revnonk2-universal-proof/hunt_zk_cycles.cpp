#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[24], in[24];
    Digraph(int n_ = 0) : n(n_) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    bool is_sf() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    bool is_acyclic(uint32_t mask) const {
        uint32_t rem = mask;
        while (rem) {
            uint32_t srcs = 0, tmp = rem;
            while (tmp) {
                int v = __builtin_ctz(tmp); tmp &= tmp - 1;
                if ((in[v] & rem) == 0) srcs |= (1u << v);
            }
            if (!srcs) return false;
            rem &= ~srcs;
        }
        return true;
    }
    uint32_t nplus_set(uint32_t S) const {
        uint32_t res = 0;
        while (S) { int v = __builtin_ctz(S); S &= S - 1; res |= out[v]; }
        return res;
    }
    uint32_t dag_kernel(uint32_t mask) const {
        uint32_t rem = mask, ker = 0;
        while (rem) {
            uint32_t srcs = 0, tmp = rem;
            while (tmp) {
                int v = __builtin_ctz(tmp); tmp &= tmp - 1;
                if ((in[v] & rem) == 0) srcs |= (1u << v);
            }
            ker |= srcs;
            rem &= ~(srcs | nplus_set(srcs));
        }
        return ker;
    }
    uint32_t dag_sources(uint32_t mask) const {
        uint32_t srcs = 0, tmp = mask;
        while (tmp) {
            int v = __builtin_ctz(tmp); tmp &= tmp - 1;
            if ((in[v] & mask) == 0) srcs |= (1u << v);
        }
        return srcs;
    }
    uint32_t bad_set(uint32_t V1) const {
        uint32_t all = (1u << n) - 1u;
        uint32_t V2 = all ^ V1;
        uint32_t K2 = dag_kernel(V2);
        uint32_t X = V2 & ~nplus_set(V1);
        return K2 & dag_sources(X);
    }
    uint32_t block_swap(uint32_t V1, int s) const {
        uint32_t all = (1u << n) - 1u;
        uint32_t V2 = all ^ V1;
        uint32_t S = 0, tmp = V1;
        while (tmp) {
            int u = __builtin_ctz(tmp); tmp &= tmp - 1;
            if ((in[u] & V2) == (1u << s)) S |= (1u << u);
        }
        return (V1 ^ S) | (1u << s);
    }
    bool is_cic_2dicol(uint32_t V1) const {
        uint32_t all = (1u << n) - 1u;
        uint32_t V2 = all ^ V1;
        if ((V1 & ~nplus_set(V2)) != 0) return false;
        return is_acyclic(V1) && is_acyclic(V2);
    }
};

bool has_cycle_from(const Digraph& D, uint32_t start_V1, vector<uint32_t>& cyc_st, vector<int>& cyc_piv) {
    unordered_map<uint32_t, int> sid;
    vector<uint32_t> states;
    vector<vector<pair<int, int>>> adj;
    auto gid = [&](uint32_t st) {
        auto it = sid.find(st);
        if (it != sid.end()) return it->second;
        int id = (int)states.size();
        sid[st] = id; states.push_back(st); adj.emplace_back();
        return id;
    };
    int root = gid(start_V1);
    queue<int> q; q.push(root);
    while (!q.empty() && states.size() < 400) {
        int u = q.front(); q.pop();
        uint32_t V1 = states[u], B = D.bad_set(V1);
        while (B) {
            int s = __builtin_ctz(B); B &= B - 1;
            uint32_t nV1 = D.block_swap(V1, s);
            bool is_new = (sid.find(nV1) == sid.end());
            int v = gid(nV1);
            adj[u].push_back({s, v});
            if (is_new && states.size() < 400) q.push(v);
        }
    }
    int m = (int)states.size();
    vector<int> col(m, 0), par(m, -1), pp(m, -1);
    function<bool(int)> dfs = [&](int u) -> bool {
        col[u] = 1;
        for (auto [s, v] : adj[u]) {
            if (col[v] == 1) {
                cyc_st.clear(); cyc_piv.clear();
                cyc_st.push_back(states[v]); cyc_piv.push_back(s);
                int cur = u;
                while (cur != v) {
                    cyc_st.push_back(states[cur]); cyc_piv.push_back(pp[cur]);
                    cur = par[cur];
                }
                reverse(cyc_st.begin(), cyc_st.end());
                reverse(cyc_piv.begin(), cyc_piv.end());
                return true;
            }
            if (col[v] == 0) { par[v] = u; pp[v] = s; if (dfs(v)) return true; }
        }
        col[u] = 2;
        return false;
    };
    return dfs(root);
}

void print_digraph(const Digraph& D, uint32_t V1) {
    cout << "n=" << D.n << " start_V1=" << V1 << " arcs=[";
    bool first = true;
    for (int u = 0; u < D.n; u++)
        for (int v = 0; v < D.n; v++)
            if ((D.out[u] >> v) & 1u) {
                if (!first) cout << ",";
                first = false;
                cout << "(" << u << "," << v << ")";
            }
    cout << "]\n";
}

int main() {
    mt19937 rng(202612052);
    auto t0 = chrono::steady_clock::now();
    auto elapsed = [&]() { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };

    int found = 0;
    long long checked = 0;

    // Test Z_k-invariant digraphs with m orbits (vertex (o, i) = o*k + i)
    vector<pair<int,int>> configs = {
        {3,2}, {4,2}, {5,2}, {6,2}, {7,2}, {8,2},
        {3,3}, {4,3}, {5,3}, {6,3},
        {3,4}, {4,4}, {5,4}, {6,4},
        {5,1}, {6,1}, {7,1}, {8,1}, {9,1}, {10,1}, {12,1}
    };

    for (auto [k, m] : configs) {
        int n = k * m;
        if (n > 24) continue;
        // Orbit arcs: (o1, o2, shift) where (o1, i) -> (o2, (i+shift)%k), excluding (o1==o2 && shift==0)
        vector<tuple<int,int,int>> oarcs;
        for (int o1 = 0; o1 < m; o1++)
            for (int o2 = 0; o2 < m; o2++)
                for (int sh = 0; sh < k; sh++)
                    if (!(o1 == o2 && sh == 0))
                        oarcs.push_back({o1, o2, sh});

        int E = (int)oarcs.size();
        bool exhaustive = (E <= 16);
        long long trials = exhaustive ? (1LL << E) : 120000;

        // Candidate starting V1 masks: contiguous blocks in each orbit
        vector<uint32_t> cand_V1;
        for (int r0 = 1; r0 < k; r0++) {
            uint32_t base = ((1u << r0) - 1u);
            cand_V1.push_back(base);
            if (m >= 2) {
                cand_V1.push_back(base | (base << k));
                cand_V1.push_back(base | (((1u << k) - 1u) << k));
                // shifted second orbit
                uint32_t sh1 = 0;
                for (int i = 0; i < r0; i++) sh1 |= (1u << ((i + 1) % k));
                cand_V1.push_back(base | (sh1 << k));
            }
            if (m >= 3) {
                cand_V1.push_back(base | (base << k) | (base << (2*k)));
            }
        }

        int local_found = 0;
        for (long long t = 0; t < trials && elapsed() < 15.0 && local_found == 0; t++) {
            Digraph D(n);
            if (exhaustive) {
                for (int e = 0; e < E; e++) {
                    if ((t >> e) & 1LL) {
                        auto [o1, o2, sh] = oarcs[e];
                        for (int i = 0; i < k; i++)
                            D.add_arc(o1 * k + i, o2 * k + ((i + sh) % k));
                    }
                }
            } else {
                double p = 0.08 + 0.35 * ((t % 10) / 9.0);
                for (int e = 0; e < E; e++) {
                    if ((double)(rng() % 10000) / 10000.0 < p) {
                        auto [o1, o2, sh] = oarcs[e];
                        for (int i = 0; i < k; i++)
                            D.add_arc(o1 * k + i, o2 * k + ((i + sh) % k));
                    }
                }
            }
            if (!D.is_sf()) continue;
            for (uint32_t V1 : cand_V1) {
                if (!D.is_cic_2dicol(V1)) continue;
                checked++;
                if (D.bad_set(V1) == 0) continue;
                vector<uint32_t> cs; vector<int> cp;
                if (has_cycle_from(D, V1, cs, cp)) {
                    found++;
                    local_found++;
                    cout << "!!! Z_" << k << " (m=" << m << ", n=" << n << ") CYCLE FOUND (len=" << cs.size() << ") !!!\n";
                    print_digraph(D, V1);
                    for (size_t i = 0; i < cs.size(); i++)
                        cout << "  step " << i << ": V1=" << cs[i] << " piv=" << cp[i] << "\n";
                    break;
                }
            }
        }
    }
    cout << "Z_k search done in " << elapsed() << "s: checked=" << checked << " valid CIC starts, cycles_found=" << found << "\n";
    return 0;
}
