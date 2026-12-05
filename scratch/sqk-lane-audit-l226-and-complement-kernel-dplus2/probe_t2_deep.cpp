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
    bool is_sf() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    bool is_sc() const {
        if (n <= 1) return true;
        uint32_t vis = 1u, q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = out[u] & ~vis; vis |= nxt; q |= nxt; }
        if (vis != ((1u << n) - 1u)) return false;
        vis = 1u; q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = in[u] & ~vis; vis |= nxt; q |= nxt; }
        return vis == ((1u << n) - 1u);
    }
};

bool is_dag(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask;
    while (rem) {
        uint32_t sources = 0, m = rem;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; if ((D.in[u] & rem) == 0) sources |= (1u << u); }
        if (!sources) return false;
        rem &= ~sources;
    }
    return true;
}

bool is_indep(const Digraph& D, uint32_t Q) {
    uint32_t m = Q;
    while (m) { int u = __builtin_ctz(m); m &= m - 1; if (D.out[u] & Q) return false; }
    return true;
}

uint32_t nplus_closed(const Digraph& D, uint32_t Q) {
    uint32_t cov = Q, m = Q;
    while (m) { int u = __builtin_ctz(m); m &= m - 1; cov |= D.out[u]; }
    return cov;
}

bool is_qk(const Digraph& D, uint32_t Q) {
    if (!is_indep(D, Q)) return false;
    uint32_t r1 = nplus_closed(D, Q);
    uint32_t r2 = nplus_closed(D, r1);
    return r2 == ((1u << D.n) - 1u);
}

bool has_odd_directed_cycle(const Digraph& D, uint32_t submask) {
    int n = D.n;
    vector<uint32_t> reach(n, 0);
    for (int i = 0; i < n; ++i) {
        if (!(submask & (1u << i))) continue;
        uint32_t vis = 0, q = (1u << i);
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = (D.out[u] & submask) & ~vis; vis |= nxt; q |= nxt; }
        reach[i] = vis;
    }
    uint32_t seen = 0;
    for (int i = 0; i < n; ++i) {
        if (!(submask & (1u << i)) || (seen & (1u << i))) continue;
        uint32_t scc = (1u << i);
        for (int j = 0; j < n; ++j)
            if ((submask & (1u << j)) && (reach[i] & (1u << j)) && (reach[j] & (1u << i))) scc |= (1u << j);
        seen |= scc;
        if (__builtin_popcount(scc) == 1) continue;
        vector<int> col(n, -1);
        queue<int> qu; col[i] = 0; qu.push(i);
        while (!qu.empty()) {
            int u = qu.front(); qu.pop();
            uint32_t adj = (D.out[u] | D.in[u]) & scc;
            while (adj) {
                int v = __builtin_ctz(adj); adj &= adj - 1;
                if (col[v] == -1) { col[v] = 1 - col[u]; qu.push(v); }
                else if (col[v] == col[u]) return true;
            }
        }
    }
    return false;
}

bool solve_out_kernel(const Digraph& D, uint32_t uncov, uint32_t avail, uint32_t& outK) {
    if (uncov == 0) return true;
    int best_v = -1, best_deg = 100;
    uint32_t m = uncov;
    while (m) {
        int v = __builtin_ctz(m); m &= m - 1;
        uint32_t covs = (D.in[v] | (1u << v)) & avail;
        int c = __builtin_popcount(covs);
        if (c == 0) return false;
        if (c < best_deg) { best_deg = c; best_v = v; if (c == 1) break; }
    }
    uint32_t covs = (D.in[best_v] | (1u << best_v)) & avail;
    while (covs) {
        int u = __builtin_ctz(covs); covs &= covs - 1;
        uint32_t new_uncov = uncov & ~(D.out[u] | (1u << u));
        uint32_t new_avail = avail & ~(D.out[u] | D.in[u] | (1u << u));
        if (solve_out_kernel(D, new_uncov, new_avail, outK)) {
            outK |= (1u << u);
            return true;
        }
    }
    return false;
}

void enum_qks(const Digraph& D, int idx, uint32_t Q, uint32_t banned, vector<uint32_t>& qks) {
    if (idx == D.n) { if (is_qk(D, Q)) qks.push_back(Q); return; }
    enum_qks(D, idx + 1, Q, banned, qks);
    if (!(banned & (1u << idx)))
        enum_qks(D, idx + 1, Q | (1u << idx), banned | D.out[idx] | D.in[idx] | (1u << idx), qks);
}

uint64_t canon6(const Digraph& D) {
    int p[6] = {0,1,2,3,4,5};
    uint64_t best = ~0ULL;
    do {
        uint64_t code = 0;
        for (int i = 0; i < 6; ++i) {
            uint32_t row = 0, o = D.out[p[i]];
            for (int j = 0; j < 6; ++j) if (o & (1u << p[j])) row |= (1u << j);
            code = (code << 6) | row;
        }
        if (code < best) best = code;
    } while (next_permutation(p, p + 6));
    return best;
}

int main() {
    // 1. Check ALL general SF Delta^+<=2 digraphs for n <= 5 for OCT-QK!
    for (int n = 2; n <= 5; ++n) {
        vector<vector<uint32_t>> choices(n);
        for (int u = 0; u < n; ++u) {
            choices[u].push_back(0); // sinks allowed? Wait: SF allows sinks!
            for (int v = 0; v < n; ++v) if (v != u) choices[u].push_back(1u << v);
            for (int v = 0; v < n; ++v) if (v != u)
                for (int w = v + 1; w < n; ++w) if (w != u)
                    choices[u].push_back((1u << v) | (1u << w));
        }
        // For n=5, 11^5 = 161051, super fast!
        int sf_cnt = 0, oct_fail = 0, ck_fail = 0;
        Digraph cur(n), first_ce(0);
        function<void(int)> dfs = [&](int u) {
            if (u == n) {
                if (!cur.is_sf()) return;
                sf_cnt++;
                vector<uint32_t> qks;
                enum_qks(cur, 0, 0, 0, qks);
                uint32_t full = (1u << n) - 1u;
                bool oct = false, ck = false;
                for (uint32_t Q : qks) {
                    if (!oct && !has_odd_directed_cycle(cur, full ^ Q)) oct = true;
                    uint32_t K = 0;
                    if (!ck && solve_out_kernel(cur, full ^ Q, full ^ Q, K)) ck = true;
                    if (oct && ck) break;
                }
                if (!oct) { oct_fail++; if (first_ce.n == 0) first_ce = cur; }
                if (!ck) ck_fail++;
                return;
            }
            for (uint32_t mask : choices[u]) {
                cur.out[u] = mask;
                for (int v = 0; v < n; ++v) if (mask & (1u << v)) cur.in[v] |= (1u << u);
                dfs(u + 1);
                for (int v = 0; v < n; ++v) if (mask & (1u << v)) cur.in[v] &= ~(1u << u);
            }
        };
        dfs(0);
        cout << "Exh Gen SF Delta^+<=2 n=" << n << ": total=" << sf_cnt
             << " OCT-QK_fail=" << oct_fail << " CompKer_fail=" << ck_fail << "\n";
        if (first_ce.n > 0) {
            cout << "  First n=" << n << " OCT-QK CE arcs:";
            for (int u = 0; u < n; ++u) for (int v = 0; v < n; ++v)
                if (first_ce.out[u] & (1u << v)) cout << " " << u << "->" << v;
            cout << "\n";
        }
    }

    // 2. Inspect all 8 n=6 OriSC OCT-QK CEs
    vector<Digraph> exh6;
    unordered_set<uint64_t> seen;
    vector<vector<uint32_t>> choices6(6);
    for (int u = 0; u < 6; ++u) {
        for (int v = 0; v < 6; ++v) if (v != u) choices6[u].push_back(1u << v);
        for (int v = 0; v < 6; ++v) if (v != u)
            for (int w = v + 1; w < 6; ++w) if (w != u)
                choices6[u].push_back((1u << v) | (1u << w));
    }
    Digraph cur(6);
    function<void(int)> gen6 = [&](int u) {
        if (u == 6) {
            if (!cur.is_sc()) return;
            if (seen.insert(canon6(cur)).second) exh6.push_back(cur);
            return;
        }
        for (uint32_t mask : choices6[u]) {
            bool ok = true;
            for (int v = 0; v < u; ++v) if ((mask & (1u << v)) && (cur.out[v] & (1u << u))) { ok = false; break; }
            if (!ok) continue;
            cur.out[u] = mask;
            for (int v = 0; v < 6; ++v) if (mask & (1u << v)) cur.in[v] |= (1u << u);
            gen6(u + 1);
            for (int v = 0; v < 6; ++v) if (mask & (1u << v)) cur.in[v] &= ~(1u << u);
        }
    };
    gen6(0);
    cout << "\nAll n=6 OriSC OCT-QK counterexamples:\n";
    int idx = 0;
    for (const auto& D : exh6) {
        vector<uint32_t> qks; enum_qks(D, 0, 0, 0, qks);
        uint32_t full = 63;
        bool oct = false;
        for (uint32_t Q : qks) if (!has_odd_directed_cycle(D, full ^ Q)) { oct = true; break; }
        if (!oct) {
            idx++;
            cout << "  #" << idx << " (|QKs|=" << qks.size() << ") arcs:";
            for (int u = 0; u < 6; ++u) for (int v = 0; v < 6; ++v)
                if (D.out[u] & (1u << v)) cout << " " << u << "->" << v;
            cout << "\n";
            // Print QKs and their complement kernels
            for (uint32_t Q : qks) {
                uint32_t K = 0;
                bool hasK = solve_out_kernel(D, full ^ Q, full ^ Q, K);
                if (hasK) {
                    cout << "    QK={";
                    for (int u=0;u<6;++u) if (Q&(1u<<u)) cout << u << ",";
                    cout << "} -> CompKer K={";
                    for (int u=0;u<6;++u) if (K&(1u<<u)) cout << u << ",";
                    cout << "}\n";
                }
            }
        }
    }
    return 0;
}
