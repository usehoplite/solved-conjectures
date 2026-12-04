#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in, und;
    vector<long long> w;
    long long wV;
    void init(int N) {
        n = N;
        out.assign(n, 0); in.assign(n, 0); und.assign(n, 0);
        w.assign(n, 1); wV = n;
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v); in[v] |= (1ULL << u);
        und[u] |= (1ULL << v); und[v] |= (1ULL << u);
    }
    void recompute_wV() {
        wV = 0; for (int i = 0; i < n; i++) wV += w[i];
    }
    bool is_source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    uint64_t cov_mask(uint64_t S) const {
        uint64_t C = S, tmp = S;
        while (tmp) { int v = __builtin_ctzll(tmp); tmp &= tmp - 1; C |= out[v]; }
        return C;
    }
    bool is_qk(uint64_t S) const {
        uint64_t C = cov_mask(S);
        uint64_t C2 = C, tmp = C & ~S;
        while (tmp) { int v = __builtin_ctzll(tmp); tmp &= tmp - 1; C2 |= out[v]; }
        return C2 == ((1ULL << n) - 1);
    }
    long long weight(uint64_t mask) const {
        long long s = 0;
        while (mask) { int v = __builtin_ctzll(mask); mask &= mask - 1; s += w[v]; }
        return s;
    }
};

struct Dinic {
    struct Edge { int to, rev; long long cap; };
    int N;
    vector<vector<Edge>> g;
    vector<int> lvl, ptr;
    Dinic(int n) : N(n), g(n), lvl(n), ptr(n) {}
    void add_edge(int u, int v, long long cap) {
        g[u].push_back({v, (int)g[v].size(), cap});
        g[v].push_back({u, (int)g[u].size() - 1, 0});
    }
    bool bfs(int s, int t) {
        fill(lvl.begin(), lvl.end(), -1);
        queue<int> q; lvl[s] = 0; q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (auto &e : g[u]) if (e.cap > 0 && lvl[e.to] < 0) { lvl[e.to] = lvl[u] + 1; q.push(e.to); }
        }
        return lvl[t] >= 0;
    }
    long long dfs(int u, int t, long long pushed) {
        if (!pushed || u == t) return pushed;
        for (int &cid = ptr[u]; cid < (int)g[u].size(); cid++) {
            auto &e = g[u][cid];
            if (e.cap > 0 && lvl[e.to] == lvl[u] + 1) {
                long long tr = dfs(e.to, t, min(pushed, e.cap));
                if (tr > 0) { e.cap -= tr; g[e.to][e.rev].cap += tr; return tr; }
            }
        }
        return 0;
    }
    long long max_flow(int s, int t) {
        long long flow = 0;
        while (bfs(s, t)) {
            fill(ptr.begin(), ptr.end(), 0);
            while (long long pushed = dfs(s, t, (1LL << 60))) flow += pushed;
        }
        return flow;
    }
};

struct HallRes {
    long long deficit;
    uint64_t minA, maxA;
};

HallRes check_hall(const Digraph &H, uint64_t S) {
    uint64_t all = (1ULL << H.n) - 1;
    uint64_t C = H.cov_mask(S);
    uint64_t U = all & ~C;
    int s = H.n, t = H.n + 1;
    Dinic d(H.n + 2);
    long long wU = 0;
    const long long INF = (1LL << 55);
    for (int u = 0; u < H.n; u++) {
        if (U & (1ULL << u)) {
            d.add_edge(s, u, H.w[u]);
            wU += H.w[u];
            uint64_t nb = H.und[u] & C;
            while (nb) { int c = __builtin_ctzll(nb); nb &= nb - 1; d.add_edge(u, c, INF); }
        } else {
            d.add_edge(u, t, H.w[u]);
        }
    }
    long long mf = d.max_flow(s, t);
    long long def = wU - mf;
    vector<bool> vis(H.n + 2, false);
    queue<int> q; vis[s] = true; q.push(s);
    while (!q.empty()) {
        int u = q.front(); q.pop();
        for (auto &e : d.g[u]) if (e.cap > 0 && !vis[e.to]) { vis[e.to] = true; q.push(e.to); }
    }
    uint64_t minA = 0;
    for (int u = 0; u < H.n; u++) if ((U & (1ULL << u)) && vis[u]) minA |= (1ULL << u);
    vector<bool> rvis(H.n + 2, false);
    rvis[t] = true; q.push(t);
    while (!q.empty()) {
        int u = q.front(); q.pop();
        for (auto &e : d.g[u]) if (d.g[e.to][e.rev].cap > 0 && !rvis[e.to]) { rvis[e.to] = true; q.push(e.to); }
    }
    uint64_t maxA = 0;
    for (int u = 0; u < H.n; u++) if ((U & (1ULL << u)) && !rvis[u]) maxA |= (1ULL << u);
    return {def, minA, maxA};
}

struct CotreeNode {
    bool is_leaf, is_join;
    int v;
    vector<CotreeNode> ch;
    uint64_t mask;
};

CotreeNode build_cotree(vector<int> verts, bool must_join, mt19937_64 &rng) {
    CotreeNode node;
    node.mask = 0; for (int x : verts) node.mask |= (1ULL << x);
    if (verts.size() == 1) { node.is_leaf = true; node.is_join = false; node.v = verts[0]; return node; }
    node.is_leaf = false; node.is_join = must_join;
    int k = uniform_int_distribution<int>(2, min((int)verts.size(), 5))(rng);
    vector<vector<int>> parts(k);
    for (int i = 0; i < k; i++) parts[i].push_back(verts[i]);
    for (int i = k; i < (int)verts.size(); i++) parts[rng() % k].push_back(verts[i]);
    for (int i = 0; i < k; i++) node.ch.push_back(build_cotree(parts[i], !must_join, rng));
    return node;
}

void add_cotree_edges(const CotreeNode &node, Digraph &H, mt19937_64 &rng, double digon_p) {
    if (node.is_leaf) return;
    for (auto &c : node.ch) add_cotree_edges(c, H, rng, digon_p);
    if (node.is_join) {
        for (size_t i = 0; i < node.ch.size(); i++) {
            for (size_t j = i + 1; j < node.ch.size(); j++) {
                uint64_t m1 = node.ch[i].mask;
                while (m1) {
                    int u = __builtin_ctzll(m1); m1 &= m1 - 1;
                    uint64_t m2 = node.ch[j].mask;
                    while (m2) {
                        int v = __builtin_ctzll(m2); m2 &= m2 - 1;
                        double r = uniform_real_distribution<double>(0, 1)(rng);
                        if (r < digon_p) { H.add_arc(u, v); H.add_arc(v, u); }
                        else if (rng() & 1) H.add_arc(u, v);
                        else H.add_arc(v, u);
                    }
                }
            }
        }
    }
}

void enum_is(const Digraph &H, uint64_t cur, uint64_t avail, vector<uint64_t> &res) {
    if (cur) res.push_back(cur);
    uint64_t m = avail;
    while (m) {
        int v = __builtin_ctzll(m); m &= m - 1;
        enum_is(H, cur | (1ULL << v), m & ~H.und[v], res);
    }
}

int main() {
    mt19937_64 rng(2026120494ULL);

    int sf_trials = 0, sf_maxcov_not_qk = 0, sf_maxcov_fails_wh = 0;
    bool printed_sf_not_qk = false;
    for (int t = 0; t < 30000; t++) {
        int n = 6 + (t % 7);
        vector<int> verts(n); iota(verts.begin(), verts.end(), 0);
        CotreeNode root = build_cotree(verts, true, rng);
        Digraph H; H.init(n);
        add_cotree_edges(root, H, rng, (t % 4 == 0) ? 0.15 : 0.0);
        if (!H.is_source_free()) continue;
        for (int i = 0; i < n; i++) {
            int r = t % 3;
            if (r == 0) H.w[i] = uniform_int_distribution<long long>(1, 100)(rng);
            else if (r == 1) H.w[i] = 1LL << uniform_int_distribution<int>(0, 10)(rng);
            else H.w[i] = uniform_int_distribution<long long>(1, 5)(rng);
        }
        if (t % 2 == 0 && !root.ch[0].is_leaf) {
            uint64_t m0 = root.ch[0].mask;
            while (m0) { int v = __builtin_ctzll(m0); m0 &= m0 - 1; H.w[v] *= 10; }
        }
        H.recompute_wV();
        sf_trials++;

        vector<uint64_t> ISs;
        enum_is(H, 0, (1ULL << n) - 1, ISs);
        uint64_t bestIS = 0; long long bestISCov = -1;
        for (uint64_t S : ISs) {
            long long c = H.weight(H.cov_mask(S));
            if (c > bestISCov) { bestISCov = c; bestIS = S; }
        }
        if (!H.is_qk(bestIS)) {
            sf_maxcov_not_qk++;
            if (!printed_sf_not_qk) {
                printed_sf_not_qk = true;
                cout << "FOUND SOURCE-FREE COGRAPH where maxcov_IS is NOT QK! n=" << n << " wV=" << H.wV << " cov=" << bestISCov << "\n";
                cout << "  parts:";
                for (auto &ch : root.ch) cout << " " << bitset<16>(ch.mask).to_string().substr(16 - n);
                cout << "\n  bestIS=" << bitset<16>(bestIS).to_string().substr(16 - n)
                     << " covMask=" << bitset<16>(H.cov_mask(bestIS)).to_string().substr(16 - n) << "\n";
                cout << "  w:"; for (int i = 0; i < n; i++) cout << " " << H.w[i]; cout << "\n";
                cout << "  arcs:";
                for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (H.out[i] & (1ULL << j)) cout << " (" << i << "," << j << ")";
                cout << "\n";
            }
        }
        if (check_hall(H, bestIS).deficit > 0) sf_maxcov_fails_wh++;
    }
    cout << "[PART A SF Cograph] sf_trials=" << sf_trials
         << " sf_maxcov_not_qk=" << sf_maxcov_not_qk
         << " sf_maxcov_fails_wh=" << sf_maxcov_fails_wh << "\n";

    int c3_tested = 0, c3_cycles_any = 0, c3_cycles_ge_half = 0;
    bool printed_c3 = false;
    for (int t = 0; t < 30000; t++) {
        int b = (t % 3 == 0) ? 2 : ((t % 3 == 1) ? 3 : 4);
        int n = 3 * b;
        int sA = b / 2;
        vector<uint64_t> comp(n, 0);
        for (int r = 0; r < 3; r++) {
            int nr = (r + 1) % 3;
            for (int i = 0; i < sA; i++) {
                for (int j = sA; j < b; j++) {
                    int u = r * b + i, v = r * b + j;
                    comp[u] |= (1ULL << v); comp[v] |= (1ULL << u);
                    int u2 = nr * b + i, v2 = r * b + j;
                    comp[u2] |= (1ULL << v2); comp[v2] |= (1ULL << u2);
                }
            }
        }
        Digraph H; H.init(n);
        for (int i = 0; i < b; i++) {
            for (int j = i + 1; j < b; j++) {
                if (comp[i] & (1ULL << j)) continue;
                bool dir = rng() & 1;
                for (int r = 0; r < 3; r++) {
                    if (dir) H.add_arc(r * b + i, r * b + j);
                    else H.add_arc(r * b + j, r * b + i);
                }
            }
            for (int j = 0; j < b; j++) {
                if (comp[i] & (1ULL << (b + j))) continue;
                bool dir = rng() & 1;
                for (int r = 0; r < 3; r++) {
                    int nr = (r + 1) % 3;
                    if (dir) H.add_arc(r * b + i, nr * b + j);
                    else H.add_arc(nr * b + j, r * b + i);
                }
            }
        }
        vector<long long> bw(b);
        for (int i = 0; i < b; i++) bw[i] = uniform_int_distribution<long long>(1, 30)(rng);
        for (int r = 0; r < 3; r++) for (int i = 0; i < b; i++) H.w[r * b + i] = bw[i];
        H.recompute_wV();
        c3_tested++;

        vector<uint64_t> ISs;
        for (int i = 0; i < n; i++) {
            ISs.push_back(1ULL << i);
            for (int j = i + 1; j < n; j++) if (!(H.und[i] & (1ULL << j))) ISs.push_back((1ULL << i) | (1ULL << j));
        }

        for (int i = 0; i < b; i++) {
            uint64_t S = 1ULL << i;
            bool start_ge_half = (H.weight(H.cov_mask(S)) * 2 >= H.wV);
            uint64_t seen[30];
            int steps = 0;
            bool cyc = false;
            bool all_ge_half = start_ge_half;
            while (steps < 20) {
                for (int k = 0; k < steps; k++) if (seen[k] == S) { cyc = true; break; }
                if (cyc) break;
                seen[steps++] = S;
                if (H.weight(H.cov_mask(S)) * 2 < H.wV) all_ge_half = false;
                auto hr = check_hall(H, S);
                if (hr.deficit == 0) break;
                uint64_t A = hr.maxA;
                uint64_t bestIA = 0; long long bestIACov = -1;
                for (uint64_t I : ISs) {
                    if ((I & ~A) != 0) continue;
                    long long c = H.weight(H.cov_mask(I) & A);
                    if (c > bestIACov) { bestIACov = c; bestIA = I; }
                }
                uint64_t nuIA = bestIA, tmp = bestIA;
                while (tmp) { int v = __builtin_ctzll(tmp); tmp &= tmp - 1; nuIA |= H.und[v]; }
                S = bestIA | (S & ~nuIA);
            }
            if (cyc) {
                c3_cycles_any++;
                if (all_ge_half) c3_cycles_ge_half++;
                if (!printed_c3) {
                    printed_c3 = true;
                    cout << "FOUND C3-SYM ALPHA<=2 SWAP CYCLE! n=" << n << " all_ge_half=" << all_ge_half << " steps=" << steps << "\n";
                    cout << "  w:"; for (int k = 0; k < n; k++) cout << " " << H.w[k]; cout << "\n";
                    cout << "  cycle:";
                    for (int k = 0; k < steps; k++) cout << " " << seen[k];
                    cout << " -> " << S << "\n";
                }
                break;
            }
        }
    }
    cout << "[PART B C3-sym alpha<=2] tested=" << c3_tested
         << " c3_cycles_any=" << c3_cycles_any
         << " c3_cycles_ge_half=" << c3_cycles_ge_half << "\n";
    return 0;
}
