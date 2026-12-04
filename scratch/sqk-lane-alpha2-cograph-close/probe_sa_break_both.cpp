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
    uint64_t cov_mask(uint64_t S) const {
        uint64_t C = S, tmp = S;
        while (tmp) { int v = __builtin_ctzll(tmp); tmp &= tmp - 1; C |= out[v]; }
        return C;
    }
    uint64_t dom2_mask(uint64_t S) const {
        uint64_t C = cov_mask(S), C2 = C, tmp = C & ~S;
        while (tmp) { int v = __builtin_ctzll(tmp); tmp &= tmp - 1; C2 |= out[v]; }
        return C2;
    }
    bool is_qk(uint64_t S) const { return dom2_mask(S) == ((1ULL << n) - 1); }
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

struct HallRes { long long deficit; uint64_t minA; };

HallRes check_hall_sub(const Digraph &H, uint64_t sub, uint64_t S) {
    uint64_t C = H.cov_mask(S) & sub;
    uint64_t U = sub & ~C;
    int s = H.n, t = H.n + 1;
    Dinic d(H.n + 2);
    long long wU = 0;
    const long long INF = (1LL << 55);
    for (int u = 0; u < H.n; u++) {
        if (!(sub & (1ULL << u))) continue;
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
    return {def, minA};
}

HallRes check_hall(const Digraph &H, uint64_t S) {
    return check_hall_sub(H, (1ULL << H.n) - 1, S);
}

void enum_is(const Digraph &H, int idx, uint64_t avail, uint64_t cur, vector<uint64_t> &res) {
    if (cur) res.push_back(cur);
    uint64_t m = avail >> idx;
    while (m) {
        int off = __builtin_ctzll(m);
        int v = idx + off;
        m &= m - 1;
        uint64_t next_avail = avail & ~(H.und[v] | (1ULL << v));
        enum_is(H, v + 1, next_avail, cur | (1ULL << v), res);
    }
}

// TEST 1: Cograph Case-B SA trying to break:
// (A) bestQK = argmax_{Q in U_i (WH-IS(D_i) cap Q(H))} (cov, |C|)
// (B) existence of ANY Q in U_i (WH-IS(D_i) cap Q(H)) passing WH-WLQK(H)
void sa_cograph_bestqk(mt19937_64 &rng) {
    // Build Case-B joins: D1 = (T_a u T_b) or (E_r u T_a), D2 = T_c or (E_s u T_d)
    // Specifically test H'_6-like Case-B joins: D1 has non-trivial structure and m(D1) > m(V)/2!
    int bestqk_fails = 0, any_c2_fails = 0;
    for (int restart = 0; restart < 300; restart++) {
        int n1 = 5 + (restart % 4); // 5..8
        int n2 = 2 + ((restart / 4) % 4); // 2..5
        int n = n1 + n2;
        Digraph H; H.init(n);
        // D1 = 0..n1-1 is a disjoint union of 2 cliques (or 2 parts)
        int p1 = 2 + (rng() % (n1 - 3));
        for (int i = 0; i < p1; i++) for (int j = i + 1; j < p1; j++) {
            if (rng() & 1) H.add_arc(i, j); else H.add_arc(j, i);
        }
        for (int i = p1; i < n1; i++) for (int j = i + 1; j < n1; j++) {
            if (rng() & 1) H.add_arc(i, j); else H.add_arc(j, i);
        }
        // D2 = n1..n-1 is a clique (or disjoint union)
        for (int i = n1; i < n; i++) for (int j = i + 1; j < n; j++) {
            if (restart % 2 == 0) { if (rng() & 1) H.add_arc(i, j); else H.add_arc(j, i); }
        }
        // Join D1 bowtie D2
        for (int i = 0; i < n1; i++) for (int j = n1; j < n; j++) {
            if (rng() & 1) H.add_arc(i, j); else H.add_arc(j, i);
        }
        for (int i = 0; i < n1; i++) H.w[i] = uniform_int_distribution<long long>(10, 60)(rng);
        for (int j = n1; j < n; j++) H.w[j] = uniform_int_distribution<long long>(5, 40)(rng);
        H.recompute_wV();
        uint64_t m1 = (1ULL << n1) - 1;
        uint64_t m2 = ((1ULL << n) - 1) & ~m1;

        auto eval = [&](const Digraph &D) -> tuple<long long, bool, uint64_t> {
            uint64_t bestQK = 0; pair<long long, int> bestKey = {-1, -1};
            bool any_ok = false;
            for (uint64_t part : {m1, m2}) {
                vector<uint64_t> ISs;
                enum_is(D, 0, part, 0, ISs);
                for (uint64_t Q : ISs) {
                    if (!D.is_qk(Q)) continue;
                    if (check_hall_sub(D, part, Q).deficit > 0) continue;
                    uint64_t C = D.cov_mask(Q);
                    pair<long long, int> key = {D.weight(C), __builtin_popcountll(C)};
                    if (key > bestKey) { bestKey = key; bestQK = Q; }
                    if (check_hall(D, Q).deficit == 0) any_ok = true;
                }
            }
            if (bestQK == 0) return {1000000, any_ok, 0};
            return {check_hall(D, bestQK).deficit, any_ok, bestQK};
        };

        auto [def, any_ok, bq] = eval(H);
        for (int step = 0; step < 200; step++) {
            if (def > 0) {
                bestqk_fails++;
                if (bestqk_fails == 1) {
                    cout << "FOUND COGRAPH bestQK FAIL! n=" << n << " (n1=" << n1 << ",p1=" << p1 << ") def=" << def << " any_c2_ok=" << any_ok << " bq=" << bq << "\n";
                    cout << "  w:"; for (int i = 0; i < n; i++) cout << " " << H.w[i]; cout << "\n";
                    cout << "  arcs:";
                    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (H.out[i] & (1ULL << j)) cout << " (" << i << "," << j << ")";
                    cout << "\n";
                }
                if (!any_ok) {
                    any_c2_fails++;
                    cout << "FOUND COGRAPH ANY-C2 FAIL!\n";
                }
                break;
            }
            Digraph cand = H;
            if (rng() & 1) {
                int u = rng() % n, v = rng() % n;
                if (u != v && (cand.und[u] & (1ULL << v))) {
                    bool uv = cand.out[u] & (1ULL << v);
                    cand.out[u] &= ~(1ULL << v); cand.in[v] &= ~(1ULL << u);
                    cand.out[v] &= ~(1ULL << u); cand.in[u] &= ~(1ULL << v);
                    if (uv) cand.add_arc(v, u); else cand.add_arc(u, v);
                }
            } else {
                int u = rng() % n;
                cand.w[u] = max(1LL, min(300LL, cand.w[u] + uniform_int_distribution<long long>(-15, 25)(rng)));
                cand.recompute_wV();
            }
            auto [ndef, nany, nbq] = eval(cand);
            if (ndef >= def || uniform_real_distribution<double>(0, 1)(rng) < 0.05) {
                H = cand; def = ndef; any_ok = nany; bq = nbq;
            }
        }
    }
    cout << "[SA Cograph bestQK] bestqk_fails=" << bestqk_fails << " any_c2_fails=" << any_c2_fails << "\n";
}

// TEST 2: Alpha<=2 SA specifically pushing all_s_in_NU AND maxcov_IS deficit > 0!
void sa_alpha2_allbad_maxcov(mt19937_64 &rng) {
    int found_both = 0, found_gbp = 0;
    for (int restart = 0; restart < 300; restart++) {
        int n = 12 + (restart % 5); // 12..16
        Digraph H; H.init(n);
        vector<uint64_t> comp(n, 0);
        int k1 = n / 2;
        for (int i = 0; i < k1; i++) for (int j = k1; j < n; j++) {
            if (rng() % 100 < 50) { comp[i] |= (1ULL << j); comp[j] |= (1ULL << i); }
        }
        for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
            if (comp[i] & (1ULL << j)) continue;
            if (rng() & 1) H.add_arc(i, j); else H.add_arc(j, i);
        }
        for (int i = 0; i < n; i++) H.w[i] = uniform_int_distribution<long long>(1, 100)(rng);
        H.recompute_wV();

        auto eval = [&](const Digraph &D) -> tuple<int, long long, long long> {
            int bad_s = 0;
            for (int s = 0; s < D.n; s++) {
                auto hs = check_hall(D, 1ULL << s);
                if (hs.deficit > 0) {
                    uint64_t nua = 0, t2 = hs.minA;
                    while (t2) { int v = __builtin_ctzll(t2); t2 &= t2 - 1; nua |= D.und[v]; }
                    if (nua & (1ULL << s)) bad_s++;
                }
            }
            uint64_t bestS = 0; long long bestCov = -1;
            for (int i = 0; i < D.n; i++) {
                long long c = D.weight(D.cov_mask(1ULL << i));
                if (c > bestCov) { bestCov = c; bestS = 1ULL << i; }
                for (int j = i + 1; j < D.n; j++) {
                    if (D.und[i] & (1ULL << j)) continue;
                    long long c2 = D.weight(D.cov_mask((1ULL << i) | (1ULL << j)));
                    if (c2 > bestCov) { bestCov = c2; bestS = (1ULL << i) | (1ULL << j); }
                }
            }
            auto hr = check_hall(D, bestS);
            long long d2 = 0;
            if (hr.deficit > 0) {
                uint64_t A = hr.minA, C = D.cov_mask(bestS);
                uint64_t nuA = 0, tmp = A;
                while (tmp) { int v = __builtin_ctzll(tmp); tmp &= tmp - 1; nuA |= D.und[v]; }
                uint64_t K = C & ~nuA;
                uint64_t bestP = 0; long long bestPCov = -1;
                uint64_t ta = A;
                while (ta) {
                    int a = __builtin_ctzll(ta); ta &= ta - 1;
                    uint64_t tk = K;
                    while (tk) {
                        int k = __builtin_ctzll(tk); tk &= tk - 1;
                        long long cp = D.weight(D.cov_mask((1ULL << a) | (1ULL << k)));
                        if (cp > bestPCov) { bestPCov = cp; bestP = (1ULL << a) | (1ULL << k); }
                    }
                }
                d2 = check_hall(D, bestP).deficit;
            }
            return {bad_s, hr.deficit, d2};
        };

        auto [bs, d1, d2] = eval(H);
        long long sc = bs * 100 + (d1 > 0 ? 1000 + d1 : 0);
        for (int step = 0; step < 300; step++) {
            if (bs == n && d1 > 0) {
                found_both++;
                if (found_both == 1) {
                    cout << "FOUND ALPHA<=2 ALL_S_IN_NU + MAXCOV_FAIL! n=" << n << " d1=" << d1 << " d2=" << d2 << "\n";
                    cout << "  w:"; for (int i = 0; i < n; i++) cout << " " << H.w[i]; cout << "\n";
                    cout << "  arcs:";
                    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (H.out[i] & (1ULL << j)) cout << " (" << i << "," << j << ")";
                    cout << "\n";
                }
                break;
            }
            if (d1 > 0 && d2 > 0) found_gbp++;
            Digraph cand = H;
            if (rng() & 1) {
                int u = rng() % n, v = rng() % n;
                if (u != v && (cand.und[u] & (1ULL << v))) {
                    bool uv = cand.out[u] & (1ULL << v);
                    cand.out[u] &= ~(1ULL << v); cand.in[v] &= ~(1ULL << u);
                    cand.out[v] &= ~(1ULL << u); cand.in[u] &= ~(1ULL << v);
                    if (uv) cand.add_arc(v, u); else cand.add_arc(u, v);
                }
            } else {
                int u = rng() % n;
                cand.w[u] = max(1LL, min(500LL, cand.w[u] + uniform_int_distribution<long long>(-20, 30)(rng)));
                cand.recompute_wV();
            }
            auto [nbs, nd1, nd2] = eval(cand);
            long long nsc = nbs * 100 + (nd1 > 0 ? 1000 + nd1 : 0);
            if (nsc >= sc || uniform_real_distribution<double>(0, 1)(rng) < 0.05) {
                H = cand; bs = nbs; d1 = nd1; d2 = nd2; sc = nsc;
            }
        }
    }
    cout << "[SA Alpha<=2 allbad+maxcov] found_both=" << found_both << " found_gbp=" << found_gbp << "\n";
}

int main() {
    mt19937_64 rng(2026120503ULL);
    sa_cograph_bestqk(rng);
    sa_alpha2_allbad_maxcov(rng);
    return 0;
}
