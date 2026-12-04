#include <bits/stdc++.h>
using namespace std;

struct Dinic {
    struct Edge { int to, rev; long long cap; };
    int n;
    vector<vector<Edge>> g;
    vector<int> level, ptr;
    Dinic(int n) : n(n), g(n), level(n), ptr(n) {}
    void add_edge(int u, int v, long long cap) {
        g[u].push_back({v, (int)g[v].size(), cap});
        g[v].push_back({u, (int)g[u].size() - 1, 0});
    }
    bool bfs(int s, int t) {
        fill(level.begin(), level.end(), -1);
        queue<int> q;
        level[s] = 0; q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (auto &e : g[u]) {
                if (e.cap > 0 && level[e.to] < 0) {
                    level[e.to] = level[u] + 1;
                    q.push(e.to);
                }
            }
        }
        return level[t] >= 0;
    }
    long long dfs(int u, int t, long long pushed) {
        if (pushed == 0 || u == t) return pushed;
        for (int &cid = ptr[u]; cid < (int)g[u].size(); cid++) {
            auto &e = g[u][cid];
            if (e.cap > 0 && level[e.to] == level[u] + 1) {
                long long tr = dfs(e.to, t, min(pushed, e.cap));
                if (tr > 0) {
                    e.cap -= tr;
                    g[e.to][e.rev].cap += tr;
                    return tr;
                }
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

struct Cotree {
    int type;
    int v;
    vector<Cotree> ch;
};

struct Digraph {
    int n;
    vector<uint64_t> out_mask;
    vector<uint64_t> undir_mask;
    vector<long long> w;
};

bool check_hall_mask(const Digraph &H, uint64_t S) {
    int n = H.n;
    uint64_t C = S;
    for (int i = 0; i < n; i++) if ((S >> i) & 1) C |= H.out_mask[i];
    uint64_t all = (1ULL << n) - 1;
    uint64_t U = all & ~C;
    long long wU = 0;
    for (int i = 0; i < n; i++) if ((U >> i) & 1) wU += H.w[i];
    if (wU == 0) return true;
    int src = n, snk = n + 1;
    Dinic dinic(n + 2);
    const long long INF = (1LL << 55);
    for (int u = 0; u < n; u++) {
        if ((U >> u) & 1) {
            dinic.add_edge(src, u, H.w[u]);
            uint64_t nbrs = H.undir_mask[u] & C;
            for (int c = 0; c < n; c++) if ((nbrs >> c) & 1) dinic.add_edge(u, c, INF);
        } else {
            dinic.add_edge(u, snk, H.w[u]);
        }
    }
    return dinic.max_flow(src, snk) == wU;
}

uint64_t N1(const Digraph &H, uint64_t S) {
    uint64_t C = S;
    for (int i = 0; i < H.n; i++) if ((S >> i) & 1) C |= H.out_mask[i];
    return C;
}

uint64_t N2(const Digraph &H, uint64_t S) {
    uint64_t C = N1(H, S);
    uint64_t R = C;
    for (int i = 0; i < H.n; i++) if ((C >> i) & 1) R |= H.out_mask[i];
    return R;
}

long long weight_of(const Digraph &H, uint64_t M) {
    long long s = 0;
    for (int i = 0; i < H.n; i++) if ((M >> i) & 1) s += H.w[i];
    return s;
}

void enum_QKs(const Digraph &H, uint64_t sub, vector<uint64_t> &out) {
    vector<int> verts;
    for (int i = 0; i < H.n; i++) if ((sub >> i) & 1) verts.push_back(i);
    int k = verts.size();
    function<void(int, uint64_t, uint64_t)> dfs = [&](int idx, uint64_t S, uint64_t forb) {
        if (idx == k) {
            uint64_t C = S;
            for (int i : verts) if ((S >> i) & 1) C |= (H.out_mask[i] & sub);
            uint64_t R = C;
            for (int i : verts) if ((C >> i) & 1) R |= (H.out_mask[i] & sub);
            if (R == sub) out.push_back(S);
            return;
        }
        int v = verts[idx];
        dfs(idx + 1, S, forb);
        if (!((forb >> v) & 1)) {
            dfs(idx + 1, S | (1ULL << v), forb | H.undir_mask[v]);
        }
    };
    dfs(0, 0, 0);
}

Cotree gen_cotree(int l, int r, int type, mt19937_64 &rng, int min_k = 2) {
    int sz = r - l;
    if (sz == 1) return {0, l, {}};
    int max_k = min(sz, (type == 2 ? 7 : 4));
    int k = min_k + (rng() % max(1, max_k - min_k + 1));
    k = min(k, sz);
    vector<int> cuts;
    for (int i = l + 1; i < r; i++) cuts.push_back(i);
    shuffle(cuts.begin(), cuts.end(), rng);
    cuts.resize(k - 1);
    sort(cuts.begin(), cuts.end());
    Cotree node{type, -1, {}};
    int prev = l;
    for (int c : cuts) {
        node.ch.push_back(gen_cotree(prev, c, 3 - type, rng, 2));
        prev = c;
    }
    node.ch.push_back(gen_cotree(prev, r, 3 - type, rng, 2));
    return node;
}

uint64_t collect_verts(const Cotree &t) {
    if (t.type == 0) return (1ULL << t.v);
    uint64_t m = 0;
    for (auto &c : t.ch) m |= collect_verts(c);
    return m;
}

void build_edges(const Cotree &t, Digraph &H, mt19937_64 &rng, bool allow_digons) {
    if (t.type == 0) return;
    vector<uint64_t> masks;
    for (auto &c : t.ch) {
        build_edges(c, H, rng, allow_digons);
        masks.push_back(collect_verts(c));
    }
    if (t.type == 2) {
        for (size_t a = 0; a < masks.size(); a++) {
            for (size_t b = a + 1; b < masks.size(); b++) {
                for (int u = 0; u < H.n; u++) if ((masks[a] >> u) & 1) {
                    for (int v = 0; v < H.n; v++) if ((masks[b] >> v) & 1) {
                        H.undir_mask[u] |= (1ULL << v);
                        H.undir_mask[v] |= (1ULL << u);
                        int r = allow_digons ? (rng() % 5) : (rng() % 2);
                        if (r == 0 || r == 2) H.out_mask[u] |= (1ULL << v);
                        else if (r == 1 || r == 3) H.out_mask[v] |= (1ULL << u);
                        else { H.out_mask[u] |= (1ULL << v); H.out_mask[v] |= (1ULL << u); }
                    }
                }
            }
        }
    }
}

int clique_num(const Cotree &t) {
    if (t.type == 0) return 1;
    if (t.type == 1) {
        int m = 0;
        for (auto &c : t.ch) m = max(m, clique_num(c));
        return m;
    } else {
        int s = 0;
        for (auto &c : t.ch) s += clique_num(c);
        return s;
    }
}

int main() {
    mt19937_64 rng(20261204ULL);
    int total = 15000;
    int tested = 0;
    int best_part_QK_is_H_QK = 0;
    int best_part_QK_plain_ok = 0;
    int best_part_QK_wh_ok = 0;
    int best_part_QK_not_H_QK = 0;
    int best_part_QK_not_H_QK_plain_fail = 0;
    int global_max_cov_QK_wh_fail = 0;
    int global_max_cov_QK_plain_fail = 0;
    int any_part_QK_wh_fail = 0;
    int any_H_QK_wh_fail = 0;

    for (int t = 0; t < total; t++) {
        int n = 7 + (rng() % 8);
        Cotree root = gen_cotree(0, n, 2, rng, 2);
        if (clique_num(root) < 4 && (t % 2 == 0)) continue;
        tested++;

        Digraph H;
        H.n = n;
        H.out_mask.assign(n, 0);
        H.undir_mask.assign(n, 0);
        H.w.assign(n, 1);
        build_edges(root, H, rng, (rng() % 3 == 0));

        int wmode = rng() % 4;
        long long wV = 0;
        for (int i = 0; i < n; i++) {
            if (wmode == 0) H.w[i] = 1 + rng() % 20;
            else if (wmode == 1) H.w[i] = 1 + rng() % 500;
            else if (wmode == 2) H.w[i] = (rng() % 3 == 0) ? 1 : (50 + rng() % 100);
            else H.w[i] = 1LL << (rng() % 10);
            wV += H.w[i];
        }

        uint64_t all = (1ULL << n) - 1;

        uint64_t best_part_Q = 0;
        long long best_part_cov = -1;
        int best_part_size = -1;
        bool found_part_wh = false;

        for (auto &ch : root.ch) {
            uint64_t V_i = collect_verts(ch);
            vector<uint64_t> qks;
            enum_QKs(H, V_i, qks);
            for (uint64_t Q : qks) {
                uint64_t C = N1(H, Q);
                long long cw = weight_of(H, C);
                int csz = __builtin_popcountll(C);
                if (cw > best_part_cov || (cw == best_part_cov && csz > best_part_size)) {
                    best_part_cov = cw;
                    best_part_size = csz;
                    best_part_Q = Q;
                }
                if (N2(H, Q) == all && check_hall_mask(H, Q)) found_part_wh = true;
            }
        }

        if (N2(H, best_part_Q) == all) {
            best_part_QK_is_H_QK++;
            if (2 * best_part_cov >= wV) best_part_QK_plain_ok++;
            if (check_hall_mask(H, best_part_Q)) best_part_QK_wh_ok++;
        } else {
            best_part_QK_not_H_QK++;
            if (2 * best_part_cov < wV) best_part_QK_not_H_QK_plain_fail++;
        }

        if (!found_part_wh) {
            any_part_QK_wh_fail++;
            vector<uint64_t> all_qks;
            enum_QKs(H, all, all_qks);
            bool any_ok = false;
            for (uint64_t Q : all_qks) {
                if (check_hall_mask(H, Q)) { any_ok = true; break; }
            }
            if (!any_ok) any_H_QK_wh_fail++;
        }

        if (n <= 12) {
            vector<uint64_t> all_qks;
            enum_QKs(H, all, all_qks);
            uint64_t bq = 0; long long bc = -1; int bs = -1;
            for (uint64_t Q : all_qks) {
                uint64_t C = N1(H, Q);
                long long cw = weight_of(H, C);
                int csz = __builtin_popcountll(C);
                if (cw > bc || (cw == bc && csz > bs)) { bc = cw; bs = csz; bq = Q; }
            }
            if (2 * bc < wV) global_max_cov_QK_plain_fail++;
            if (!check_hall_mask(H, bq)) global_max_cov_QK_wh_fail++;
        }
    }

    cout << "=== Cograph Join Probe (tested=" << tested << ") ===\n";
    cout << "best_part_Q is H-QK: " << best_part_QK_is_H_QK << "/" << tested << "\n";
    cout << "  of those, Plain-WLQK>=1/2 OK: " << best_part_QK_plain_ok << "/" << best_part_QK_is_H_QK << "\n";
    cout << "  of those, WH-WLQK OK:         " << best_part_QK_wh_ok << "/" << best_part_QK_is_H_QK << "\n";
    cout << "best_part_Q NOT H-QK: " << best_part_QK_not_H_QK << "/" << tested
         << " (of which cov < m(V)/2: " << best_part_QK_not_H_QK_plain_fail << ")\n";
    cout << "NO part-QK is WH-WLQK of H: " << any_part_QK_wh_fail << "/" << tested << "\n";
    cout << "NO H-QK is WH-WLQK of H:    " << any_H_QK_wh_fail << "/" << tested << "\n";
    cout << "(n<=12) global max-cov H-QK Plain fail: " << global_max_cov_QK_plain_fail << "\n";
    cout << "(n<=12) global max-cov H-QK WH fail:    " << global_max_cov_QK_wh_fail << "\n";
    return 0;
}
