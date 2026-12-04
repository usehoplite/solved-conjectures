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

struct Digraph {
    int n;
    vector<uint64_t> out_mask;
    vector<uint64_t> undir_mask;
    vector<long long> w;
};

struct HallResult {
    bool ok;
    long long deficit;
    uint64_t A, K, C, U;
    long long cov;
};

HallResult check_hall(const Digraph &H, uint64_t S) {
    int n = H.n;
    uint64_t C = S;
    for (int i = 0; i < n; i++) if ((S >> i) & 1) C |= H.out_mask[i];
    uint64_t all = (1ULL << n) - 1;
    uint64_t U = all & ~C;
    long long cov = 0, wU = 0;
    for (int i = 0; i < n; i++) {
        if ((C >> i) & 1) cov += H.w[i];
        else wU += H.w[i];
    }
    if (wU == 0) return {true, 0, 0, 0, C, U, cov};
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
    long long flow = dinic.max_flow(src, snk);
    if (flow == wU) return {true, 0, 0, 0, C, U, cov};
    vector<int> vis(n + 2, 0);
    queue<int> q;
    vis[src] = 1; q.push(src);
    while (!q.empty()) {
        int u = q.front(); q.pop();
        for (auto &e : dinic.g[u]) {
            if (e.cap > 0 && !vis[e.to]) { vis[e.to] = 1; q.push(e.to); }
        }
    }
    uint64_t A = 0, NU_A_C = 0;
    for (int u = 0; u < n; u++) if (((U >> u) & 1) && vis[u]) {
        A |= (1ULL << u);
        NU_A_C |= (H.undir_mask[u] & C);
    }
    return {false, wU - flow, A, C & ~NU_A_C, C, U, cov};
}

int best_in_clique(const Digraph &H, uint64_t M) {
    int best = -1; long long best_w = -1;
    for (int i = 0; i < H.n; i++) if ((M >> i) & 1) {
        uint64_t cov = (1ULL << i) | (H.out_mask[i] & M);
        long long cw = 0;
        for (int j = 0; j < H.n; j++) if ((cov >> j) & 1) cw += H.w[j];
        if (cw > best_w) { best_w = cw; best = i; }
    }
    return best;
}

bool is_alpha2(const Digraph &H) {
    int n = H.n;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++) if (!((H.undir_mask[i] >> j) & 1))
            for (int k = j + 1; k < n; k++)
                if (!((H.undir_mask[i] >> k) & 1) && !((H.undir_mask[j] >> k) & 1))
                    return false;
    return true;
}

// Check C3-symmetric 6v and 9v alpha(H)<=2 digraphs for Hall-Violator Swap cycles!
void search_c3_sym_alpha2_cycles(mt19937_64 &rng) {
    cout << "=== 1. Search C3-sym 6v & 9v alpha(H)<=2 digraphs for Hall-Violator Swap cycles ===\n";
    for (int n : {6, 9}) {
        int k = n / 3;
        int tested = 0, cycles_any = 0, cycles_cov_ge_half = 0;
        for (int t = 0; t < 20000; t++) {
            Digraph H; H.n = n;
            H.out_mask.assign(n, 0); H.undir_mask.assign(n, 0); H.w.assign(n, 1);
            // Random C3-sym weights
            for (int i = 0; i < k; i++) {
                long long wi = 1 + rng() % 5;
                H.w[i] = H.w[i + k] = H.w[i + 2 * k] = wi;
            }
            // Random C3-sym edges (shift by +k mod n)
            vector<vector<int>> seen_pair(n, vector<int>(n, 0));
            for (int i = 0; i < n; i++) {
                for (int j = i + 1; j < n; j++) {
                    if (seen_pair[i][j]) continue;
                    int r = rng() % 5; // 0: no edge, 1,2: i->j, 3,4: j->i
                    for (int s = 0; s < 3; s++) {
                        int u = (i + s * k) % n, v = (j + s * k) % n;
                        seen_pair[u][v] = seen_pair[v][u] = 1;
                        if (r == 1 || r == 2) {
                            H.undir_mask[u] |= (1ULL << v); H.undir_mask[v] |= (1ULL << u);
                            H.out_mask[u] |= (1ULL << v);
                        } else if (r == 3 || r == 4) {
                            H.undir_mask[u] |= (1ULL << v); H.undir_mask[v] |= (1ULL << u);
                            H.out_mask[v] |= (1ULL << u);
                        }
                    }
                }
            }
            if (!is_alpha2(H)) continue;
            tested++;
            long long wV = 0; for (auto x : H.w) wV += x;

            // Test Hall-Violator Swap from EVERY IS
            vector<uint64_t> ISs;
            for (int i = 0; i < n; i++) {
                ISs.push_back(1ULL << i);
                for (int j = i + 1; j < n; j++)
                    if (!((H.undir_mask[i] >> j) & 1)) ISs.push_back((1ULL << i) | (1ULL << j));
            }
            bool found_any = false, found_half = false;
            for (uint64_t S0 : ISs) {
                auto h0 = check_hall(H, S0);
                if (h0.ok) continue;
                uint64_t cur = S0;
                set<uint64_t> vis;
                bool all_half = (2 * h0.cov >= wV);
                for (int step = 0; step < 30; step++) {
                    auto hc = check_hall(H, cur);
                    if (hc.ok) break;
                    if (2 * hc.cov < wV) all_half = false;
                    if (vis.count(cur)) {
                        found_any = true;
                        if (all_half) found_half = true;
                        break;
                    }
                    vis.insert(cur);
                    int a = best_in_clique(H, hc.A);
                    cur = (1ULL << a) | (cur & ~H.undir_mask[a] & ~(1ULL << a));
                }
            }
            if (found_any) cycles_any++;
            if (found_half) {
                cycles_cov_ge_half++;
                if (cycles_cov_ge_half == 1) {
                    cout << "  FOUND C3-sym alpha<=2 Hall-Violator Swap cycle (all cov>=wV/2) on n=" << n << "!\n";
                }
            }
        }
        cout << "n=" << n << ": alpha<=2 tested=" << tested
             << ", cycles_any=" << cycles_any
             << ", cycles_cov_ge_half=" << cycles_cov_ge_half << "\n";
    }
}

// 2. Inspect 8v cograph where EVERY part-QK has cov < m(V)/2
void inspect_8v_cograph_partqk(mt19937_64 &rng) {
    cout << "\n=== 2. Find & inspect smallest cograph where max_{Q in U_i QK(D_i)} m(N^+[Q]) < m(V)/2 ===\n";
    auto N1 = [](const Digraph &H, uint64_t S) {
        uint64_t C = S;
        for (int i = 0; i < H.n; i++) if ((S >> i) & 1) C |= H.out_mask[i];
        return C;
    };
    auto N2 = [&](const Digraph &H, uint64_t S) {
        uint64_t C = N1(H, S), R = C;
        for (int i = 0; i < H.n; i++) if ((C >> i) & 1) R |= H.out_mask[i];
        return R;
    };
    auto w_of = [](const Digraph &H, uint64_t M) {
        long long s = 0; for (int i = 0; i < H.n; i++) if ((M >> i) & 1) s += H.w[i]; return s;
    };
    auto enum_QKs = [](const Digraph &H, uint64_t sub, vector<uint64_t> &out) {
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
            if (!((forb >> v) & 1)) dfs(idx + 1, S | (1ULL << v), forb | H.undir_mask[v]);
        };
        dfs(0, 0, 0);
    };

    for (int n : {6, 7, 8}) {
        bool found = false;
        for (int r = 0; r < 400 && !found; r++) {
            int k = 2 + (r % 2);
            Digraph H; H.n = n;
            H.out_mask.assign(n, 0); H.undir_mask.assign(n, 0); H.w.assign(n, 1);
            vector<uint64_t> parts(k, 0);
            for (int i = 0; i < n; i++) parts[(i < k) ? i : (rng() % k)] |= (1ULL << i);
            for (int p = 0; p < k; p++) {
                vector<int> v;
                for (int i = 0; i < n; i++) if ((parts[p] >> i) & 1) v.push_back(i);
                int split = v.size() / 2;
                for (size_t a = 0; a < v.size(); a++)
                    for (size_t b = a + 1; b < v.size(); b++)
                        if ((int)a < split == (int)b < split) {
                            H.undir_mask[v[a]] |= (1ULL << v[b]); H.undir_mask[v[b]] |= (1ULL << v[a]);
                            if (rng() & 1) H.out_mask[v[a]] |= (1ULL << v[b]); else H.out_mask[v[b]] |= (1ULL << v[a]);
                        }
            }
            for (int p1 = 0; p1 < k; p1++)
                for (int p2 = p1 + 1; p2 < k; p2++)
                    for (int u = 0; u < n; u++) if ((parts[p1] >> u) & 1)
                        for (int v = 0; v < n; v++) if ((parts[p2] >> v) & 1) {
                            H.undir_mask[u] |= (1ULL << v); H.undir_mask[v] |= (1ULL << u);
                            if (rng() & 1) H.out_mask[u] |= (1ULL << v); else H.out_mask[v] |= (1ULL << u);
                        }
            for (int i = 0; i < n; i++) H.w[i] = 1 + rng() % 50;

            auto eval = [&](const Digraph &D) -> double {
                long long wV = 0; for (auto x : D.w) wV += x;
                long long bestC = -1;
                for (int p = 0; p < k; p++) {
                    vector<uint64_t> qks;
                    enum_QKs(D, parts[p], qks);
                    for (uint64_t Q : qks) bestC = max(bestC, w_of(D, N1(D, Q)));
                }
                return (double)bestC / (double)wV;
            };

            double cur = eval(H);
            for (int step = 0; step < 150; step++) {
                if (cur < 0.5 - 1e-12) {
                    found = true;
                    long long wV = 0; for (auto x : H.w) wV += x;
                    cout << "FOUND on n=" << n << " k=" << k << " ratio=" << cur << " wV=" << wV << "\n";
                    cout << "  parts: ";
                    for (int p = 0; p < k; p++) {
                        cout << "{";
                        for (int i = 0; i < n; i++) if ((parts[p] >> i) & 1) cout << i << ",";
                        cout << "} ";
                    }
                    cout << "\n  w=[";
                    for (int i = 0; i < n; i++) cout << H.w[i] << (i+1<n?",":"");
                    cout << "]\n  arcs: ";
                    for (int i = 0; i < n; i++)
                        for (int j = 0; j < n; j++) if ((H.out_mask[i] >> j) & 1) cout << i << "->" << j << " ";
                    cout << "\n";
                    // Print all H-QKs with cov >= wV/2
                    vector<uint64_t> all_qks;
                    enum_QKs(H, (1ULL << n) - 1, all_qks);
                    cout << "  Passing H-QKs (cov >= wV/2): ";
                    for (uint64_t Q : all_qks) {
                        long long cw = w_of(H, N1(H, Q));
                        if (2 * cw >= wV) {
                            cout << "{";
                            for (int i = 0; i < n; i++) if ((Q >> i) & 1) cout << i << ",";
                            cout << "}(cov=" << cw << ",WH=" << check_hall(H, Q).ok << ") ";
                        }
                    }
                    cout << "\n";
                    break;
                }
                Digraph H2 = H;
                if (rng() % 2 == 0) {
                    int u = rng() % n, v = rng() % n;
                    if (u != v && ((H2.undir_mask[u] >> v) & 1)) {
                        if ((H2.out_mask[u] >> v) & 1) { H2.out_mask[u] &= ~(1ULL << v); H2.out_mask[v] |= (1ULL << u); }
                        else { H2.out_mask[v] &= ~(1ULL << u); H2.out_mask[u] |= (1ULL << v); }
                    }
                } else {
                    int u = rng() % n;
                    H2.w[u] = max(1LL, H2.w[u] + (long long)(rng() % 31) - 15);
                }
                double nr = eval(H2);
                if (nr <= cur) { H = H2; cur = nr; }
            }
        }
        if (found) break;
    }
}

int main() {
    mt19937_64 rng(2026120402ULL);
    search_c3_sym_alpha2_cycles(rng);
    inspect_8v_cograph_partqk(rng);
    return 0;
}
