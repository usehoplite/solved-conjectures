#include <iostream>
#include <vector>
#include <algorithm>
#include <random>
#include <cmath>

using namespace std;

struct Digraph {
    int n;
    vector<vector<int>> out, in;
    vector<vector<char>> adj;
    Digraph(int n_ = 0) : n(n_), out(n_), in(n_), adj(n_, vector<char>(n_, 0)) {}
    void add_arc(int u, int v) {
        if (u == v || adj[u][v]) return;
        adj[u][v] = 1;
        out[u].push_back(v);
        in[v].push_back(u);
    }
    void remove_arc(int u, int v) {
        if (!adj[u][v]) return;
        adj[u][v] = 0;
        out[u].erase(find(out[u].begin(), out[u].end(), v));
        in[v].erase(find(in[v].begin(), in[v].end(), u));
    }
};

int eval_t1_v(const Digraph& D, int v, int* out_S_sz = nullptr) {
    int n = D.n;
    static char in_NX[128], in_U[128], in_NpS[128];
    for (int i = 0; i < n; ++i) in_NX[i] = 0;
    in_NX[v] = 1;
    for (int y : D.out[v]) in_NX[y] = 1;
    int S_buf[128], S_sz = 0;
    for (int s = 0; s < n; ++s) {
        if (in_NX[s]) continue;
        bool all_in = true;
        for (int p : D.in[s]) if (!in_NX[p]) { all_in = false; break; }
        if (all_in) S_buf[S_sz++] = s;
    }
    if (out_S_sz) *out_S_sz = S_sz;
    for (int i = 0; i < n; ++i) { in_U[i] = in_NX[i]; in_NpS[i] = 0; }
    for (int j = 0; j < S_sz; ++j) {
        int s = S_buf[j];
        in_U[s] = 1;
        for (int y : D.out[s]) { in_U[y] = 1; in_NpS[y] = 1; }
    }
    int U_sz = 0;
    for (int i = 0; i < n; ++i) U_sz += in_U[i];
    int a = in_NpS[v] ? 0 : 1;
    return U_sz - 2 * (S_sz + a);
}

int main() {
    mt19937 rng(20261209);

    // Test A: Try to maximize Delta* = min_v (|S(v)| - d+(v)) on 4-out-regular and 3..4-out digraphs (digons allowed)
    cout << "=== Test A: Maximize Delta* on d+ in [3,4] (digons allowed) ===\n";
    int max_ds = -1e9;
    long long evalsA = 0;
    for (int n : {12, 16, 20, 24, 30}) {
        for (int r = 0; r < 10; ++r) {
            Digraph D(n);
            for (int i = 0; i < n; ++i) {
                D.add_arc(i, (i+1)%n);
                D.add_arc(i, (i+2)%n);
                D.add_arc(i, (i+3)%n);
                if (r % 2 == 0) D.add_arc(i, (i+4)%n);
            }
            auto eval_ds = [&](const Digraph& G, double& sm) {
                int mn = 1e9; sm = 0;
                for (int v = 0; v < G.n; ++v) {
                    int ssz = 0; eval_t1_v(G, v, &ssz);
                    int d = ssz - (int)G.out[v].size();
                    if (d < mn) mn = d;
                    if (d <= 0) sm += (1 - d);
                }
                return mn;
            };
            double sm = 0;
            int cur = eval_ds(D, sm);
            double cur_sc = cur * 1000.0 - sm;
            evalsA++;
            for (int st = 0; st < 1200; ++st) {
                int u = rng() % n;
                int v = D.out[u][rng() % D.out[u].size()];
                if ((int)D.in[v].size() <= 1) continue;
                int w = rng() % n;
                if (w == u || w == v || D.adj[u][w]) continue;
                D.remove_arc(u, v); D.add_arc(u, w);
                double nsm = 0;
                int nxt = eval_ds(D, nsm);
                evalsA++;
                double nxt_sc = nxt * 1000.0 - nsm;
                double T = 10.0 * pow(0.05, (double)st / 1200.0);
                if (nxt_sc >= cur_sc || uniform_real_distribution<double>(0,1)(rng) < exp((nxt_sc - cur_sc)/T)) {
                    cur = nxt; cur_sc = nxt_sc;
                    if (cur > max_ds) { max_ds = cur; cout << "[n=" << n << "] NEW MAX Delta*=" << max_ds << "\n"; }
                } else {
                    D.remove_arc(u, w); D.add_arc(u, v);
                }
            }
        }
    }
    cout << "Test A evals=" << evalsA << " max_Delta*=" << max_ds << "\n";

    // Test B: Attack t=1 on ORIENTED 2 <= d^+ <= 4 (n=12..30)
    cout << "\n=== Test B: Attack t=1 on ORIENTED 2 <= d^+ <= 4 (n=12..30) ===\n";
    int min_t1 = 1e9;
    long long evalsB = 0;
    for (int n : {12, 15, 18, 21, 24, 30}) {
        for (int r = 0; r < 10; ++r) {
            Digraph D(n);
            for (int i = 0; i < n; ++i) { D.add_arc(i, (i+1)%n); D.add_arc(i, (i+2)%n); }
            for (int e = 0; e < n; ++e) {
                int u = rng()%n, v = rng()%n;
                if (u!=v && !D.adj[u][v] && !D.adj[v][u] && (int)D.out[u].size()<4) D.add_arc(u,v);
            }
            auto eval_b = [&](const Digraph& G, double& sm) {
                int best = -1e9; sm = 0;
                for (int v = 0; v < G.n; ++v) {
                    int m = eval_t1_v(G, v);
                    if (m > best) best = m;
                    if (m >= 0) sm += (m + 1);
                }
                return best;
            };
            double sm = 0;
            int cur = eval_b(D, sm);
            double cur_sc = cur * 1000.0 + sm;
            evalsB++;
            if (cur < min_t1) { min_t1 = cur; cout << "[n=" << n << "] NEW MIN t1=" << min_t1 << "\n"; }
            for (int st = 0; st < 1000; ++st) {
                int mv = rng() % 3;
                int u1=-1,v1=-1,u2=-1,v2=-1; bool ok=false;
                if (mv == 0) {
                    for (int t=0;t<10;++t) {
                        int u=rng()%n, v=rng()%n;
                        if (u!=v && !D.adj[u][v] && !D.adj[v][u] && (int)D.out[u].size()<4) { D.add_arc(u,v); u1=u; v1=v; ok=true; break; }
                    }
                } else if (mv == 1) {
                    for (int t=0;t<10;++t) {
                        int u=rng()%n; if ((int)D.out[u].size()<=2) continue;
                        int v=D.out[u][rng()%D.out[u].size()]; if ((int)D.in[v].size()<=1) continue;
                        D.remove_arc(u,v); u1=u; v1=v; ok=true; break;
                    }
                } else {
                    for (int t=0;t<10;++t) {
                        int u=rng()%n; int v=D.out[u][rng()%D.out[u].size()];
                        if ((int)D.in[v].size()<=1) continue;
                        int w=rng()%n; if (w==u||w==v||D.adj[u][w]||D.adj[w][u]) continue;
                        D.remove_arc(u,v); D.add_arc(u,w); u1=u; v1=v; u2=u; v2=w; ok=true; break;
                    }
                }
                if (!ok) continue;
                double nsm = 0;
                int nxt = eval_b(D, nsm);
                evalsB++;
                double nxt_sc = nxt * 1000.0 + nsm;
                double T = 10.0 * pow(0.05, (double)st / 1000.0);
                if (nxt_sc <= cur_sc || uniform_real_distribution<double>(0,1)(rng) < exp((cur_sc - nxt_sc)/T)) {
                    cur = nxt; cur_sc = nxt_sc;
                    if (cur < min_t1) { min_t1 = cur; cout << "[n=" << n << "] NEW MIN t1=" << min_t1 << "\n"; }
                } else {
                    if (mv==0) D.remove_arc(u1,v1);
                    else if (mv==1) D.add_arc(u1,v1);
                    else { D.remove_arc(u2,v2); D.add_arc(u1,v1); }
                }
            }
        }
    }
    cout << "Test B evals=" << evalsB << " min_t1=" << min_t1 << "\n";
    return 0;
}
