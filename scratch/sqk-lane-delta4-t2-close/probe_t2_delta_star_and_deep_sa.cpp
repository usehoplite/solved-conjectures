#include <iostream>
#include <vector>
#include <algorithm>
#include <random>
#include <cmath>
#include <string>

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

int eval_seed(const Digraph& D, const int* X, int k, bool is_arc, int* out_S_sz = nullptr) {
    int n = D.n;
    static char in_NX[128], in_U[128], in_NpS[128];
    for (int i = 0; i < n; ++i) in_NX[i] = 0;
    for (int j = 0; j < k; ++j) {
        int x = X[j];
        in_NX[x] = 1;
        for (int y : D.out[x]) in_NX[y] = 1;
    }
    int S_buf[128], S_sz = 0;
    for (int s = 0; s < n; ++s) {
        if (in_NX[s]) continue;
        bool all_in = true;
        for (int p : D.in[s]) {
            if (!in_NX[p]) { all_in = false; break; }
        }
        if (all_in) S_buf[S_sz++] = s;
    }
    if (out_S_sz) *out_S_sz = S_sz;
    for (int i = 0; i < n; ++i) { in_U[i] = in_NX[i]; in_NpS[i] = 0; }
    for (int j = 0; j < S_sz; ++j) {
        int s = S_buf[j];
        in_U[s] = 1;
        for (int y : D.out[s]) {
            in_U[y] = 1;
            in_NpS[y] = 1;
        }
    }
    int U_sz = 0;
    for (int i = 0; i < n; ++i) U_sz += in_U[i];
    int a = 0;
    if (is_arc) {
        bool all_cov = true;
        for (int j = 0; j < k; ++j) if (!in_NpS[X[j]]) { all_cov = false; break; }
        a = all_cov ? 0 : 1;
    } else {
        for (int j = 0; j < k; ++j) if (!in_NpS[X[j]]) ++a;
    }
    return U_sz - 2 * (S_sz + a);
}

Digraph build_ck_i2_2lf_dig(int k) {
    int H = 2 * k;
    Digraph D(6 * k);
    for (int i = 0; i < k; ++i) {
        int nxt = (i + 1) % k;
        for (int a = 0; a < 2; ++a) for (int b = 0; b < 2; ++b) D.add_arc(2*i+a, 2*nxt+b);
        for (int a = 0; a < 2; ++a) {
            int h = 2*i+a, p = 2*i+(1-a);
            for (int t = 0; t < 2; ++t) {
                int lf = H + 2*h + t;
                D.add_arc(h, lf);
                D.add_arc(lf, h);
                D.add_arc(lf, p);
            }
        }
    }
    return D;
}

Digraph build_g9_family(int k) {
    Digraph D(3 * k);
    for (int i = 0; i < k; ++i) {
        D.add_arc(i, (i + 1) % k);
        D.add_arc(i, (i + k - 1) % k);
        for (int t = 0; t < 2; ++t) {
            int lf = k + 2*i + t;
            D.add_arc(i, lf);
            D.add_arc(lf, i);
        }
    }
    return D;
}

void print_graph(const Digraph& D) {
    cout << "n=" << D.n << " arcs:";
    for (int u = 0; u < D.n; ++u)
        for (int v : D.out[u]) cout << " (" << u << "," << v << ")";
    cout << "\n";
}

int main() {
    mt19937 rng(20261208);

    // Exp 1: Try to MAXIMIZE Delta* = min_v (|S(v)| - d^+(v)) on sink-free Delta^+<=4 (digons allowed!)
    cout << "=== Exp 1: Maximize Delta* = min_v (|S(v)| - d^+(v)) on sink-free Delta^+<=4 ===\n";
    int max_dstar = -1e9;
    long long evals1 = 0;
    for (int n : {9, 12, 15, 18, 21, 24, 27, 30}) {
        for (int r = 0; r < 10; ++r) {
            Digraph D = (n % 3 == 0 && r % 2 == 0) ? build_g9_family(n / 3) : Digraph(n);
            if (D.out[0].empty()) {
                for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
                for (int e = 0; e < 2 * n; ++e) {
                    int u = rng() % n, v = rng() % n;
                    if (u != v && !D.adj[u][v] && (int)D.out[u].size() < 4) D.add_arc(u, v);
                }
            }
            auto eval_ds = [&](const Digraph& G, double& sm) {
                int mn = 1e9;
                sm = 0;
                for (int v = 0; v < G.n; ++v) {
                    int X[1] = {v}, ssz = 0;
                    eval_seed(G, X, 1, false, &ssz);
                    int d = ssz - (int)G.out[v].size();
                    if (d < mn) mn = d;
                    if (d <= 0) sm += (1 - d);
                }
                return mn;
            };
            double sm = 0;
            int cur = eval_ds(D, sm);
            double cur_sc = cur * 1000.0 - sm;
            evals1++;
            if (cur > max_dstar) { max_dstar = cur; cout << "[n=" << n << "] NEW MAX Delta*=" << max_dstar << "\n"; }
            for (int st = 0; st < 1200; ++st) {
                int mv = rng() % 3;
                int u1=-1,v1=-1,u2=-1,v2=-1; bool ok=false;
                if (mv == 0) {
                    for (int t=0;t<10;++t) {
                        int u=rng()%n, v=rng()%n;
                        if (u!=v && !D.adj[u][v] && (int)D.out[u].size()<4) { D.add_arc(u,v); u1=u; v1=v; ok=true; break; }
                    }
                } else if (mv == 1) {
                    for (int t=0;t<10;++t) {
                        int u=rng()%n; if ((int)D.out[u].size()<=1) continue;
                        int v=D.out[u][rng()%D.out[u].size()]; if ((int)D.in[v].size()<=1) continue;
                        D.remove_arc(u,v); u1=u; v1=v; ok=true; break;
                    }
                } else {
                    for (int t=0;t<10;++t) {
                        int u=rng()%n; int v=D.out[u][rng()%D.out[u].size()];
                        if ((int)D.in[v].size()<=1) continue;
                        int w=rng()%n; if (w==u||w==v||D.adj[u][w]) continue;
                        D.remove_arc(u,v); D.add_arc(u,w); u1=u; v1=v; u2=u; v2=w; ok=true; break;
                    }
                }
                if (!ok) continue;
                double nsm = 0;
                int nxt = eval_ds(D, nsm);
                evals1++;
                double nxt_sc = nxt * 1000.0 - nsm;
                double T = 10.0 * pow(0.05, (double)st / 1200.0);
                if (nxt_sc >= cur_sc || uniform_real_distribution<double>(0,1)(rng) < exp((nxt_sc - cur_sc)/T)) {
                    cur = nxt; cur_sc = nxt_sc;
                    if (cur > max_dstar) {
                        max_dstar = cur;
                        cout << "[n=" << n << "] NEW MAX Delta*=" << max_dstar << "\n";
                        if (max_dstar >= 1) print_graph(D);
                    }
                } else {
                    if (mv==0) D.remove_arc(u1,v1);
                    else if (mv==1) D.add_arc(u1,v1);
                    else { D.remove_arc(u2,v2); D.add_arc(u1,v1); }
                }
            }
        }
    }
    cout << "Exp1 evals=" << evals1 << " max_Delta*=" << max_dstar << "\n";

    // Exp 2: Seeded SA for t<=2 (1-vertex + 2-arc only!) on sink-free Delta^+<=4 up to n=42
    cout << "\n=== Exp 2: Seeded SA attacking max(t1, t2_arc) on sink-free Delta^+<=4 (n=18..42, DIGONS) ===\n";
    int min_t1_arc = 1e9;
    long long evals2 = 0;
    for (int k : {3, 4, 5, 6, 7}) {
        int n = 6 * k;
        for (int r = 0; r < 6; ++r) {
            Digraph D = (r % 2 == 0) ? build_ck_i2_2lf_dig(k) : build_g9_family(2 * k);
            auto eval_1a = [&](const Digraph& G, double& sm) {
                int best = -1e9; sm = 0;
                for (int v = 0; v < G.n; ++v) {
                    int X[1] = {v};
                    int m = eval_seed(G, X, 1, false);
                    if (m > best) best = m;
                    if (m >= 0) sm += (m + 1);
                }
                for (int u = 0; u < G.n; ++u) {
                    for (int v : G.out[u]) {
                        int X[2] = {u, v};
                        int m = eval_seed(G, X, 2, true);
                        if (m > best) best = m;
                        if (m >= 0) sm += (m + 1);
                    }
                }
                return best;
            };
            double sm = 0;
            int cur = eval_1a(D, sm);
            double cur_sc = cur * 1000.0 + sm;
            evals2++;
            if (cur < min_t1_arc) { min_t1_arc = cur; cout << "[n=" << n << "] NEW MIN max(t1,t2_arc)=" << min_t1_arc << "\n"; }
            for (int st = 0; st < 600; ++st) {
                int mv = rng() % 3;
                int u1=-1,v1=-1,u2=-1,v2=-1; bool ok=false;
                if (mv == 0) {
                    for (int t=0;t<10;++t) {
                        int u=rng()%n, v=rng()%n;
                        if (u!=v && !D.adj[u][v] && (int)D.out[u].size()<4) { D.add_arc(u,v); u1=u; v1=v; ok=true; break; }
                    }
                } else if (mv == 1) {
                    for (int t=0;t<10;++t) {
                        int u=rng()%n; if ((int)D.out[u].size()<=1) continue;
                        int v=D.out[u][rng()%D.out[u].size()]; if ((int)D.in[v].size()<=1) continue;
                        D.remove_arc(u,v); u1=u; v1=v; ok=true; break;
                    }
                } else {
                    for (int t=0;t<10;++t) {
                        int u=rng()%n; int v=D.out[u][rng()%D.out[u].size()];
                        if ((int)D.in[v].size()<=1) continue;
                        int w=rng()%n; if (w==u||w==v||D.adj[u][w]) continue;
                        D.remove_arc(u,v); D.add_arc(u,w); u1=u; v1=v; u2=u; v2=w; ok=true; break;
                    }
                }
                if (!ok) continue;
                double nsm = 0;
                int nxt = eval_1a(D, nsm);
                evals2++;
                double nxt_sc = nxt * 1000.0 + nsm;
                double T = 10.0 * pow(0.05, (double)st / 600.0);
                if (nxt_sc <= cur_sc || uniform_real_distribution<double>(0,1)(rng) < exp((cur_sc - nxt_sc)/T)) {
                    cur = nxt; cur_sc = nxt_sc;
                    if (cur < min_t1_arc) {
                        min_t1_arc = cur;
                        cout << "[n=" << n << "] NEW MIN max(t1,t2_arc)=" << min_t1_arc << "\n";
                        if (min_t1_arc < 0) print_graph(D);
                    }
                } else {
                    if (mv==0) D.remove_arc(u1,v1);
                    else if (mv==1) D.add_arc(u1,v1);
                    else { D.remove_arc(u2,v2); D.add_arc(u1,v1); }
                }
            }
        }
    }
    cout << "Exp2 evals=" << evals2 << " min_max(t1,t2_arc)=" << min_t1_arc << "\n";
    return 0;
}
