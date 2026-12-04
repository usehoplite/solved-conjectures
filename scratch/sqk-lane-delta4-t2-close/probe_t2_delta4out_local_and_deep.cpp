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

int eval_seed(const Digraph& D, const int* X, int k, bool is_arc) {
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

// Local score around a d+(u)=1 vertex u (with unique out-neighbor v):
// max over: t1(u), t1(v), t2_arc(u->v), t2_arc(v->w) for w in N+(v), t1(w) for w in N+(v)
int eval_local_dplus1(const Digraph& D, int u) {
    int v = D.out[u][0];
    int X1[1] = {u};
    int best = eval_seed(D, X1, 1, false);
    X1[0] = v;
    best = max(best, eval_seed(D, X1, 1, false));
    int X2[2] = {u, v};
    best = max(best, eval_seed(D, X2, 2, true));
    for (int w : D.out[v]) {
        X1[0] = w;
        best = max(best, eval_seed(D, X1, 1, false));
        X2[0] = v; X2[1] = w;
        best = max(best, eval_seed(D, X2, 2, true));
    }
    return best;
}

int eval_best_t1(const Digraph& D, double& smooth) {
    int best = -1e9;
    smooth = 0;
    for (int v = 0; v < D.n; ++v) {
        int X[1] = {v};
        int m = eval_seed(D, X, 1, false);
        if (m > best) best = m;
        if (m >= 0) smooth += (m + 1);
    }
    return best;
}

int eval_best_t2(const Digraph& D, double& smooth) {
    int best = eval_best_t1(D, smooth);
    for (int u = 0; u < D.n; ++u) {
        for (int v : D.out[u]) {
            int X[2] = {u, v};
            int m = eval_seed(D, X, 2, true);
            if (m > best) best = m;
            if (m >= 0) smooth += (m + 1);
        }
    }
    for (int u = 0; u < D.n; ++u) {
        for (int v = u + 1; v < D.n; ++v) {
            if (D.adj[u][v] || D.adj[v][u]) continue;
            int X[2] = {u, v};
            int m = eval_seed(D, X, 2, false);
            if (m > best) best = m;
            if (m >= 0) smooth += (m + 1);
        }
    }
    return best;
}

void print_graph(const Digraph& D) {
    cout << "n=" << D.n << " arcs:";
    for (int u = 0; u < D.n; ++u)
        for (int v : D.out[u]) cout << " (" << u << "," << v << ")";
    cout << "\n";
}

Digraph random_d4out_minout(int n, int min_out, bool allow_digons, mt19937& rng) {
    Digraph D(n);
    for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
    if (min_out >= 2) {
        for (int i = 0; i < n; ++i) D.add_arc(i, (i + 2) % n);
    }
    int extra = uniform_int_distribution<int>(0, 2 * n)(rng);
    for (int e = 0; e < extra; ++e) {
        int u = rng() % n, v = rng() % n;
        if (u == v || D.adj[u][v]) continue;
        if (!allow_digons && D.adj[v][u]) continue;
        if ((int)D.out[u].size() >= 4) continue;
        D.add_arc(u, v);
    }
    return D;
}

int main() {
    mt19937 rng(20261206);

    // Experiment 1: Test whether t=1 holds for sink-free 2 <= d^+(v) <= 4 (both digons and oriented)!
    cout << "=== Exp 1: Attack t=1 on 2 <= d^+(v) <= 4 (digons & oriented) ===\n";
    for (int allow_digons : {1, 0}) {
        int min_t1 = 1e9;
        long long evals = 0;
        for (int n : {10, 12, 15, 18, 21, 24}) {
            for (int r = 0; r < 10; ++r) {
                Digraph D = random_d4out_minout(n, 2, allow_digons, rng);
                double sm = 0;
                int cur = eval_best_t1(D, sm);
                double cur_sc = cur * 1000.0 + sm;
                evals++;
                for (int st = 0; st < 1000; ++st) {
                    int mv = rng() % 3;
                    int u1=-1,v1=-1,u2=-1,v2=-1; bool ok=false;
                    if (mv == 0) {
                        for (int t=0;t<10;++t) {
                            int u=rng()%n, v=rng()%n;
                            if (u!=v && !D.adj[u][v] && (allow_digons||!D.adj[v][u]) && (int)D.out[u].size()<4) {
                                D.add_arc(u,v); u1=u; v1=v; ok=true; break;
                            }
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
                            int w=rng()%n;
                            if (w==u||w==v||D.adj[u][w]||(!allow_digons&&D.adj[w][u])) continue;
                            D.remove_arc(u,v); D.add_arc(u,w); u1=u; v1=v; u2=u; v2=w; ok=true; break;
                        }
                    }
                    if (!ok) continue;
                    double nsm = 0;
                    int nxt = eval_best_t1(D, nsm);
                    evals++;
                    double nxt_sc = nxt * 1000.0 + nsm;
                    double T = 10.0 * pow(0.05, (double)st / 1000.0);
                    if (nxt_sc <= cur_sc || uniform_real_distribution<double>(0,1)(rng) < exp((cur_sc - nxt_sc)/T)) {
                        cur = nxt; cur_sc = nxt_sc;
                        if (cur < min_t1) {
                            min_t1 = cur;
                            double sm2 = 0;
                            int b2 = eval_best_t2(D, sm2);
                            cout << "[2<=d+<=4 " << (allow_digons?"DIG":"ORI") << " n=" << n
                                 << "] NEW MIN t1=" << min_t1 << " (full_t2=" << b2 << ")\n";
                            if (min_t1 < 0) print_graph(D);
                        }
                    } else {
                        if (mv==0) D.remove_arc(u1,v1);
                        else if (mv==1) D.add_arc(u1,v1);
                        else { D.remove_arc(u2,v2); D.add_arc(u1,v1); }
                    }
                }
            }
        }
        cout << "Exp1 " << (allow_digons?"DIG":"ORI") << " evals=" << evals << " min_t1=" << min_t1 << "\n";
    }

    // Experiment 2: Test local d+(u)=1 closure (u=0 fixed with d+(0)=1, 0->1) on Delta^+<=4 (digons & oriented)!
    cout << "\n=== Exp 2: Attack local d+(0)=1 neighborhood (t1(u,v,N+(v)), t2_arc(u->v, v->w)) on Delta^+<=4 ===\n";
    for (int allow_digons : {1, 0}) {
        int min_loc = 1e9;
        long long evals = 0;
        for (int n : {9, 12, 15, 18, 21}) {
            for (int r = 0; r < 12; ++r) {
                Digraph D(n);
                D.add_arc(0, 1);
                for (int i = 1; i < n; ++i) D.add_arc(i, (i + 1) % n);
                int extra = uniform_int_distribution<int>(n / 2, 2 * n)(rng);
                for (int e = 0; e < extra; ++e) {
                    int u = 1 + rng() % (n - 1), v = rng() % n;
                    if (u == v || D.adj[u][v]) continue;
                    if (!allow_digons && D.adj[v][u]) continue;
                    if ((int)D.out[u].size() >= 4) continue;
                    D.add_arc(u, v);
                }
                int cur = eval_local_dplus1(D, 0);
                evals++;
                for (int st = 0; st < 1500; ++st) {
                    int mv = rng() % 3;
                    int u1=-1,v1=-1,u2=-1,v2=-1; bool ok=false;
                    if (mv == 0) {
                        for (int t=0;t<10;++t) {
                            int u = 1 + rng() % (n - 1), v = rng() % n;
                            if (u!=v && !D.adj[u][v] && (allow_digons||!D.adj[v][u]) && (int)D.out[u].size()<4) {
                                D.add_arc(u,v); u1=u; v1=v; ok=true; break;
                            }
                        }
                    } else if (mv == 1) {
                        for (int t=0;t<10;++t) {
                            int u = 1 + rng() % (n - 1); if ((int)D.out[u].size()<=1) continue;
                            int v=D.out[u][rng()%D.out[u].size()]; if ((int)D.in[v].size()<=1) continue;
                            D.remove_arc(u,v); u1=u; v1=v; ok=true; break;
                        }
                    } else {
                        for (int t=0;t<10;++t) {
                            int u = 1 + rng() % (n - 1); int v=D.out[u][rng()%D.out[u].size()];
                            if ((int)D.in[v].size()<=1) continue;
                            int w=rng()%n;
                            if (w==u||w==v||D.adj[u][w]||(!allow_digons&&D.adj[w][u])) continue;
                            D.remove_arc(u,v); D.add_arc(u,w); u1=u; v1=v; u2=u; v2=w; ok=true; break;
                        }
                    }
                    if (!ok) continue;
                    int nxt = eval_local_dplus1(D, 0);
                    evals++;
                    double T = 1.5 * pow(0.05, (double)st / 1500.0);
                    if (nxt <= cur || uniform_real_distribution<double>(0,1)(rng) < exp((cur - nxt)/T)) {
                        cur = nxt;
                        if (cur < min_loc) {
                            min_loc = cur;
                            double sm2 = 0;
                            int b2 = eval_best_t2(D, sm2);
                            cout << "[LOCAL d+(0)=1 " << (allow_digons?"DIG":"ORI") << " n=" << n
                                 << "] NEW MIN local=" << min_loc << " (global_t2=" << b2 << ")\n";
                            if (min_loc < 0) print_graph(D);
                        }
                    } else {
                        if (mv==0) D.remove_arc(u1,v1);
                        else if (mv==1) D.add_arc(u1,v1);
                        else { D.remove_arc(u2,v2); D.add_arc(u1,v1); }
                    }
                }
            }
        }
        cout << "Exp2 " << (allow_digons?"DIG":"ORI") << " evals=" << evals << " min_loc=" << min_loc << "\n";
    }
    return 0;
}
