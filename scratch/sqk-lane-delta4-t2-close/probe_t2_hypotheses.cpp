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

// Minimal local set around u (d+(u)=1, u->v): ONLY {t1(u), t1(v), t2_arc(v->w) for w in N+(v)}
int eval_minimal_local(const Digraph& D, int u, bool include_uv) {
    int v = D.out[u][0];
    int X1[1] = {u};
    int best = eval_seed(D, X1, 1, false);
    X1[0] = v;
    best = max(best, eval_seed(D, X1, 1, false));
    if (include_uv) {
        int X2[2] = {u, v};
        best = max(best, eval_seed(D, X2, 2, true));
    }
    for (int w : D.out[v]) {
        int X2[2] = {v, w};
        best = max(best, eval_seed(D, X2, 2, true));
    }
    return best;
}

void print_graph(const Digraph& D) {
    cout << "n=" << D.n << " arcs:";
    for (int u = 0; u < D.n; ++u)
        for (int v : D.out[u]) cout << " (" << u << "," << v << ")";
    cout << "\n";
}

int main() {
    mt19937 rng(20261207);

    // 1. Test minimal local set around d+(0)=1 (0->1) on Delta^+<=4 (digons allowed)
    cout << "=== Test 1: Minimal local {t1(u), t1(v), t2_arc(v->w)} on Delta^+<=4 (DIGONS) ===\n";
    for (int include_uv : {0, 1}) {
        int min_val = 1e9;
        long long evals = 0;
        for (int n : {8, 10, 12, 15, 18, 21}) {
            for (int r = 0; r < 10; ++r) {
                Digraph D(n);
                D.add_arc(0, 1);
                for (int i = 1; i < n; ++i) D.add_arc(i, (i + 1) % n);
                int extra = uniform_int_distribution<int>(n / 2, 2 * n)(rng);
                for (int e = 0; e < extra; ++e) {
                    int u = 1 + rng() % (n - 1), v = rng() % n;
                    if (u == v || D.adj[u][v] || (int)D.out[u].size() >= 4) continue;
                    D.add_arc(u, v);
                }
                int cur = eval_minimal_local(D, 0, include_uv);
                evals++;
                for (int st = 0; st < 1200; ++st) {
                    int mv = rng() % 3;
                    int u1=-1,v1=-1,u2=-1,v2=-1; bool ok=false;
                    if (mv == 0) {
                        for (int t=0;t<10;++t) {
                            int u = 1 + rng() % (n - 1), v = rng() % n;
                            if (u!=v && !D.adj[u][v] && (int)D.out[u].size()<4) {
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
                            if (w==u||w==v||D.adj[u][w]) continue;
                            D.remove_arc(u,v); D.add_arc(u,w); u1=u; v1=v; u2=u; v2=w; ok=true; break;
                        }
                    }
                    if (!ok) continue;
                    int nxt = eval_minimal_local(D, 0, include_uv);
                    evals++;
                    double T = 1.5 * pow(0.05, (double)st / 1200.0);
                    if (nxt <= cur || uniform_real_distribution<double>(0,1)(rng) < exp((cur - nxt)/T)) {
                        cur = nxt;
                        if (cur < min_val) {
                            min_val = cur;
                            cout << "[include_uv=" << include_uv << " n=" << n << "] NEW MIN=" << min_val << "\n";
                            if (min_val < 0) print_graph(D);
                        }
                    } else {
                        if (mv==0) D.remove_arc(u1,v1);
                        else if (mv==1) D.add_arc(u1,v1);
                        else { D.remove_arc(u2,v2); D.add_arc(u1,v1); }
                    }
                }
            }
        }
        cout << "Test1 include_uv=" << include_uv << " evals=" << evals << " min=" << min_val << "\n";
    }

    // 2. Test structured 2 <= d^+ <= 4 gadgets (try to break t=1!)
    // Idea: Replace each pendant digon-leaf of G_9^{dig} with a digon-pair {a, b} (d+(a)=d+(b)=2: a<->b, a->v, b->v)!
    // Wait: if v -> a, v -> b, and a <-> b, a -> v, b -> v:
    // Check! d+(v) = 2 core + 2 leaves = 4, d+(a) = 2, d+(b) = 2!
    // Wait: N^-(a) = {v, b} (size 2, NOT 1!), so a is NOT in S(core_prev) unless b is also in N^+(core_prev) — NOT!
    // What if v -> {a, b} where a -> {v, c}, b -> {v, c} (so a, b have d^- = 1, d^+ = 2!)?
    // Check! In G_9^{dig}, each hub i in K_3^{<->} has 2 leaves l_{i,0}, l_{i,1}, and l_{i,t} -> {i, (i+1)%3}!
    // That has d^+(l) = 2, d^-(l) = 1!!
    cout << "\n=== Test 2: Structured 2 <= d^+ <= 4 gadgets for t=1 ===\n";
    auto check_t1_t2 = [&](const string& name, const Digraph& D) {
        int min_o = 1e9, max_o = 0;
        for (int i = 0; i < D.n; ++i) { min_o = min(min_o, (int)D.out[i].size()); max_o = max(max_o, (int)D.out[i].size()); }
        int bt1 = -1e9, barc = -1e9, bis = -1e9;
        for (int v = 0; v < D.n; ++v) { int X[1]={v}; bt1 = max(bt1, eval_seed(D, X, 1, false)); }
        for (int u = 0; u < D.n; ++u) for (int v : D.out[u]) { int X[2]={u,v}; barc = max(barc, eval_seed(D, X, 2, true)); }
        for (int u = 0; u < D.n; ++u) for (int v = u+1; v < D.n; ++v) if (!D.adj[u][v] && !D.adj[v][u]) { int X[2]={u,v}; bis = max(bis, eval_seed(D, X, 2, false)); }
        cout << "[" << name << "] n=" << D.n << " d+ in [" << min_o << "," << max_o << "] | t1=" << bt1 << " t2_is=" << bis << " t2_arc=" << barc << "\n";
    };

    // 2a: C_k^{<->} + 2 leaves/v where leaves point to {i, (i+1)%k} (d+ = 2, d- = 1)
    for (int k : {3, 4, 5}) {
        Digraph D(3 * k);
        for (int i = 0; i < k; ++i) {
            D.add_arc(i, (i+1)%k); D.add_arc(i, (i+k-1)%k);
            for (int t = 0; t < 2; ++t) {
                int lf = k + 2*i + t;
                D.add_arc(i, lf);
                D.add_arc(lf, i);
                D.add_arc(lf, (i+1)%k);
            }
        }
        check_t1_t2("Ck_dig+2lf(d+=2,to_i_i+1)", D);
    }
    // 2b: C_k[I_2] + 2 leaves/v where leaves point to partner AND other leaf (d+=2, oriented!)
    for (int k : {3, 4, 5}) {
        int H = 2*k;
        Digraph D(6*k);
        for (int i = 0; i < k; ++i) {
            int nxt = (i+1)%k;
            for (int a = 0; a < 2; ++a) for (int b = 0; b < 2; ++b) D.add_arc(2*i+a, 2*nxt+b);
            for (int a = 0; a < 2; ++a) {
                int h = 2*i+a, p = 2*i+(1-a);
                int lf0 = H + 2*h, lf1 = H + 2*h + 1;
                D.add_arc(h, lf0); D.add_arc(h, lf1);
                D.add_arc(lf0, p); D.add_arc(lf1, p);
                // add 2nd out-arc from lf0, lf1: to prev layer!
                int prev = (i+k-1)%k;
                D.add_arc(lf0, 2*prev + a);
                D.add_arc(lf1, 2*prev + (1-a));
            }
        }
        check_t1_t2("Ck[I2]+2lf(d+=2,ori,to_p_prev)", D);
    }
    // 2c: C_k[I_2] + 2 leaves/v where leaves point to {partner, next-layer-partner} (d+=2, oriented)
    for (int k : {3, 4, 5}) {
        int H = 2*k;
        Digraph D(6*k);
        for (int i = 0; i < k; ++i) {
            int nxt = (i+1)%k;
            for (int a = 0; a < 2; ++a) for (int b = 0; b < 2; ++b) D.add_arc(2*i+a, 2*nxt+b);
            for (int a = 0; a < 2; ++a) {
                int h = 2*i+a, p = 2*i+(1-a);
                int lf0 = H + 2*h, lf1 = H + 2*h + 1;
                D.add_arc(h, lf0); D.add_arc(h, lf1);
                D.add_arc(lf0, p); D.add_arc(lf1, p);
                D.add_arc(lf0, 2*nxt + a);
                D.add_arc(lf1, 2*nxt + (1-a));
            }
        }
        check_t1_t2("Ck[I2]+2lf(d+=2,ori,to_p_nxt)", D);
    }
    // 2d: C_k[I_3] + 1 leaf/v (d+=4 for hubs, d+=2 for leaves -> to the 2 partners in same layer!)
    for (int k : {3, 4, 5}) {
        int H = 3*k;
        Digraph D(2*H);
        for (int i = 0; i < k; ++i) {
            int nxt = (i+1)%k;
            for (int a = 0; a < 3; ++a) for (int b = 0; b < 3; ++b) D.add_arc(3*i+a, 3*nxt+b);
            for (int a = 0; a < 3; ++a) {
                int h = 3*i+a, lf = H + h;
                D.add_arc(h, lf);
                D.add_arc(lf, 3*i + (a+1)%3);
                D.add_arc(lf, 3*i + (a+2)%3);
            }
        }
        check_t1_t2("Ck[I3]+1lf(d+=2,ori)", D);
    }
    // 2e: C_k[I_2] + 2 leaves/v where leaves point to BOTH vertices of same layer (digon to h + partner -> d+=2)!
    for (int k : {3, 4, 5}) {
        int H = 2*k;
        Digraph D(6*k);
        for (int i = 0; i < k; ++i) {
            int nxt = (i+1)%k;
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
        check_t1_t2("Ck[I2]+2lf(d+=2,dig,to_h_p)", D);
    }
    return 0;
}
