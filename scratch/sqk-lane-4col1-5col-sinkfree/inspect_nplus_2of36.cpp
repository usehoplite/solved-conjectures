#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;

struct Digraph {
    int n;
    u64 out[64], in[64];
    int col[64];
    Digraph(int n_ = 0) : n(n_) { memset(out,0,sizeof(out)); memset(in,0,sizeof(in)); memset(col,0,sizeof(col)); }
    void add_arc(int u, int v) { if (u==v) return; out[u]|=(1ULL<<v); in[v]|=(1ULL<<u); }
    void del_arc(int u, int v) { out[u]&=~(1ULL<<v); in[v]&=~(1ULL<<u); }
    bool has_arc(int u, int v) const { return (out[u]>>v)&1ULL; }
    bool source_free() const { for (int i=0;i<n;i++) if (!in[i]) return false; return true; }
    bool sink_free() const { for (int i=0;i<n;i++) if (!out[i]) return false; return true; }
    u64 nplus_open(u64 S) const { u64 r=0,t=S; while(t){int u=__builtin_ctzll(t);t&=t-1;r|=out[u];} return r; }
};

void enum_out_kernels(const Digraph &D, u64 mask, vector<u64> &res, int limit = 256) {
    res.clear();
    function<void(u64, u64, u64)> dfs = [&](u64 K, u64 dom, u64 avail) {
        if ((int)res.size() >= limit) return;
        u64 rem = mask & ~dom;
        if (rem == 0) { res.push_back(K); return; }
        int best_cnt = 1000; u64 best_cand = 0; u64 t = rem;
        while (t) {
            int v = __builtin_ctzll(t); t &= t - 1;
            u64 cand = ((D.in[v] | (1ULL << v)) & avail);
            int c = __builtin_popcountll(cand);
            if (c == 0) return;
            if (c < best_cnt) { best_cnt = c; best_cand = cand; if (c == 1) break; }
        }
        while (best_cand) {
            int u = __builtin_ctzll(best_cand); best_cand &= best_cand - 1;
            dfs(K | (1ULL << u), dom | ((D.out[u] | (1ULL << u)) & mask),
                avail & ~(D.out[u] | D.in[u] | (1ULL << u)));
            if ((int)res.size() >= limit) return;
            avail &= ~(1ULL << u);
        }
    };
    dfs(0, 0, mask);
}

bool test_split_thm32(const Digraph &D, u64 A1, u64 A2, u64 A3) {
    u64 tA1 = A1 | (A2 & ~D.nplus_open(A1));
    u64 tA2 = A2 & D.nplus_open(A1);
    u64 tA1p = tA1 | (A3 & ~D.nplus_open(tA1));
    u64 A3p = A3 & D.nplus_open(tA1);
    u64 W = tA2 | A3p;
    u64 U = tA1p & ~D.nplus_open(W);
    vector<u64> KUs, oks;
    enum_out_kernels(D, U, KUs, 256);
    for (u64 KU : KUs) {
        u64 Wprime = W & ~D.nplus_open(KU);
        enum_out_kernels(D, Wprime, oks, 1);
        if (!oks.empty()) return true;
    }
    return false;
}

int main() {
    mt19937 rng(12345);
    int n = 11;
    int best36 = 100; Digraph bestD;
    for (int r = 0; r < 100 && best36 > 0; r++) {
        Digraph D(n);
        for (int i = 0; i < n-1; i++) D.col[i] = i % 4;
        D.col[n-1] = 4;
        int rv = n - 1;
        auto allowed = [&](int u, int v) {
            if (u==v || D.col[u]==D.col[v]) return false;
            if (u==rv && D.col[v]==3) return false;
            return true;
        };
        for (int u=0;u<n;u++) for (int v=u+1;v<n;v++) {
            if (D.col[u]==D.col[v]) continue;
            bool uv=allowed(u,v), vu=allowed(v,u);
            if (uv&&vu) { int m=rng()%3; if (m==1) D.add_arc(u,v); else if (m==2) D.add_arc(v,u); }
            else if (uv && rng()%2) D.add_arc(u,v);
            else if (vu && rng()%2) D.add_arc(v,u);
        }
        for (int u=0;u<n;u++) {
            if (!D.in[u]) for (int v=0;v<n;v++) if (allowed(v,u)) { D.add_arc(v,u); break; }
            if (!D.out[u]) for (int v=0;v<n;v++) if (allowed(u,v)) { D.add_arc(u,v); break; }
        }
        auto eval = [&](const Digraph &G, bool verbose = false) {
            if (!G.source_free() || !G.sink_free()) return 1000;
            u64 C[5] = {0,0,0,0,0};
            for (int i=0;i<G.n;i++) C[G.col[i]] |= (1ULL<<i);
            int pairs[6][4] = {{0,1,2,3},{0,2,1,3},{0,3,1,2},{2,3,0,1},{1,3,0,2},{1,2,0,3}};
            int tot = 0;
            for (int i=0;i<6;i++) {
                u64 P = C[pairs[i][0]]|C[pairs[i][1]], Q = C[pairs[i][2]]|C[pairs[i][3]];
                bool b1 = test_split_thm32(G,P,Q,C[4]);
                bool b2 = test_split_thm32(G,P,C[4],Q);
                bool b3 = test_split_thm32(G,C[4],P,Q);
                tot += b1+b2+b3;
                if (verbose) {
                    if (b1) cout << "  PASS std (" << pairs[i][0] << pairs[i][1] << "," << pairs[i][2] << pairs[i][3] << ",r)\n";
                    if (b2) cout << "  PASS mid (" << pairs[i][0] << pairs[i][1] << ",r," << pairs[i][2] << pairs[i][3] << ")\n";
                    if (b3) cout << "  PASS fst (r," << pairs[i][0] << pairs[i][1] << "," << pairs[i][2] << pairs[i][3] << ")\n";
                }
            }
            u64 C3r = C[3]|C[4];
            int tri[3][3] = {{0,1,2},{0,2,1},{1,2,0}};
            int perm[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
            string nm[3] = {"P", "S", "C3r"};
            for (int i=0;i<3;i++) {
                array<u64,3> parts = {C[tri[i][0]]|C[tri[i][1]], C[tri[i][2]], C3r};
                for (int p=0;p<6;p++) {
                    bool b = test_split_thm32(G, parts[perm[p][0]], parts[perm[p][1]], parts[perm[p][2]]);
                    tot += b;
                    if (verbose && b) {
                        cout << "  PASS extra (P=" << tri[i][0] << tri[i][1] << ", S=" << tri[i][2]
                             << "): (" << nm[perm[p][0]] << "," << nm[perm[p][1]] << "," << nm[perm[p][2]] << ")\n";
                    }
                }
            }
            return tot;
        };
        int cur = eval(D);
        if (cur < best36) { best36 = cur; bestD = D; }
        for (int st=0;st<1200 && best36>0;st++) {
            int u=rng()%n, v=rng()%n;
            if (u==v || D.col[u]==D.col[v]) continue;
            bool uv=allowed(u,v), vu=allowed(v,u);
            bool huv=D.has_arc(u,v), hvu=D.has_arc(v,u);
            D.del_arc(u,v); D.del_arc(v,u);
            if (uv&&vu) { int m=rng()%3; if (m==1) D.add_arc(u,v); else if (m==2) D.add_arc(v,u); }
            else if (uv && rng()%2) D.add_arc(u,v);
            else if (vu && rng()%2) D.add_arc(v,u);
            int nxt = eval(D);
            double T = 1.0 * pow(0.05, (double)st / 1200);
            if (nxt <= cur || uniform_real_distribution<double>(0,1)(rng) < exp((cur-nxt)/T)) {
                cur = nxt;
                if (cur < best36) { best36 = cur; bestD = D; }
            } else {
                D.del_arc(u,v); D.del_arc(v,u);
                if (huv) D.add_arc(u,v);
                if (hvu) D.add_arc(v,u);
            }
        }
    }
    cout << "Best N+(r) misses C3 thm32_36 = " << best36 << "/36" << endl;
    // Re-evaluate verbosely
    u64 C[5] = {0,0,0,0,0};
    for (int i=0;i<bestD.n;i++) C[bestD.col[i]] |= (1ULL<<i);
    int pairs[6][4] = {{0,1,2,3},{0,2,1,3},{0,3,1,2},{2,3,0,1},{1,3,0,2},{1,2,0,3}};
    for (int i=0;i<6;i++) {
        u64 P = C[pairs[i][0]]|C[pairs[i][1]], Q = C[pairs[i][2]]|C[pairs[i][3]];
        if (test_split_thm32(bestD,P,Q,C[4])) cout << "  PASS std (" << pairs[i][0] << pairs[i][1] << "," << pairs[i][2] << pairs[i][3] << ",r)\n";
        if (test_split_thm32(bestD,P,C[4],Q)) cout << "  PASS mid (" << pairs[i][0] << pairs[i][1] << ",r," << pairs[i][2] << pairs[i][3] << ")\n";
        if (test_split_thm32(bestD,C[4],P,Q)) cout << "  PASS fst (r," << pairs[i][0] << pairs[i][1] << "," << pairs[i][2] << pairs[i][3] << ")\n";
    }
    u64 C3r = C[3]|C[4];
    int tri[3][3] = {{0,1,2},{0,2,1},{1,2,0}};
    int perm[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
    string nm[3] = {"P", "S", "C3r"};
    for (int i=0;i<3;i++) {
        array<u64,3> parts = {C[tri[i][0]]|C[tri[i][1]], C[tri[i][2]], C3r};
        for (int p=0;p<6;p++) {
            if (test_split_thm32(bestD, parts[perm[p][0]], parts[perm[p][1]], parts[perm[p][2]])) {
                cout << "  PASS extra (P=" << tri[i][0] << tri[i][1] << ", S=" << tri[i][2]
                     << "): (" << nm[perm[p][0]] << "," << nm[perm[p][1]] << "," << nm[perm[p][2]] << ")\n";
            }
        }
    }
    return 0;
}
