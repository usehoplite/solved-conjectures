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
    bool is_oriented() const { for (int i=0;i<n;i++) if (out[i]&in[i]) return false; return true; }
    bool proper_coloring() const {
        for (int u=0;u<n;u++) for (int v=0;v<n;v++) if (has_arc(u,v) && col[u]==col[v]) return false;
        return true;
    }
    bool is_strongly_connected() const {
        if (n == 0) return true;
        auto bfs = [&](bool rev) {
            u64 vis = 1ULL; queue<int> q; q.push(0);
            while (!q.empty()) {
                int u = q.front(); q.pop();
                u64 nxt = (rev ? in[u] : out[u]) & ~vis;
                while (nxt) { int v = __builtin_ctzll(nxt); nxt &= nxt-1; vis|=(1ULL<<v); q.push(v); }
            }
            return vis == ((n == 64) ? ~0ULL : ((1ULL << n) - 1));
        };
        return bfs(false) && bfs(true);
    }
    u64 nplus_open(u64 S) const { u64 r=0,t=S; while(t){int u=__builtin_ctzll(t);t&=t-1;r|=out[u];} return r; }
    u64 nplus_closed(u64 S) const { return S | nplus_open(S); }
    u64 nplus2_closed(u64 S) const { return nplus_closed(nplus_closed(S)); }
};

// Exhaustive QK enumeration (no cap!)
void enum_all_qks(const Digraph &D, vector<pair<u64,u64>> &qks) {
    qks.clear();
    u64 all = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1);
    u64 n2[64], adj[64];
    for (int u = 0; u < D.n; u++) {
        n2[u] = D.nplus2_closed(1ULL << u);
        adj[u] = D.out[u] | D.in[u] | (1ULL << u);
    }
    function<void(u64, u64, u64)> dfs = [&](u64 Q, u64 dom, u64 avail) {
        u64 rem = all & ~dom;
        if (rem == 0) { qks.push_back({Q, D.nplus_closed(Q)}); return; }
        int best_cnt = 1000; u64 best_cand = 0; u64 t = rem;
        while (t) {
            int v = __builtin_ctzll(t); t &= t - 1;
            u64 cand = 0, ta = avail;
            while (ta) { int u = __builtin_ctzll(ta); ta &= ta - 1; if ((n2[u] >> v) & 1ULL) cand |= (1ULL << u); }
            int c = __builtin_popcountll(cand);
            if (c == 0) return;
            if (c < best_cnt) { best_cnt = c; best_cand = cand; if (c == 1) break; }
        }
        while (best_cand) {
            int u = __builtin_ctzll(best_cand); best_cand &= best_cand - 1;
            dfs(Q | (1ULL << u), dom | n2[u], avail & ~adj[u]);
            avail &= ~(1ULL << u);
        }
    };
    dfs(0, 0, all);
}

tuple<int,int,int> eval_qks(const Digraph &D) {
    vector<pair<u64,u64>> qks;
    enum_all_qks(D, qks);
    u64 all = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1);
    int pc = 0, dj = 0;
    for (size_t i = 0; i < qks.size(); i++)
        for (size_t j = i + 1; j < qks.size(); j++)
            if ((qks[i].first & qks[j].first) == 0) {
                dj++;
                if ((qks[i].second | qks[j].second) == all) pc++;
            }
    return {(int)qks.size(), dj, pc};
}

void print_graph(const Digraph &D, const string &name) {
    auto [nq, dj, pc] = eval_qks(D);
    cout << "=== " << name << " (n=" << D.n << ", sf=" << D.source_free()
         << ", sinkf=" << D.sink_free() << ", SC=" << D.is_strongly_connected()
         << ", ori=" << D.is_oriented() << ", colOK=" << D.proper_coloring()
         << ", #QKs=" << nq << ", #DisjQKs=" << dj << ", #DisjPC=" << pc << ") ===" << endl;
    cout << "cols: ";
    for (int i = 0; i < D.n; i++) cout << D.col[i] << (i+1<D.n?",":"");
    cout << "\narcs: ";
    bool first = true;
    for (int u = 0; u < D.n; u++)
        for (int v = 0; v < D.n; v++)
            if (D.has_arc(u, v)) { if (!first) cout << ","; cout << "(" << u << "," << v << ")"; first = false; }
    cout << endl;
}

Digraph find_disj_pc_ce(int mode, int n, bool require_sc, mt19937 &rng, int restarts = 100, int steps = 1500) {
    // mode 0: 4-col+1v (oriented), mode 1: Bip+Acyc+IS (oriented)
    int nB0 = n/4, nB1 = n/4, nAc = n/4;
    if (mode == 1 && n == 9) { nB0 = 2; nB1 = 2; nAc = 3; } // 2+2+3+2=9
    if (mode == 1 && n == 8) { nB0 = 2; nB1 = 2; nAc = 2; } // 2+2+2+2=8
    auto can_arc = [&](const Digraph &D, int u, int v) {
        if (u == v) return false;
        if (mode == 0) return D.col[u] != D.col[v];
        bool uB0 = u < nB0, uB1 = u >= nB0 && u < nB0+nB1;
        bool vB0 = v < nB0, vB1 = v >= nB0 && v < nB0+nB1;
        bool uAc = u >= nB0+nB1 && u < nB0+nB1+nAc;
        bool vAc = v >= nB0+nB1 && v < nB0+nB1+nAc;
        bool uI = u >= nB0+nB1+nAc, vI = v >= nB0+nB1+nAc;
        if ((uB0&&vB0) || (uB1&&vB1) || (uI&&vI)) return false;
        if (uAc && vAc && u > v) return false;
        return true;
    };
    Digraph bestD; int best_pc = 1e9;
    for (int r = 0; r < restarts && best_pc > 0; r++) {
        Digraph D(n);
        if (mode == 0) { for (int i=0;i<n-1;i++) D.col[i]=i%4; D.col[n-1]=4; }
        for (int u=0;u<n;u++) for (int v=u+1;v<n;v++) {
            bool uv = can_arc(D,u,v), vu = can_arc(D,v,u);
            if (uv && vu) { int m = rng()%3; if (m==1) D.add_arc(u,v); else if (m==2) D.add_arc(v,u); }
            else if (uv && rng()%2) D.add_arc(u,v);
            else if (vu && rng()%2) D.add_arc(v,u);
        }
        for (int u=0;u<n;u++) {
            if (!D.in[u]) for (int v=0;v<n;v++) if (can_arc(D,v,u)) { D.add_arc(v,u); break; }
            if (!D.out[u]) for (int v=0;v<n;v++) if (can_arc(D,u,v)) { D.add_arc(u,v); break; }
        }
        auto get_sc = [&](const Digraph &G) {
            if (!G.source_free() || !G.sink_free()) return 100000;
            if (require_sc && !G.is_strongly_connected()) return 100000;
            return get<2>(eval_qks(G));
        };
        int cur = get_sc(D);
        if (cur < best_pc) { best_pc = cur; bestD = D; }
        for (int st = 0; st < steps && best_pc > 0; st++) {
            int u = rng()%n, v = rng()%n;
            if (u == v) continue;
            bool uv = can_arc(D,u,v), vu = can_arc(D,v,u);
            if (!uv && !vu) continue;
            bool huv = D.has_arc(u,v), hvu = D.has_arc(v,u);
            D.del_arc(u,v); D.del_arc(v,u);
            if (uv && vu) { int m = rng()%3; if (m==1) D.add_arc(u,v); else if (m==2) D.add_arc(v,u); }
            else if (uv && rng()%2) D.add_arc(u,v);
            else if (vu && rng()%2) D.add_arc(v,u);
            int nxt = get_sc(D);
            double T = 2.0 * pow(0.02, (double)st / steps);
            if (nxt <= cur || uniform_real_distribution<double>(0,1)(rng) < exp((cur - nxt) / T)) {
                cur = nxt;
                if (cur < best_pc) { best_pc = cur; bestD = D; }
            } else {
                D.del_arc(u,v); D.del_arc(v,u);
                if (huv) D.add_arc(u,v);
                if (hvu) D.add_arc(v,u);
            }
        }
    }
    return bestD;
}

int main() {
    mt19937 rng(7777);
    cout << "=== 1. MINIMAL 4-COL+1V ORIENTED DISJOINT-PC COUNTEREXAMPLES (n=7,8,9) ===" << endl;
    for (int n : {7, 8, 9}) {
        auto D = find_disj_pc_ce(0, n, true, rng, 120, 1500);
        if (D.n == n && D.source_free() && D.sink_free() && get<2>(eval_qks(D)) == 0) {
            print_graph(D, "CE_4col1_DisjPC_n" + to_string(n));
            // Test private-sink blowup D^+ for ZERO DISJOINT QKs!
            Digraph Dplus(2 * n);
            for (int i = 0; i < n; i++) {
                Dplus.col[i] = D.col[i];
                Dplus.col[n + i] = (D.col[i] == 4) ? 0 : ((D.col[i] + 1) % 4);
            }
            for (int u = 0; u < n; u++)
                for (int v = 0; v < n; v++)
                    if (D.has_arc(u, v)) Dplus.add_arc(u, v);
            for (int u = 0; u < n; u++) Dplus.add_arc(u, n + u);
            print_graph(Dplus, "CE_4col1_NoDisjQKs_n" + to_string(2*n));

            // Test digon blowup (SC, sink-free!) for ZERO DISJOINT QKs!
            Digraph Ddig = Dplus;
            for (int u = 0; u < n; u++) Ddig.add_arc(n + u, u);
            auto [nqd, djd, pcd] = eval_qks(Ddig);
            cout << "  -> Digon blowup (n=" << Ddig.n << ", SC=" << Ddig.is_strongly_connected()
                 << "): #QKs=" << nqd << ", #DisjQKs=" << djd << ", #DisjPC=" << pcd << endl;
            break;
        } else {
            cout << "  n=" << n << ": best #DisjPC = " << (D.n==n ? get<2>(eval_qks(D)) : -1) << endl;
        }
    }

    cout << "\n=== 2. MINIMAL BIPARTITE + ACYCLIC + IS ORIENTED DISJOINT-PC COUNTEREXAMPLES (n=8,9,10) ===" << endl;
    for (int n : {8, 9, 10}) {
        auto D = find_disj_pc_ce(1, n, true, rng, 120, 1500);
        if (D.n == n && D.source_free() && D.sink_free() && get<2>(eval_qks(D)) == 0) {
            print_graph(D, "CE_BipAcycIS_DisjPC_n" + to_string(n));
            // Private-sink blowup (putting p_u for B0 in B1, B1 in B0, Ac/I in B0 -> STILL Bip+Acyc+IS!)
            Digraph Dplus(2 * n);
            for (int u = 0; u < n; u++)
                for (int v = 0; v < n; v++)
                    if (D.has_arc(u, v)) Dplus.add_arc(u, v);
            for (int u = 0; u < n; u++) Dplus.add_arc(u, n + u);
            auto [nqp, djp, pcp] = eval_qks(Dplus);
            cout << "  -> Private-sink blowup D^+ (n=" << Dplus.n << ", ori=1, sf=1): #QKs=" << nqp
                 << ", #DisjQKs=" << djp << ", #DisjPC=" << pcp << endl;
            break;
        } else {
            cout << "  n=" << n << ": best #DisjPC = " << (D.n==n ? get<2>(eval_qks(D)) : -1) << endl;
        }
    }
    return 0;
}
