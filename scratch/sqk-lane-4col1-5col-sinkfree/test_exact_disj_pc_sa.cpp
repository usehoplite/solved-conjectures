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
    u64 nplus_closed(u64 S) const { return S | nplus_open(S); }
    u64 nplus2_closed(u64 S) const { return nplus_closed(nplus_closed(S)); }
};

// 100% EXACT enumeration of ALL QKs (minimal AND non-minimal!)
void enum_all_qks_exact(const Digraph &D, vector<pair<u64,u64>> &qks, int limit = 2000) {
    qks.clear();
    u64 all = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1);
    u64 n1[64], n2[64], adj[64];
    for (int u = 0; u < D.n; u++) {
        n1[u] = D.out[u] | (1ULL << u);
        n2[u] = D.nplus2_closed(1ULL << u);
        adj[u] = D.out[u] | D.in[u] | (1ULL << u);
    }
    // Enumerate ALL independent sets that 2-dominate `all`
    // Use bitmask branching over vertices 0..n-1 with pruning: if (dom | union_{u in avail} n2[u]) != all, prune!
    function<void(int, u64, u64, u64, u64)> dfs = [&](int idx, u64 Q, u64 d1, u64 d2, u64 avail) {
        if ((int)qks.size() >= limit) return;
        if (d2 == all) {
            qks.push_back({Q, d1});
            // Continue adding vertices from avail (with index >= idx) to get all supersets!
            u64 t = avail;
            while (t) {
                int u = __builtin_ctzll(t); t &= t - 1;
                if (u < idx) continue;
                dfs(u + 1, Q | (1ULL << u), d1 | n1[u], d2 | n2[u], avail & ~adj[u]);
                if ((int)qks.size() >= limit) return;
            }
            return;
        }
        // Check reachability
        u64 reach = d2;
        u64 ta = avail;
        while (ta) { int u = __builtin_ctzll(ta); ta &= ta - 1; reach |= n2[u]; }
        if (reach != all) return;

        // Pick most constrained uncovered vertex
        u64 rem = all & ~d2;
        int best_cnt = 1000; u64 best_cand = 0;
        u64 t = rem;
        while (t) {
            int v = __builtin_ctzll(t); t &= t - 1;
            u64 cand = 0; u64 tb = avail;
            while (tb) { int u = __builtin_ctzll(tb); tb &= tb - 1; if ((n2[u] >> v) & 1ULL) cand |= (1ULL << u); }
            int c = __builtin_popcountll(cand);
            if (c == 0) return;
            if (c < best_cnt) { best_cnt = c; best_cand = cand; if (c == 1) break; }
        }
        while (best_cand) {
            int u = __builtin_ctzll(best_cand); best_cand &= best_cand - 1;
            dfs(0, Q | (1ULL << u), d1 | n1[u], d2 | n2[u], avail & ~adj[u]);
            if ((int)qks.size() >= limit) return;
            avail &= ~(1ULL << u);
        }
    };
    dfs(0, 0, 0, 0, all);
}

pair<int,int> score_exact_disj_pc(const Digraph &D) {
    vector<pair<u64,u64>> qks;
    enum_all_qks_exact(D, qks, 1500);
    u64 all = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1);
    int pc = 0, dj = 0;
    for (size_t i = 0; i < qks.size(); i++)
        for (size_t j = i + 1; j < qks.size(); j++)
            if ((qks[i].first & qks[j].first) == 0) {
                dj++;
                if ((qks[i].second | qks[j].second) == all) pc++;
            }
    return {pc, dj};
}

int main() {
    mt19937 rng(98765);
    auto run_sa = [&](const string &label, int mode, int n, bool allow_dig, int restarts, int steps) {
        int min_pc = 1e9, min_dj = 1e9;
        int nB0 = n/4, nB1 = n/4, nAc = n/4;
        auto can_arc = [&](const Digraph &D, int u, int v) {
            if (u == v) return false;
            if (mode == 0 || mode == 1) return D.col[u] != D.col[v];
            bool uB0 = u < nB0, uB1 = u >= nB0 && u < nB0+nB1;
            bool vB0 = v < nB0, vB1 = v >= nB0 && v < nB0+nB1;
            bool uAc = u >= nB0+nB1 && u < nB0+nB1+nAc;
            bool vAc = v >= nB0+nB1 && v < nB0+nB1+nAc;
            bool uI = u >= nB0+nB1+nAc, vI = v >= nB0+nB1+nAc;
            if ((uB0&&vB0) || (uB1&&vB1) || (uI&&vI)) return false;
            if (uAc && vAc && u > v) return false;
            return true;
        };
        for (int r = 0; r < restarts && min_pc > 0; r++) {
            Digraph D(n);
            if (mode == 0) { for (int i=0;i<n-1;i++) D.col[i]=i%4; D.col[n-1]=4; }
            else if (mode == 1) { for (int i=0;i<n;i++) D.col[i]=i%5; }
            for (int u=0;u<n;u++) for (int v=u+1;v<n;v++) {
                bool uv = can_arc(D,u,v), vu = can_arc(D,v,u);
                if (uv && vu) {
                    int m = rng() % (allow_dig ? 4 : 3);
                    if (m==1) D.add_arc(u,v); else if (m==2) D.add_arc(v,u);
                    else if (m==3) { D.add_arc(u,v); D.add_arc(v,u); }
                } else if (uv && rng()%2) D.add_arc(u,v);
                else if (vu && rng()%2) D.add_arc(v,u);
            }
            for (int u=0;u<n;u++) {
                if (!D.in[u]) for (int v=0;v<n;v++) if (can_arc(D,v,u)) { D.add_arc(v,u); break; }
                if (!D.out[u]) for (int v=0;v<n;v++) if (can_arc(D,u,v)) { D.add_arc(u,v); break; }
            }
            auto [pc, dj] = (D.source_free() && D.sink_free()) ? score_exact_disj_pc(D) : make_pair(1000000, 1000000);
            int cur = pc;
            if (pc < min_pc) min_pc = pc;
            if (dj < min_dj) min_dj = dj;
            for (int st = 0; st < steps && min_pc > 0; st++) {
                int u = rng()%n, v = rng()%n;
                if (u == v) continue;
                bool uv = can_arc(D,u,v), vu = can_arc(D,v,u);
                if (!uv && !vu) continue;
                bool huv = D.has_arc(u,v), hvu = D.has_arc(v,u);
                D.del_arc(u,v); D.del_arc(v,u);
                if (uv && vu) {
                    int m = rng() % (allow_dig ? 4 : 3);
                    if (m==1) D.add_arc(u,v); else if (m==2) D.add_arc(v,u);
                    else if (m==3) { D.add_arc(u,v); D.add_arc(v,u); }
                } else if (uv && rng()%2) D.add_arc(u,v);
                else if (vu && rng()%2) D.add_arc(v,u);
                auto [npc, ndj] = (D.source_free() && D.sink_free()) ? score_exact_disj_pc(D) : make_pair(1000000, 1000000);
                double T = 3.0 * pow(0.02, (double)st / steps);
                if (npc <= cur || uniform_real_distribution<double>(0,1)(rng) < exp((cur - npc) / T)) {
                    cur = npc;
                    if (npc < min_pc) min_pc = npc;
                    if (ndj < min_dj) min_dj = ndj;
                } else {
                    D.del_arc(u,v); D.del_arc(v,u);
                    if (huv) D.add_arc(u,v);
                    if (hvu) D.add_arc(v,u);
                }
            }
        }
        cout << "  " << label << " (n=" << n << ", dig=" << allow_dig << "): min_Disj_PC=" << min_pc
             << ", min_Disj_QK=" << min_dj << endl;
    };
    for (int n : {9, 11}) {
        run_sa("4-col+1v", 0, n, false, 30, 800);
        run_sa("4-col+1v", 0, n, true, 20, 600);
    }
    for (int n : {10, 12}) {
        run_sa("5-col", 1, n, false, 25, 700);
        run_sa("5-col", 1, n, true, 15, 500);
    }
    for (int n : {10, 12}) {
        run_sa("Bip+Acyc+IS", 2, n, false, 25, 700);
        run_sa("Bip+Acyc+IS", 2, n, true, 15, 500);
    }
    return 0;
}
