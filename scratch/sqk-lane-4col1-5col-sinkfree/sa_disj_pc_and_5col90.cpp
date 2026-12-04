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

pair<bool, pair<u64,u64>> find_disj_pc_direct(const Digraph &D, int max_q1 = 50000) {
    u64 all = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1);
    u64 n1[64], n2[64], adj[64];
    for (int u = 0; u < D.n; u++) {
        n1[u] = D.out[u] | (1ULL << u);
        n2[u] = D.nplus2_closed(1ULL << u);
        adj[u] = D.out[u] | D.in[u] | (1ULL << u);
    }
    auto find_q2 = [&](u64 Q1, u64 cov1) -> u64 {
        u64 must1 = all & ~cov1;
        u64 avail0 = all & ~Q1;
        u64 found_q2 = 0; bool ok = false;
        function<void(u64, u64, u64, u64)> dfs2 = [&](u64 Q2, u64 d1, u64 d2, u64 av) {
            if (ok) return;
            u64 rem1 = must1 & ~d1, rem2 = all & ~d2;
            if (rem1 == 0 && rem2 == 0) { ok = true; found_q2 = Q2; return; }
            int best_cnt = 1000; u64 best_cand = 0;
            u64 t = rem1;
            while (t) {
                int v = __builtin_ctzll(t); t &= t - 1;
                u64 cand = (D.in[v] | (1ULL << v)) & av;
                int c = __builtin_popcountll(cand);
                if (c == 0) return;
                if (c < best_cnt) { best_cnt = c; best_cand = cand; if (c == 1) break; }
            }
            if (best_cnt > 1) {
                u64 t2 = rem2;
                while (t2) {
                    int v = __builtin_ctzll(t2); t2 &= t2 - 1;
                    u64 cand = 0, ta = av;
                    while (ta) { int u = __builtin_ctzll(ta); ta &= ta - 1; if ((n2[u] >> v) & 1ULL) cand |= (1ULL << u); }
                    int c = __builtin_popcountll(cand);
                    if (c == 0) return;
                    if (c < best_cnt) { best_cnt = c; best_cand = cand; if (c == 1) break; }
                }
            }
            while (best_cand) {
                int u = __builtin_ctzll(best_cand); best_cand &= best_cand - 1;
                dfs2(Q2 | (1ULL << u), d1 | n1[u], d2 | n2[u], av & ~adj[u]);
                if (ok) return;
                av &= ~(1ULL << u);
            }
        };
        dfs2(0, 0, 0, avail0);
        return ok ? found_q2 : 0;
    };

    bool found = false; u64 ans1 = 0, ans2 = 0; int tried = 0;
    function<void(u64, u64, u64, u64)> dfs1 = [&](u64 Q1, u64 d1, u64 d2, u64 av) {
        if (found || tried >= max_q1) return;
        u64 rem = all & ~d2;
        if (rem == 0) {
            tried++;
            u64 q2 = find_q2(Q1, d1);
            if (q2 != 0) { found = true; ans1 = Q1; ans2 = q2; }
            return;
        }
        int best_cnt = 1000; u64 best_cand = 0; u64 t = rem;
        while (t) {
            int v = __builtin_ctzll(t); t &= t - 1;
            u64 cand = 0, ta = av;
            while (ta) { int u = __builtin_ctzll(ta); ta &= ta - 1; if ((n2[u] >> v) & 1ULL) cand |= (1ULL << u); }
            int c = __builtin_popcountll(cand);
            if (c == 0) return;
            if (c < best_cnt) { best_cnt = c; best_cand = cand; if (c == 1) break; }
        }
        while (best_cand) {
            int u = __builtin_ctzll(best_cand); best_cand &= best_cand - 1;
            dfs1(Q1 | (1ULL << u), d1 | n1[u], d2 | n2[u], av & ~adj[u]);
            if (found || tried >= max_q1) return;
            av &= ~(1ULL << u);
        }
    };
    dfs1(0, 0, 0, all);
    return {found, {ans1, ans2}};
}

// Count Disjoint PC pairs and max coverage among disjoint QK pairs (for SA objective)
pair<int,int> score_disj_pc(const Digraph &D, int max_qks = 600) {
    u64 all = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1);
    u64 n2[64], adj[64];
    for (int u = 0; u < D.n; u++) {
        n2[u] = D.nplus2_closed(1ULL << u);
        adj[u] = D.out[u] | D.in[u] | (1ULL << u);
    }
    vector<pair<u64,u64>> qks;
    function<void(u64, u64, u64)> dfs = [&](u64 Q, u64 dom, u64 avail) {
        if ((int)qks.size() >= max_qks) return;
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
            if ((int)qks.size() >= max_qks) return;
            avail &= ~(1ULL << u);
        }
    };
    dfs(0, 0, all);
    int pc_cnt = 0, disj_cnt = 0;
    for (size_t i = 0; i < qks.size(); i++)
        for (size_t j = i + 1; j < qks.size(); j++)
            if ((qks[i].first & qks[j].first) == 0) {
                disj_cnt++;
                if ((qks[i].second | qks[j].second) == all) pc_cnt++;
            }
    return {pc_cnt, disj_cnt};
}

void print_mask(u64 m) {
    cout << "{"; bool f = true;
    while (m) { int u = __builtin_ctzll(m); m &= m-1; if (!f) cout << ","; cout << u; f=false; }
    cout << "}";
}

int main() {
    // 1. Verify Disjoint PC on CE20_5col_SC_digon and CE23_5col_SC_ori
    cout << "=== 1. VERIFY DISJOINT PC ON 5-COL OBSTRUCTIONS ===" << endl;
    {
        Digraph D(20);
        vector<pair<int,int>> a = {
            {0,2},{0,3},{0,10},{1,0},{1,2},{1,8},{1,11},{2,3},{2,5},{2,6},{2,9},{2,12},
            {3,1},{3,9},{3,13},{4,6},{4,7},{4,14},{5,1},{5,3},{5,4},{5,7},{5,15},
            {6,5},{6,8},{6,16},{7,6},{7,8},{7,17},{8,4},{8,5},{8,18},{9,0},{9,1},{9,19},
            {10,0},{11,1},{12,2},{13,3},{14,4},{15,5},{16,6},{17,7},{18,8},{19,9}
        };
        for (auto [u,v] : a) D.add_arc(u,v);
        auto [ok, qp] = find_disj_pc_direct(D);
        cout << "CE20_5col_SC_digon Disj_PC = " << ok << " ";
        if (ok) { print_mask(qp.first); cout << " & "; print_mask(qp.second); }
        cout << endl;
    }
    {
        // CE23_5col_SC_ori = Base10_5col_ori + C3 drain + 10 private vertices + return arc z0 -> 1
        Digraph D(23);
        vector<pair<int,int>> a = {
            {0,2},{0,3},{0,13},{1,0},{1,2},{1,14},{2,3},{2,4},{2,5},{2,9},{2,15},
            {3,1},{3,7},{3,9},{3,16},{4,1},{4,3},{4,6},{4,7},{4,17},{5,4},{5,7},{5,18},
            {6,5},{6,8},{6,19},{7,6},{7,8},{7,9},{7,20},{8,1},{8,2},{8,4},{8,5},{8,21},
            {9,0},{9,1},{9,22},{10,11},{11,12},{12,10},{13,10},{14,11},{15,11},{16,11},
            {17,11},{18,10},{19,11},{20,11},{21,11},{22,11}
        };
        for (auto [u,v] : a) D.add_arc(u,v);
        D.add_arc(10, 1); // return arc making it SC
        auto [ok, qp] = find_disj_pc_direct(D);
        cout << "CE23_5col_SC_ori (ret 10->1) SC=" << D.is_strongly_connected() << " Disj_PC = " << ok << " ";
        if (ok) { print_mask(qp.first); cout << " & "; print_mask(qp.second); }
        cout << endl;
    }

    // 2. Direct SA attacking Disjoint PC on sink-free 4-col+1v, 5-col, and Bip+Acyc+IS!
    cout << "\n=== 2. DIRECT ADVERSARIAL SA ON DISJOINT PC (SINK-FREE) ===" << endl;
    mt19937 rng(20261204);
    auto run_pc_sa = [&](const string &label, int mode, int n, bool allow_dig, int restarts, int steps) {
        // mode 0: 4-col+1v, mode 1: 5-col, mode 2: Bip+Acyc+IS
        int min_pc = 1e9, min_disj = 1e9;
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
            auto [pc, dj] = (D.source_free() && D.sink_free()) ? score_disj_pc(D) : make_pair(1000000, 1000000);
            int cur = pc;
            if (pc < min_pc) min_pc = pc;
            if (dj < min_disj) min_disj = dj;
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
                auto [npc, ndj] = (D.source_free() && D.sink_free()) ? score_disj_pc(D) : make_pair(1000000, 1000000);
                double T = 3.0 * pow(0.02, (double)st / steps);
                if (npc <= cur || uniform_real_distribution<double>(0,1)(rng) < exp((cur - npc) / T)) {
                    cur = npc;
                    if (npc < min_pc) min_pc = npc;
                    if (ndj < min_disj) min_disj = ndj;
                } else {
                    D.del_arc(u,v); D.del_arc(v,u);
                    if (huv) D.add_arc(u,v);
                    if (hvu) D.add_arc(v,u);
                }
            }
        }
        cout << "  " << label << " (n=" << n << ", dig=" << allow_dig << "): min_Disj_PC_pairs=" << min_pc
             << ", min_Disj_QK_pairs=" << min_disj << endl;
    };

    for (int n : {9, 11, 13}) {
        run_pc_sa("4-col+1v", 0, n, false, 30, 800);
        run_pc_sa("4-col+1v", 0, n, true, 20, 600);
    }
    for (int n : {10, 12, 14}) {
        run_pc_sa("5-col", 1, n, false, 25, 700);
        run_pc_sa("5-col", 1, n, true, 15, 500);
    }
    for (int n : {10, 12, 14}) {
        run_pc_sa("Bip+Acyc+IS", 2, n, false, 25, 700);
        run_pc_sa("Bip+Acyc+IS", 2, n, true, 15, 500);
    }
    return 0;
}
