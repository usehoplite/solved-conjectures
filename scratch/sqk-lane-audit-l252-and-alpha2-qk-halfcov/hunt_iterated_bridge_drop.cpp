#include <bits/stdc++.h>
using namespace std;

bool strong_p_2dicol(int n, int Wmask, int V1mask, const vector<int>& adj, int& Q1, int& Q2) {
    for (int x = Wmask; x; x &= x - 1) {
        int v = __builtin_ctz(x);
        bool has_in = false;
        for (int y = Wmask; y; y &= y - 1) if ((adj[__builtin_ctz(y)] >> v) & 1) { has_in = true; break; }
        if (!has_in) return false;
    }
    auto acyclic_kernel = [&](int mask) -> int {
        int K = 0, rem = mask;
        while (rem) {
            int src = 0;
            for (int x = rem; x; x &= x - 1) {
                int v = __builtin_ctz(x);
                bool has_in = false;
                for (int y = rem; y; y &= y - 1) if ((adj[__builtin_ctz(y)] >> v) & 1) { has_in = true; break; }
                if (!has_in) src |= (1 << v);
            }
            if (!src) return -1;
            K |= src;
            int cov = src;
            for (int x = src; x; x &= x - 1) cov |= (adj[__builtin_ctz(x)] & rem);
            rem &= ~cov;
        }
        return K;
    };
    auto in_from = [&](int v, int S) -> bool {
        for (int x = S; x; x &= x - 1) if ((adj[__builtin_ctz(x)] >> v) & 1) return true;
        return false;
    };
    int U = V1mask, T = Wmask & ~V1mask;
    while (true) {
        int mv = 0;
        for (int x = U; x; x &= x - 1) { int v = __builtin_ctz(x); if (!in_from(v, T)) mv |= (1 << v); }
        if (!mv) break;
        U &= ~mv; T |= mv;
    }
    for (int iter = 0; iter <= n + 2; ++iter) {
        int K2 = acyclic_kernel(T);
        if (K2 < 0) return false;
        int X = 0;
        for (int x = T; x; x &= x - 1) { int v = __builtin_ctz(x); if (!in_from(v, U)) X |= (1 << v); }
        int srcX = 0;
        for (int x = X; x; x &= x - 1) { int v = __builtin_ctz(x); if (!in_from(v, X)) srcX |= (1 << v); }
        int P = K2 & srcX;
        if (!P) {
            int K1 = acyclic_kernel(U | (X & ~K2));
            if (K1 < 0) return false;
            Q1 = K1; Q2 = K2; return true;
        }
        U |= P; T &= ~P;
        while (true) {
            int mv = 0;
            for (int x = U; x; x &= x - 1) { int v = __builtin_ctz(x); if (!in_from(v, T)) mv |= (1 << v); }
            if (!mv) break;
            U &= ~mv; T |= mv;
        }
    }
    return false;
}

inline int out1_mask(int S, const vector<int>& adj) {
    int r = S;
    for (int x = S; x; x &= x - 1) r |= adj[__builtin_ctz(x)];
    return r;
}

inline int out2_mask(int S, const vector<int>& adj) {
    int o1 = out1_mask(S, adj), r = o1;
    for (int x = o1; x; x &= x - 1) r |= adj[__builtin_ctz(x)];
    return r;
}

bool is_indep(int S, const vector<int>& adj) {
    for (int x = S; x; x &= x - 1) if (adj[__builtin_ctz(x)] & S) return false;
    return true;
}

void find_ok_or_qk(int mask, const vector<int>& adj, vector<int>& out_kernels, vector<int>& qks) {
    out_kernels.clear(); qks.clear();
    if (!mask) { out_kernels.push_back(0); qks.push_back(0); return; }
    int verts[16], k = 0;
    for (int x = mask; x; x &= x - 1) verts[k++] = __builtin_ctz(x);
    function<void(int, int)> dfs = [&](int idx, int cur) {
        if (idx == k) {
            int o1 = cur;
            for (int x = cur; x; x &= x - 1) o1 |= (adj[__builtin_ctz(x)] & mask);
            if (o1 == mask) { out_kernels.push_back(cur); qks.push_back(cur); return; }
            int o2 = o1;
            for (int x = o1; x; x &= x - 1) o2 |= (adj[__builtin_ctz(x)] & mask);
            if (o2 == mask) qks.push_back(cur);
            return;
        }
        dfs(idx + 1, cur);
        int v = verts[idx];
        bool conflict = (adj[v] & cur) != 0;
        if (!conflict) {
            for (int x = cur; x; x &= x - 1) if ((adj[__builtin_ctz(x)] >> v) & 1) { conflict = true; break; }
        }
        if (!conflict) dfs(idx + 1, cur | (1 << v));
    };
    dfs(0, 0);
}

// Strict 1-step & Iterated Y_i-Bridge-with-Drop (where Y is restricted to N^+(dropped) cap N^-(R), or full N^-(R)\N^+[Q])
int eval_side(int n, const vector<int>& adj, int QW, int& final_Q, int& steps_used, bool& saw_cycle) {
    int full = (1 << n) - 1;
    int half = n / 2;
    int M = full & ~out2_mask(QW, adj);
    int KM = 0, rem = M;
    while (rem) {
        int src = 0;
        for (int x = rem; x; x &= x - 1) {
            int v = __builtin_ctz(x);
            bool has_in = false;
            for (int y = rem; y; y &= y - 1) if ((adj[__builtin_ctz(y)] >> v) & 1) { has_in = true; break; }
            if (!has_in) src |= (1 << v);
        }
        if (!src) return -2;
        KM |= src;
        int cov = src;
        for (int x = src; x; x &= x - 1) cov |= (adj[__builtin_ctz(x)] & rem);
        rem &= ~cov;
    }
    if (__builtin_popcount(QW) + __builtin_popcount(KM) > half) return -1;

    int B = QW & out1_mask(KM, adj);
    if (!B) { final_Q = QW | KM; steps_used = 0; return 0; }
    int Qhat = (QW & ~B) | KM;
    int R = full & ~out2_mask(Qhat, adj);
    if (!R) { final_Q = Qhat; steps_used = 0; return 1; }

    int NB = out1_mask(B, adj) & ~B;
    int Y = 0;
    for (int x = NB; x; x &= x - 1) { int y = __builtin_ctz(x); if (adj[y] & R) Y |= (1 << y); }
    vector<int> oks, qks;
    find_ok_or_qk(Y, adj, oks, qks);

    // 2: conflict-free 1-step Y-bridge (out-kernel of Y with no arcs to Q_W \ B)
    for (int KY : oks) {
        int C = (QW & ~B) & out1_mask(KY, adj);
        if (C == 0) {
            int Q1 = Qhat | KY;
            if (__builtin_popcount(Q1) <= half && is_indep(Q1, adj) && out2_mask(Q1, adj) == full) {
                final_Q = Q1; steps_used = 1; return 2;
            }
        }
    }
    // 3: 1-step Bridge-with-Drop (out-kernel or QK of Y, dropping C = Qhat cap N^+(KY))
    for (int KY : qks) {
        int C = Qhat & out1_mask(KY, adj);
        int Q1 = (Qhat & ~C) | KY;
        if (__builtin_popcount(Q1) <= half && is_indep(Q1, adj) && out2_mask(Q1, adj) == full) {
            final_Q = Q1; steps_used = 1; return 3;
        }
    }
    // 4: Iterated Bridge-with-Drop (tracking visited states for cycles!)
    set<int> visited;
    visited.insert(Qhat);
    queue<tuple<int,int,int>> q; // (Qcur, last_dropped, depth)
    for (int KY : qks) {
        int C = Qhat & out1_mask(KY, adj);
        int Q1 = (Qhat & ~C) | KY;
        if (is_indep(Q1, adj)) {
            if (visited.count(Q1)) saw_cycle = true;
            else { visited.insert(Q1); q.push({Q1, C, 1}); }
        }
    }
    while (!q.empty()) {
        auto [Qcur, lastC, d] = q.front(); q.pop();
        if (d >= 8) continue;
        int Rcur = full & ~out2_mask(Qcur, adj);
        if (!Rcur) {
            if (__builtin_popcount(Qcur) <= half) { final_Q = Qcur; steps_used = d; return 4; }
            continue;
        }
        int outQ = out1_mask(Qcur, adj);
        // Prefer N^+(lastC) \ outQ, fallback to all non-outQ with arc to Rcur
        int NC = (out1_mask(lastC, adj) & ~lastC) & ~outQ;
        int Ycur = 0;
        for (int x = NC; x; x &= x - 1) { int y = __builtin_ctz(x); if (adj[y] & Rcur) Ycur |= (1 << y); }
        if (!Ycur) {
            for (int y = 0; y < n; ++y) if (!((outQ >> y) & 1) && (adj[y] & Rcur)) Ycur |= (1 << y);
        }
        vector<int> o2, q2;
        find_ok_or_qk(Ycur, adj, o2, q2);
        for (int KY : q2) {
            int C = Qcur & out1_mask(KY, adj);
            int Qnxt = (Qcur & ~C) | KY;
            if (!is_indep(Qnxt, adj)) continue;
            if (out2_mask(Qnxt, adj) == full && __builtin_popcount(Qnxt) <= half) {
                final_Q = Qnxt; steps_used = d + 1; return 4;
            }
            if (visited.count(Qnxt)) { saw_cycle = true; continue; }
            if (visited.size() < 256) { visited.insert(Qnxt); q.push({Qnxt, C, d + 1}); }
        }
    }
    return -1;
}

int main() {
    mt19937 rng(20261205);
    long long valid = 0, both_blocked = 0, all3_fail = 0;
    long long closed_1step = 0, closed_iter = 0, total_fail = 0, cycles_seen = 0;
    int max_steps_needed = 0;
    int min_all3_n = 99;
    vector<int> min_all3_adj;
    int min_all3_W = 0, min_all3_V1 = 0, min_all3_Q1 = 0, min_all3_Q2 = 0;
    int min_fail_n = 99;
    vector<int> min_fail_adj;
    int min_fail_W = 0, min_fail_V1 = 0, min_fail_Q1 = 0, min_fail_Q2 = 0;

    auto t0 = chrono::steady_clock::now();
    for (int trial = 0; trial < 5000000; ++trial) {
        if ((trial & 16383) == 0) {
            double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            if (sec > 15.0) break;
        }
        int n = (trial % 3 == 0) ? (8 + (rng() % 2)) : (9 + (rng() % 6)); // 8..14, heavy on 8,9
        int v3_sz = 1 + (rng() % min(4, n - 5));
        int w_sz = n - v3_sz;
        int v1_sz = 2 + (rng() % (w_sz - 3));
        int Wmask = (1 << w_sz) - 1;
        int V1mask = (1 << v1_sz) - 1;

        vector<int> adj(n, 0);
        // Sparse W internal (p = 20..35%), very sparse W -> V3 (1-2 arcs per v in V3!), DENSE V3 -> W (50..85%)!
        int p_w = 18 + (rng() % 22);
        for (int u = 0; u < w_sz; ++u) {
            int cu = (u < v1_sz) ? 0 : 1;
            for (int v = 0; v < w_sz; ++v) {
                if (u == v) continue;
                int cv = (v < v1_sz) ? 0 : 1;
                if (cu == cv) {
                    if (u < v && (int)(rng() % 100) < p_w) adj[u] |= (1 << v);
                } else {
                    if ((int)(rng() % 100) < p_w) adj[u] |= (1 << v);
                }
            }
        }
        // Acyclic V3
        for (int u = w_sz; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if ((rng() % 100) < 20) adj[u] |= (1 << v);
        // Each v in V3 gets 1 (or 2) random in-neighbors from W!
        for (int v = w_sz; v < n; ++v) {
            int deg = 1 + ((rng() % 100) < 25 ? 1 : 0);
            for (int d = 0; d < deg; ++d) {
                int u = rng() % w_sz;
                adj[u] |= (1 << v);
            }
        }
        // Dense V3 -> W arcs (to trigger blocking B = Q_W cap N^+(K_M)!)
        int p_back = 45 + (rng() % 45);
        for (int u = w_sz; u < n; ++u)
            for (int v = 0; v < w_sz; ++v)
                if ((int)(rng() % 100) < p_back) adj[u] |= (1 << v);

        int Q1 = 0, Q2 = 0;
        if (!strong_p_2dicol(n, Wmask, V1mask, adj, Q1, Q2)) continue;
        valid++;

        int fq1 = 0, fq2 = 0, st1 = 0, st2 = 0;
        bool cyc1 = false, cyc2 = false;
        int r1 = eval_side(n, adj, Q1, fq1, st1, cyc1);
        int r2 = eval_side(n, adj, Q2, fq2, st2, cyc2);
        if (r1 == 0 || r2 == 0) continue;
        both_blocked++;
        if (r1 == 1 || r2 == 1 || r1 == 2 || r2 == 2) continue;
        all3_fail++;
        if (cyc1 || cyc2) cycles_seen++;
        if (r1 == 3 || r2 == 3) {
            closed_1step++;
            max_steps_needed = max(max_steps_needed, 1);
        } else if (r1 == 4 || r2 == 4) {
            closed_iter++;
            int st = (r1 == 4 && r2 == 4) ? min(st1, st2) : (r1 == 4 ? st1 : st2);
            max_steps_needed = max(max_steps_needed, st);
        } else {
            total_fail++;
            if (n < min_fail_n) {
                min_fail_n = n; min_fail_adj = adj;
                min_fail_W = Wmask; min_fail_V1 = V1mask; min_fail_Q1 = Q1; min_fail_Q2 = Q2;
            }
        }
        if (n < min_all3_n) {
            min_all3_n = n; min_all3_adj = adj;
            min_all3_W = Wmask; min_all3_V1 = V1mask; min_all3_Q1 = Q1; min_all3_Q2 = Q2;
        }
    }

    cout << "Valid stressed k=3 SF-W: " << valid << "\n";
    cout << "Both-blocked: " << both_blocked << "\n";
    cout << "All-3-fail: " << all3_fail << "\n";
    cout << "  Closed by 1-step Bridge-with-Drop: " << closed_1step << "\n";
    cout << "  Closed by Iterated Bridge-with-Drop (>=2 steps): " << closed_iter << " (max steps=" << max_steps_needed << ")\n";
    cout << "  TOTAL FAIL (even Iterated fails BOTH sides): " << total_fail << "\n";
    cout << "  Cycles seen during iterated search: " << cycles_seen << "\n";
    if (!min_all3_adj.empty()) {
        cout << "Minimal all-3-fail witness n=" << min_all3_n
             << " W=" << min_all3_W << " V1=" << min_all3_V1
             << " Q1=" << min_all3_Q1 << " Q2=" << min_all3_Q2 << "\nadj: ";
        for (int x : min_all3_adj) cout << x << " ";
        cout << "\n";
    }
    if (!min_fail_adj.empty()) {
        cout << "Minimal TOTAL-FAIL witness n=" << min_fail_n
             << " W=" << min_fail_W << " V1=" << min_fail_V1
             << " Q1=" << min_fail_Q1 << " Q2=" << min_fail_Q2 << "\nadj: ";
        for (int x : min_fail_adj) cout << x << " ";
        cout << "\n";
    }
    return 0;
}
