#include <bits/stdc++.h>
using namespace std;

// Fast Strong-P on a 2-dicolorable SF subdigraph D[W] (W = V1 U V2, V1 and V2 acyclic)
// using Lane 237/243 Theorem 2.1 / 2.2 (Block-Swap).
bool strong_p_2dicol(int n, int Wmask, int V1mask, const vector<int>& adj, int& Q1, int& Q2) {
    // Verify D[W] is source-free
    for (int x = Wmask; x; x &= x - 1) {
        int v = __builtin_ctz(x);
        bool has_in = false;
        for (int y = Wmask; y; y &= y - 1) {
            int u = __builtin_ctz(y);
            if ((adj[u] >> v) & 1) { has_in = true; break; }
        }
        if (!has_in) return false;
    }
    // Helper: out-kernel of an acyclic subdigraph induced by mask
    auto acyclic_kernel = [&](int mask) -> int {
        int K = 0, rem = mask;
        while (rem) {
            int src = 0;
            for (int x = rem; x; x &= x - 1) {
                int v = __builtin_ctz(x);
                bool has_in = false;
                for (int y = rem; y; y &= y - 1) {
                    int u = __builtin_ctz(y);
                    if ((adj[u] >> v) & 1) { has_in = true; break; }
                }
                if (!has_in) src |= (1 << v);
            }
            if (!src) return -1; // not acyclic!
            K |= src;
            int cov = src;
            for (int x = src; x; x &= x - 1) cov |= (adj[__builtin_ctz(x)] & rem);
            rem &= ~cov;
        }
        return K;
    };

    int U = V1mask, T = Wmask & ~V1mask;
    // Init: move vertices of U with no in-neighbor in T to T
    auto in_from = [&](int v, int S) -> bool {
        for (int x = S; x; x &= x - 1) if ((adj[__builtin_ctz(x)] >> v) & 1) return true;
        return false;
    };
    while (true) {
        int mv = 0;
        for (int x = U; x; x &= x - 1) {
            int v = __builtin_ctz(x);
            if (!in_from(v, T)) mv |= (1 << v);
        }
        if (!mv) break;
        U &= ~mv; T |= mv;
    }
    // Main loop
    for (int iter = 0; iter <= n + 2; ++iter) {
        int K2 = acyclic_kernel(T);
        if (K2 < 0) return false;
        // X = {v in T : no in-neighbor in U}
        int X = 0;
        for (int x = T; x; x &= x - 1) {
            int v = __builtin_ctz(x);
            if (!in_from(v, U)) X |= (1 << v);
        }
        // src(D[X])
        int srcX = 0;
        for (int x = X; x; x &= x - 1) {
            int v = __builtin_ctz(x);
            if (!in_from(v, X)) srcX |= (1 << v);
        }
        int P = K2 & srcX;
        if (!P) {
            // Done! K1 = out-kernel of D[U U (X \ K2)]
            int W1 = U | (X & ~K2);
            int K1 = acyclic_kernel(W1);
            if (K1 < 0) return false;
            Q1 = K1; Q2 = K2;
            return true;
        }
        // Move P from T to U, then S = {u in U_new : no in-neighbor in T_new} from U to T
        U |= P; T &= ~P;
        while (true) {
            int mv = 0;
            for (int x = U; x; x &= x - 1) {
                int v = __builtin_ctz(x);
                if (!in_from(v, T)) mv |= (1 << v);
            }
            if (!mv) break;
            U &= ~mv; T |= mv;
        }
    }
    return false;
}

int out1_mask(int S, const vector<int>& adj) {
    int r = S;
    for (int x = S; x; x &= x - 1) r |= adj[__builtin_ctz(x)];
    return r;
}

int out2_mask(int S, const vector<int>& adj) {
    int o1 = out1_mask(S, adj);
    int r = o1;
    for (int x = o1; x; x &= x - 1) r |= adj[__builtin_ctz(x)];
    return r;
}

bool is_indep(int S, const vector<int>& adj) {
    for (int x = S; x; x &= x - 1) {
        if (adj[__builtin_ctz(x)] & S) return false;
    }
    return true;
}

// Find ALL out-kernels (or if none, independent QKs) of D[mask]
void find_ok_or_qk(int mask, const vector<int>& adj, vector<int>& out_kernels, vector<int>& qks) {
    out_kernels.clear(); qks.clear();
    if (!mask) { out_kernels.push_back(0); qks.push_back(0); return; }
    vector<int> verts;
    for (int x = mask; x; x &= x - 1) verts.push_back(__builtin_ctz(x));
    int k = (int)verts.size();
    // Recursive independent set enumeration (k is very small, typically <= 8)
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

// Evaluate a single side (Q_W, M) through:
// 0 = direct, 1 = drop, 2 = conflict-free 1-step Y-bridge, 3 = 1-step Bridge-with-Drop, 4 = iterated Bridge-with-Drop (steps), -1 = fail
int eval_side(int n, const vector<int>& adj, int QW, int& final_Q, int& steps_used) {
    int full = (1 << n) - 1;
    int half = n / 2;
    int M = full & ~out2_mask(QW, adj);
    // Out-kernel of D[M] (M is acyclic in k=3 SF-W)
    int KM = 0, rem = M;
    while (rem) {
        int src = 0;
        for (int x = rem; x; x &= x - 1) {
            int v = __builtin_ctz(x);
            bool has_in = false;
            for (int y = rem; y; y &= y - 1) if ((adj[__builtin_ctz(y)] >> v) & 1) { has_in = true; break; }
            if (!has_in) src |= (1 << v);
        }
        if (!src) return -2; // M not acyclic
        KM |= src;
        int cov = src;
        for (int x = src; x; x &= x - 1) cov |= (adj[__builtin_ctz(x)] & rem);
        rem &= ~cov;
    }
    if (__builtin_popcount(QW) + __builtin_popcount(KM) > half) return -1; // size budget fails

    int B = QW & out1_mask(KM, adj);
    if (!B) {
        final_Q = QW | KM;
        steps_used = 0;
        return 0; // direct
    }
    int Qhat = (QW & ~B) | KM;
    int R = full & ~out2_mask(Qhat, adj);
    if (!R) {
        final_Q = Qhat;
        steps_used = 0;
        return 1; // drop
    }
    // Y = {y in N^+(B) : N^+(y) cap R != 0}
    int NB = out1_mask(B, adj) & ~B;
    int Y = 0;
    for (int x = NB; x; x &= x - 1) {
        int y = __builtin_ctz(x);
        if (adj[y] & R) Y |= (1 << y);
    }
    vector<int> oks, qks;
    find_ok_or_qk(Y, adj, oks, qks);
    const auto& cands = oks.empty() ? qks : oks;

    // Check conflict-free 1-step Y-bridge
    for (int KY : cands) {
        int C = (QW & ~B) & out1_mask(KY, adj);
        if (C == 0) {
            int Q1 = Qhat | KY;
            if (__builtin_popcount(Q1) <= half && is_indep(Q1, adj) && out2_mask(Q1, adj) == full) {
                final_Q = Q1; steps_used = 1; return 2;
            }
        }
    }
    // Check 1-step Bridge-with-Drop (try ALL out-kernels / QKs of Y)
    for (int KY : qks) {
        int C = Qhat & out1_mask(KY, adj);
        int Q1 = (Qhat & ~C) | KY;
        if (__builtin_popcount(Q1) <= half && is_indep(Q1, adj) && out2_mask(Q1, adj) == full) {
            final_Q = Q1; steps_used = 1; return 3;
        }
    }
    // Check Iterated Bridge-with-Drop (BFS over states Qhat -> Q' with |Q'| <= half, depth <= 6)
    set<int> visited;
    queue<pair<int,int>> q; // (Q, depth)
    for (int KY : qks) {
        int C = Qhat & out1_mask(KY, adj);
        int Q1 = (Qhat & ~C) | KY;
        if (is_indep(Q1, adj) && !visited.count(Q1)) {
            visited.insert(Q1);
            q.push({Q1, 1});
        }
    }
    while (!q.empty()) {
        auto [Qcur, d] = q.front(); q.pop();
        if (d >= 6) continue;
        int Rcur = full & ~out2_mask(Qcur, adj);
        if (!Rcur) {
            if (__builtin_popcount(Qcur) <= half) {
                final_Q = Qcur; steps_used = d; return 4;
            }
            continue;
        }
        // Ycur = {y not in Qcur : N^+(y) cap Rcur != 0 and no arc Qcur -> y}
        int outQ = out1_mask(Qcur, adj);
        int Ycur = 0;
        for (int y = 0; y < n; ++y) {
            if ((outQ >> y) & 1) continue;
            if (adj[y] & Rcur) Ycur |= (1 << y);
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
            if (!visited.count(Qnxt) && visited.size() < 200) {
                visited.insert(Qnxt);
                q.push({Qnxt, d + 1});
            }
        }
    }
    return -1;
}

int main() {
    mt19937 rng(20261205);
    long long valid = 0, both_blocked = 0, all3_fail = 0;
    long long closed_1step_bwd = 0, closed_iter_bwd = 0, total_fail = 0;
    int min_all3_n = 99;
    vector<int> min_all3_adj;
    int min_all3_W = 0, min_all3_V1 = 0, min_all3_Q1 = 0, min_all3_Q2 = 0;

    auto t0 = chrono::steady_clock::now();
    for (int trial = 0; trial < 3000000; ++trial) {
        if ((trial & 65535) == 0) {
            double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            if (sec > 15.0) break;
        }
        // Mix n = 8, 9, 10, 11, 12
        int n = (trial % 5 == 0) ? 9 : (8 + (rng() % 5)); // 8..12
        int w_sz = n - (1 + (rng() % 3)); // |V3| in {1, 2, 3}
        if (w_sz < 4) w_sz = 4;
        int v1_sz = 2 + (rng() % (w_sz - 2));
        int Wmask = (1 << w_sz) - 1;
        int V1mask = (1 << v1_sz) - 1;

        vector<int> adj(n, 0);
        // Acyclic inside V1, V2, V3 (using vertex index order)
        int p_in = 25 + (rng() % 45);
        int p_cross = 20 + (rng() % 40);
        for (int u = 0; u < n; ++u) {
            int cu = (u < v1_sz) ? 0 : (u < w_sz ? 1 : 2);
            for (int v = 0; v < n; ++v) {
                if (u == v) continue;
                int cv = (v < v1_sz) ? 0 : (v < w_sz ? 1 : 2);
                if (cu == cv) {
                    if (u < v && (int)(rng() % 100) < p_in) adj[u] |= (1 << v);
                } else {
                    if ((int)(rng() % 100) < p_cross) adj[u] |= (1 << v);
                }
            }
        }
        // Ensure every vertex in V3 has an in-neighbor in W (so M1 cap M2 = empty!)
        bool ok_v3 = true;
        for (int v = w_sz; v < n; ++v) {
            bool has_in_W = false;
            for (int u = 0; u < w_sz; ++u) if ((adj[u] >> v) & 1) { has_in_W = true; break; }
            if (!has_in_W) { ok_v3 = false; break; }
        }
        if (!ok_v3) continue;

        int Q1 = 0, Q2 = 0;
        if (!strong_p_2dicol(n, Wmask, V1mask, adj, Q1, Q2)) continue;
        valid++;

        int fq1 = 0, fq2 = 0, st1 = 0, st2 = 0;
        int r1 = eval_side(n, adj, Q1, fq1, st1);
        int r2 = eval_side(n, adj, Q2, fq2, st2);
        if (r1 == 0 || r2 == 0) continue; // direct wins
        both_blocked++;
        if (r1 == 1 || r2 == 1 || r1 == 2 || r2 == 2) continue; // drop or conflict-free bridge wins
        all3_fail++;
        if (r1 == 3 || r2 == 3) closed_1step_bwd++;
        else if (r1 == 4 || r2 == 4) closed_iter_bwd++;
        else total_fail++;

        if (n < min_all3_n || (n == min_all3_n && min_all3_adj.empty())) {
            min_all3_n = n;
            min_all3_adj = adj;
            min_all3_W = Wmask;
            min_all3_V1 = V1mask;
            min_all3_Q1 = Q1;
            min_all3_Q2 = Q2;
        }
        if (r1 < 0 && r2 < 0 && total_fail <= 3) {
            cout << "TOTAL FAIL! n=" << n << " W=" << Wmask << " V1=" << V1mask << " Q1=" << Q1 << " Q2=" << Q2 << " adj: ";
            for (int x : adj) cout << x << " ";
            cout << "\n";
        }
    }

    cout << "Valid k=3 SF-W: " << valid << "\n";
    cout << "Both-blocked: " << both_blocked << "\n";
    cout << "All-3-fail (Direct+Drop+CF-Bridge fail BOTH sides): " << all3_fail << "\n";
    cout << "  Closed by 1-step Bridge-with-Drop: " << closed_1step_bwd << "\n";
    cout << "  Closed by Iterated Bridge-with-Drop (>=2 steps): " << closed_iter_bwd << "\n";
    cout << "  TOTAL FAIL (even Iterated fails both sides): " << total_fail << "\n";
    if (!min_all3_adj.empty()) {
        cout << "Minimal all-3-fail witness n=" << min_all3_n
             << " W=" << min_all3_W << " V1=" << min_all3_V1
             << " Q1=" << min_all3_Q1 << " Q2=" << min_all3_Q2 << "\nadj: ";
        for (int x : min_all3_adj) cout << x << " ";
        cout << "\n";
    }
    return 0;
}
