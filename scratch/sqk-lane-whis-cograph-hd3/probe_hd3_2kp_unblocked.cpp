#include <bits/stdc++.h>
using namespace std;

int max_bip_matching(int L, int R, const vector<uint32_t>& adjL) {
    vector<int> matchR(R, -1);
    int res = 0;
    for (int u = 0; u < L; ++u) {
        vector<int> vis(R, 0);
        function<bool(int)> dfs = [&](int x) -> bool {
            uint32_t m = adjL[x];
            while (m) {
                int y = __builtin_ctz(m); m &= m - 1;
                if (vis[y]) continue;
                vis[y] = 1;
                if (matchR[y] < 0 || dfs(matchR[y])) {
                    matchR[y] = x;
                    return true;
                }
            }
            return false;
        };
        if (dfs(u)) res++;
    }
    return res;
}

vector<uint32_t> dist_le_k(int n, const vector<uint32_t>& adjU, int k) {
    vector<uint32_t> d(n, 0);
    for (int i = 0; i < n; ++i) {
        uint32_t cur = (1u << i);
        for (int step = 0; step < k; ++step) {
            uint32_t nxt = cur, tmp = cur;
            while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; nxt |= adjU[u]; }
            cur = nxt;
        }
        d[i] = cur;
    }
    return d;
}

int hd_surplus(int n, const vector<uint32_t>& d_le_k, uint32_t Q) {
    vector<int> qv, rv;
    for (int i = 0; i < n; ++i) {
        if (Q & (1u << i)) qv.push_back(i);
        else rv.push_back(i);
    }
    int L = qv.size(), R = rv.size();
    vector<uint32_t> adjL(L, 0);
    for (int i = 0; i < L; ++i) {
        uint32_t reach = d_le_k[qv[i]];
        for (int j = 0; j < R; ++j) {
            if (reach & (1u << rv[j])) adjL[i] |= (1u << j);
        }
    }
    return max_bip_matching(L, R, adjL) - L;
}

vector<uint32_t> all_qks(int n, const vector<uint32_t>& out, const vector<uint32_t>& adjU, int max_qks = 50000) {
    vector<uint32_t> qks;
    uint32_t all = (1u << n) - 1u;
    function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t Q, uint32_t forbid, uint32_t cov1) {
        if ((int)qks.size() >= max_qks) return;
        if (idx == n) {
            if (Q == 0) return;
            uint32_t cov2 = cov1, tmp = cov1;
            while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; cov2 |= out[u]; }
            if (cov2 == all) qks.push_back(Q);
            return;
        }
        if (!(forbid & (1u << idx))) {
            dfs(idx + 1, Q | (1u << idx), forbid | adjU[idx] | (1u << idx), cov1 | out[idx] | (1u << idx));
        }
        dfs(idx + 1, Q, forbid, cov1);
    };
    dfs(0, 0, 0, 0);
    return qks;
}

bool is_sf(int n, const vector<uint32_t>& in) {
    for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
    return true;
}

bool is_local_in_king_covered(int n, const vector<uint32_t>& out, const vector<uint32_t>& in) {
    for (int v = 0; v < n; ++v) {
        if (in[v] == 0) return false;
        bool ok = false;
        uint32_t inv = in[v], tmp = inv;
        while (tmp) {
            int u = __builtin_ctz(tmp); tmp &= tmp - 1;
            uint32_t cov1 = out[u] | (1u << u);
            uint32_t cov2 = cov1, t2 = cov1;
            while (t2) { int w = __builtin_ctz(t2); t2 &= t2 - 1; cov2 |= out[w]; }
            if ((inv & cov2) == inv) { ok = true; break; }
        }
        if (!ok) return false;
    }
    return true;
}

int main() {
    mt19937_64 rng(2026);

    // SA 1: Attack Hd3_allmin and Hd3_any on 2-KP (4-colorable)
    for (int n : {12, 14, 16, 18}) {
        int hd3_allmin_fails = 0, hd3_any_fails = 0, hd2_allmin_fails = 0, tested = 0;
        int min_allmin_surplus = 999;
        vector<int> col(n);
        for (int i = 0; i < n; ++i) col[i] = i % 4;
        vector<uint32_t> out(n, 0), in(n, 0), adjU(n, 0);
        auto add_arc = [&](int u, int v) {
            out[u] |= (1u << v); in[v] |= (1u << u);
            adjU[u] |= (1u << v); adjU[v] |= (1u << u);
        };
        for (int i = 0; i < n; ++i) add_arc(i, (i + 1) % n);

        int cur_score = 100;
        for (int st = 0; st < 2500; ++st) {
            auto out_bak = out; auto in_bak = in; auto adj_bak = adjU;
            int u = rng() % n, v = rng() % n;
            if (u != v && col[u] != col[v]) {
                if (out[u] & (1u << v)) {
                    if (__builtin_popcount(in[v]) >= 2) {
                        out[u] &= ~(1u << v); in[v] &= ~(1u << u);
                        if (!(out[v] & (1u << u))) { adjU[u] &= ~(1u << v); adjU[v] &= ~(1u << u); }
                    }
                } else {
                    if (__builtin_popcount(adjU[u]) < 5 && __builtin_popcount(adjU[v]) < 5) {
                        add_arc(u, v);
                    }
                }
            }
            if (!is_sf(n, in)) { out = out_bak; in = in_bak; adjU = adj_bak; continue; }
            auto qks = all_qks(n, out, adjU, 2000);
            if (qks.empty() || (int)qks.size() >= 2000) { out = out_bak; in = in_bak; adjU = adj_bak; continue; }
            tested++;
            int min_sz = 999;
            for (uint32_t Q : qks) min_sz = min(min_sz, __builtin_popcount(Q));
            auto d3 = dist_le_k(n, adjU, 3);
            auto d2 = dist_le_k(n, adjU, 2);
            int worst_min_hd3 = 999, worst_min_hd2 = 999, best_any_hd3 = -999;
            uint32_t bad_Q = 0;
            for (uint32_t Q : qks) {
                int s3 = hd_surplus(n, d3, Q);
                best_any_hd3 = max(best_any_hd3, s3);
                if (__builtin_popcount(Q) == min_sz) {
                    if (s3 < worst_min_hd3) { worst_min_hd3 = s3; bad_Q = Q; }
                    worst_min_hd2 = min(worst_min_hd2, hd_surplus(n, d2, Q));
                }
            }
            if (worst_min_hd2 < 0) hd2_allmin_fails++;
            if (worst_min_hd3 < 0) {
                hd3_allmin_fails++;
                cout << "!!! 2-KP Hd3_allmin COUNTEREXAMPLE at n=" << n << " surplus=" << worst_min_hd3 << " !!!\n";
                cout << "Q*=" << bad_Q << " arcs=[";
                bool f = true;
                for (int a = 0; a < n; ++a) for (int b = 0; b < n; ++b) if (out[a] & (1u << b)) {
                    if (!f) cout << ","; f = false; cout << "(" << a << "," << b << ")";
                }
                cout << "]\n";
                break;
            }
            if (best_any_hd3 < 0) hd3_any_fails++;
            min_allmin_surplus = min(min_allmin_surplus, worst_min_hd3);
            int sc = worst_min_hd3 * 10 + worst_min_hd2;
            if (sc <= cur_score || (rng() % 100) < 15) cur_score = sc;
            else { out = out_bak; in = in_bak; adjU = adj_bak; }
        }
        cout << "[2-KP 4-col SA n=" << n << "] tested=" << tested << " hd2_allmin_fails=" << hd2_allmin_fails
             << " hd3_allmin_fails=" << hd3_allmin_fails << " hd3_any_fails=" << hd3_any_fails
             << " min_hd3_surplus=" << min_allmin_surplus << "\n";
    }

    // SA 2: Attack Hd3_allmin and Hd3_any on Local-In-King-Covered (Unblocked) digraphs n=12..16
    for (int n : {12, 14, 16}) {
        int hd3_allmin_fails = 0, hd3_any_fails = 0, hd2_allmin_fails = 0, tested = 0;
        vector<uint32_t> out(n, 0), in(n, 0), adjU(n, 0);
        auto add_arc = [&](int u, int v) {
            out[u] |= (1u << v); in[v] |= (1u << u);
            adjU[u] |= (1u << v); adjU[v] |= (1u << u);
        };
        for (int i = 0; i < n; ++i) add_arc(i, (i + 1) % n);
        int cur_score = 100;
        for (int st = 0; st < 2000; ++st) {
            auto out_bak = out; auto in_bak = in; auto adj_bak = adjU;
            int u = rng() % n, v = rng() % n;
            if (u != v) {
                if (out[u] & (1u << v)) {
                    if (__builtin_popcount(in[v]) >= 2) {
                        out[u] &= ~(1u << v); in[v] &= ~(1u << u);
                        if (!(out[v] & (1u << u))) { adjU[u] &= ~(1u << v); adjU[v] &= ~(1u << u); }
                    }
                } else if (__builtin_popcount(adjU[u]) < 5 && __builtin_popcount(adjU[v]) < 5) {
                    add_arc(u, v);
                }
            }
            if (!is_local_in_king_covered(n, out, in)) { out = out_bak; in = in_bak; adjU = adj_bak; continue; }
            auto qks = all_qks(n, out, adjU, 2000);
            if (qks.empty() || (int)qks.size() >= 2000) { out = out_bak; in = in_bak; adjU = adj_bak; continue; }
            tested++;
            int min_sz = 999;
            for (uint32_t Q : qks) min_sz = min(min_sz, __builtin_popcount(Q));
            auto d3 = dist_le_k(n, adjU, 3);
            auto d2 = dist_le_k(n, adjU, 2);
            int worst_min_hd3 = 999, worst_min_hd2 = 999, best_any_hd3 = -999;
            for (uint32_t Q : qks) {
                int s3 = hd_surplus(n, d3, Q);
                best_any_hd3 = max(best_any_hd3, s3);
                if (__builtin_popcount(Q) == min_sz) {
                    worst_min_hd3 = min(worst_min_hd3, s3);
                    worst_min_hd2 = min(worst_min_hd2, hd_surplus(n, d2, Q));
                }
            }
            if (worst_min_hd2 < 0) hd2_allmin_fails++;
            if (worst_min_hd3 < 0) {
                hd3_allmin_fails++;
                cout << "!!! LIK/Unblocked Hd3_allmin COUNTEREXAMPLE at n=" << n << " surplus=" << worst_min_hd3 << " !!!\n";
                break;
            }
            if (best_any_hd3 < 0) hd3_any_fails++;
            int sc = worst_min_hd3 * 10 + worst_min_hd2;
            if (sc <= cur_score || (rng() % 100) < 15) cur_score = sc;
            else { out = out_bak; in = in_bak; adjU = adj_bak; }
        }
        cout << "[LIK/Unblocked SA n=" << n << "] tested=" << tested << " hd2_allmin_fails=" << hd2_allmin_fails
             << " hd3_allmin_fails=" << hd3_allmin_fails << " hd3_any_fails=" << hd3_any_fails << "\n";
    }
    return 0;
}
