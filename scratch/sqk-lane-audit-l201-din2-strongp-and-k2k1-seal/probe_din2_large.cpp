#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[20];
    uint32_t in_adj[20];
    uint32_t adj[20];
};

bool is_sc(const Digraph &D) {
    uint32_t all = (1u << D.n) - 1;
    uint32_t vis = 1, q = 1;
    while (q) {
        int u = __builtin_ctz(q); q &= q - 1;
        uint32_t nxt = D.out[u] & ~vis; vis |= nxt; q |= nxt;
    }
    if (vis != all) return false;
    vis = 1; q = 1;
    while (q) {
        int u = __builtin_ctz(q); q &= q - 1;
        uint32_t nxt = D.in_adj[u] & ~vis; vis |= nxt; q |= nxt;
    }
    return vis == all;
}

inline uint32_t closed_out(const Digraph &D, uint32_t S) {
    uint32_t res = S, x = S;
    while (x) { int u = __builtin_ctz(x); x &= x - 1; res |= D.out[u]; }
    return res;
}

inline uint32_t reach2(const Digraph &D, uint32_t S) {
    return closed_out(D, closed_out(D, S));
}

// Exact Strong P checker: enumerates ALL QKs (not just minimal ones!)
// Returns 0 if Strong P holds, >0 if NO Strong P pair exists (not capped), -1 if capped without Strong P.
int check_strong_p(const Digraph &D, int &num_qks, int &num_sp_pairs, int qk_cap = 30000) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    vector<pair<uint32_t, uint32_t>> qks;
    qks.reserve(512);
    uint32_t r2[20];
    for (int i = 0; i < n; i++) r2[i] = reach2(D, 1u << i);
    uint32_t suf_r2[21];
    suf_r2[n] = 0;
    for (int i = n - 1; i >= 0; i--) suf_r2[i] = suf_r2[i + 1] | r2[i];
    bool capped = false;

    function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t Q, uint32_t banned, uint32_t cov2) {
        if (capped) return;
        if ((cov2 | suf_r2[idx]) != all) return;
        if (idx == n) {
            if (cov2 == all) {
                qks.push_back({Q, closed_out(D, Q)});
                if ((int)qks.size() >= qk_cap) capped = true;
            }
            return;
        }
        if (!(banned & (1u << idx))) {
            dfs(idx + 1, Q | (1u << idx), banned | D.adj[idx], cov2 | r2[idx]);
        }
        dfs(idx + 1, Q, banned, cov2);
    };

    dfs(0, 0, 0, 0);
    num_qks = (int)qks.size();
    num_sp_pairs = 0;
    int min_uncov = n;
    for (int i = 0; i < num_qks; i++) {
        uint32_t q1 = qks[i].first, c1 = qks[i].second;
        for (int j = i + 1; j < num_qks; j++) {
            if (q1 & qks[j].first) continue;
            int unc = __builtin_popcount(all & ~(c1 | qks[j].second));
            if (unc == 0) num_sp_pairs++;
            if (unc < min_uncov) min_uncov = unc;
        }
    }
    if (min_uncov == 0) return 0;
    return capped ? -1 : min_uncov;
}

Digraph build_from_in(int n, const vector<pair<int,int>> &ins) {
    Digraph D; D.n = n;
    memset(D.out, 0, sizeof(D.out));
    memset(D.in_adj, 0, sizeof(D.in_adj));
    memset(D.adj, 0, sizeof(D.adj));
    for (int v = 0; v < n; v++) {
        int us[2] = {ins[v].first, ins[v].second};
        for (int u : us) {
            if (u >= 0 && u != v) {
                D.in_adj[v] |= (1u << u);
                D.out[u] |= (1u << v);
                D.adj[u] |= (1u << v);
                D.adj[v] |= (1u << u);
            }
        }
    }
    return D;
}

int main() {
    mt19937 rng(20261205);
    // Sanity check on D7
    {
        vector<pair<int,int>> test7 = {{6,1},{3,6},{1,5},{1,6},{3,2},{4,0},{1,5}};
        int nq=0, nsp=0;
        int unc = check_strong_p(build_from_in(7, test7), nq, nsp);
        cout << "Sanity check test7: unc=" << unc << " nq=" << nq << " nsp=" << nsp << endl;
    }

    int total_checked = 0, total_ce = 0, total_capped = 0;
    for (int n = 7; n <= 15; n++) {
        int checked = 0, min_sp = 1e9, capped_cnt = 0;
        int trials = (n <= 10) ? 200 : (n <= 12 ? 80 : (n <= 14 ? 30 : 12));
        for (int t = 0; t < trials; t++) {
            vector<pair<int,int>> ins(n);
            if (t < 15) {
                int shift = 2 + (t % max(1, n - 2));
                for (int v = 0; v < n; v++) {
                    int u1 = (v + n - 1) % n;
                    int u2 = (v + n - shift) % n;
                    if (u2 == v || u2 == u1) u2 = (v + 1) % n;
                    ins[v] = {u1, u2};
                }
            } else if (t < 30) {
                // C3-dense
                for (int v = 0; v < n; v++) {
                    int b = (v / 3) * 3;
                    int u1 = (b + 2 < n) ? (b + (v - b + 2) % 3) : (v + n - 1) % n;
                    int u2 = rng() % n;
                    while (u2 == v || u2 == u1) u2 = rng() % n;
                    ins[v] = {u1, u2};
                }
            } else {
                for (int v = 0; v < n; v++) {
                    int u1 = rng() % n;
                    while (u1 == v) u1 = rng() % n;
                    int u2 = rng() % n;
                    while (u2 == v || u2 == u1) u2 = rng() % n;
                    ins[v] = {u1, u2};
                }
            }

            Digraph D = build_from_in(n, ins);
            int nq = 0, nsp = 0;
            int unc = check_strong_p(D, nq, nsp);
            checked++;
            if (unc == -1) capped_cnt++;
            if (unc == 0 && nsp < min_sp) min_sp = nsp;
            if (unc > 0) {
                total_ce++;
                cout << "FOUND TRUE STRONG P CE at n=" << n << " unc=" << unc << " nq=" << nq << " sc=" << is_sc(D) << "\n";
                for (int v = 0; v < n; v++) cout << "  in[" << v << "]: " << ins[v].first << ", " << ins[v].second << "\n";
                return 0;
            }

            int cur_nsp = (unc == 0) ? nsp : 1e8;
            int sa_steps = (n <= 10) ? 60 : (n <= 12 ? 30 : 12);
            for (int s = 0; s < sa_steps; s++) {
                int v = rng() % n;
                auto old = ins[v];
                int slot = rng() % 2;
                int nu = rng() % n;
                while (nu == v || nu == (slot == 0 ? old.second : old.first)) nu = rng() % n;
                if (slot == 0) ins[v].first = nu;
                else ins[v].second = nu;

                Digraph D2 = build_from_in(n, ins);
                int nq2 = 0, nsp2 = 0;
                int unc2 = check_strong_p(D2, nq2, nsp2);
                checked++;
                if (unc2 == -1) capped_cnt++;
                if (unc2 == 0 && nsp2 < min_sp) min_sp = nsp2;
                if (unc2 > 0) {
                    total_ce++;
                    cout << "FOUND TRUE STRONG P CE (SA) at n=" << n << " unc=" << unc2 << " nq=" << nq2 << " sc=" << is_sc(D2) << "\n";
                    for (int u = 0; u < n; u++) cout << "  in[" << u << "]: " << ins[u].first << ", " << ins[u].second << "\n";
                    return 0;
                }
                if (unc2 == 0 && (nsp2 <= cur_nsp || (rng() % 15 == 0))) {
                    cur_nsp = nsp2;
                } else {
                    ins[v] = old;
                }
            }
        }
        total_checked += checked;
        total_capped += capped_cnt;
        cout << "n=" << n << ": checked=" << checked << " min_sp_pairs=" << min_sp << " capped=" << capped_cnt << " CEs=0" << endl;
    }
    cout << "TOTAL checked=" << total_checked << " capped=" << total_capped << " CEs=" << total_ce << endl;
    return 0;
}
