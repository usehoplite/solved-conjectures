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

int check_strong_p(const Digraph &D, int &num_qks, int qk_cap = 3000) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    vector<pair<uint32_t, uint32_t>> qks;
    qks.reserve(256);
    uint32_t r2[20];
    for (int i = 0; i < n; i++) r2[i] = reach2(D, 1u << i);

    function<void(uint32_t, uint32_t, uint32_t)> dfs = [&](uint32_t Q, uint32_t banned, uint32_t cov2) {
        if ((int)qks.size() >= qk_cap) return;
        if (cov2 == all) { qks.push_back({Q, closed_out(D, Q)}); return; }
        uint32_t uncov = all & ~cov2;
        int best_u = -1, best_cnt = 100;
        uint32_t x = uncov;
        while (x) {
            int u = __builtin_ctz(x); x &= x - 1;
            int cnt = 0;
            for (int i = 0; i < n; i++)
                if (!(banned & (1u << i)) && (r2[i] & (1u << u))) cnt++;
            if (cnt < best_cnt) { best_cnt = cnt; best_u = u; if (cnt <= 1) break; }
        }
        if (best_cnt == 0) return;
        uint32_t local_ban = banned;
        for (int i = 0; i < n; i++) {
            if (!(local_ban & (1u << i)) && (r2[i] & (1u << best_u))) {
                dfs(Q | (1u << i), local_ban | (1u << i) | D.adj[i], cov2 | r2[i]);
                local_ban |= (1u << i);
                if ((int)qks.size() >= qk_cap) return;
            }
        }
    };
    dfs(0, 0, 0);
    num_qks = (int)qks.size();
    int min_uncov = n;
    for (int i = 0; i < num_qks; i++) {
        uint32_t q1 = qks[i].first, c1 = qks[i].second;
        for (int j = i + 1; j < num_qks; j++) {
            if (q1 & qks[j].first) continue;
            int unc = __builtin_popcount(all & ~(c1 | qks[j].second));
            if (unc < min_uncov) { min_uncov = unc; if (min_uncov == 0) return 0; }
        }
    }
    return min_uncov;
}

Digraph build_from_in(int n, const vector<pair<int,int>> &ins, bool &has_digon) {
    Digraph D; D.n = n;
    memset(D.out, 0, sizeof(D.out));
    memset(D.in_adj, 0, sizeof(D.in_adj));
    memset(D.adj, 0, sizeof(D.adj));
    has_digon = false;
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
    for (int u = 0; u < n; u++)
        if (D.out[u] & D.in_adj[u]) has_digon = true;
    return D;
}

int main() {
    mt19937 rng(20261206);
    for (int n = 7; n <= 16; n++) {
        int checked = 0, min_nq = 1e9;
        int trials = (n <= 12) ? 400 : 150;
        for (int t = 0; t < trials; t++) {
            // Build random oriented Delta^- <= 2 digraph
            vector<pair<int,int>> ins(n, {-1, -1});
            uint32_t out_m[20] = {0};
            bool ok = true;
            for (int v = 0; v < n; v++) {
                vector<int> cand;
                for (int u = 0; u < n; u++)
                    if (u != v && !(out_m[v] & (1u << u))) cand.push_back(u);
                if (cand.empty()) { ok = false; break; }
                shuffle(cand.begin(), cand.end(), rng);
                ins[v].first = cand[0];
                out_m[cand[0]] |= (1u << v);
                if ((int)cand.size() >= 2 && (t % 4 != 0 || rng() % 3 != 0)) {
                    ins[v].second = cand[1];
                    out_m[cand[1]] |= (1u << v);
                }
            }
            if (!ok) continue;
            bool hd = false;
            Digraph D = build_from_in(n, ins, hd);
            if (hd) continue;
            int nq = 0;
            int unc = check_strong_p(D, nq, 3000);
            checked++;
            if (nq < min_nq) min_nq = nq;
            if (unc > 0) {
                cout << "FOUND ORIENTED STRONG P CE at n=" << n << " unc=" << unc << " nq=" << nq << " sc=" << is_sc(D) << "\n";
                for (int v = 0; v < n; v++) cout << "  in[" << v << "]: " << ins[v].first << ", " << ins[v].second << "\n";
                return 0;
            }
            int cur_nq = nq;
            int steps = (n <= 12) ? 60 : 30;
            for (int s = 0; s < steps; s++) {
                int v = rng() % n;
                auto old = ins[v];
                int slot = rng() % 2;
                int other = (slot == 0) ? old.second : old.first;
                // choose nu != v, nu != other, and v -> nu is not an arc
                vector<int> cand;
                for (int u = 0; u < n; u++) {
                    if (u == v || u == other) continue;
                    if (ins[u].first == v || ins[u].second == v) continue;
                    cand.push_back(u);
                }
                if (cand.empty()) continue;
                int nu = cand[rng() % cand.size()];
                if (slot == 0) ins[v].first = nu;
                else ins[v].second = nu;
                Digraph D2 = build_from_in(n, ins, hd);
                if (hd) { ins[v] = old; continue; }
                int nq2 = 0;
                int unc2 = check_strong_p(D2, nq2, 3000);
                checked++;
                if (nq2 < min_nq) min_nq = nq2;
                if (unc2 > 0) {
                    cout << "FOUND ORIENTED STRONG P CE (SA) at n=" << n << " unc=" << unc2 << " nq=" << nq2 << " sc=" << is_sc(D2) << "\n";
                    for (int u = 0; u < n; u++) cout << "  in[" << u << "]: " << ins[u].first << ", " << ins[u].second << "\n";
                    return 0;
                }
                if (nq2 <= cur_nq || (rng() % 12 == 0)) cur_nq = nq2;
                else ins[v] = old;
            }
        }
        cout << "oriented n=" << n << ": checked=" << checked << " min_nq=" << min_nq << endl;
    }
    return 0;
}
