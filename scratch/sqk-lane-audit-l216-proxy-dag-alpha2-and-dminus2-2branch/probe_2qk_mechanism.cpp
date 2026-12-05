#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
};

bool is_sc(const Digraph& D) {
    int n = D.n;
    auto bfs = [&](const vector<uint32_t>& adj) {
        uint32_t vis = 1;
        queue<int> q; q.push(0);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            uint32_t m = adj[u] & ~vis;
            while (m) {
                int v = __builtin_ctz(m); m &= m - 1;
                vis |= (1u << v); q.push(v);
            }
        }
        return vis == ((1u << n) - 1);
    };
    return bfs(D.out) && bfs(D.in);
}

bool is_dag_mask(const Digraph& D, uint32_t mask) {
    uint32_t V = mask;
    while (V) {
        uint32_t rm = 0, tmp = V;
        while (tmp) {
            int v = __builtin_ctz(tmp); tmp &= tmp - 1;
            if ((D.in[v] & V) == 0) rm |= (1u << v);
        }
        if (!rm) return false;
        V &= ~rm;
    }
    return true;
}

vector<pair<uint32_t, uint32_t>> all_qks(const Digraph& D) {
    int n = D.n;
    uint32_t full = (1u << n) - 1;
    vector<pair<uint32_t, uint32_t>> qks;
    function<void(int, uint32_t, uint32_t)> dfs = [&](int start, uint32_t Q, uint32_t cov) {
        if (Q) {
            uint32_t r2 = cov, t = cov;
            while (t) { int u = __builtin_ctz(t); t &= t - 1; r2 |= D.out[u]; }
            if (r2 == full) qks.push_back({Q, cov});
        }
        for (int u = start; u < n; u++) {
            if ((D.out[u] & Q) || (D.in[u] & Q)) continue;
            dfs(u + 1, Q | (1u << u), cov | (1u << u) | D.out[u]);
        }
    };
    dfs(0, 0, 0);
    return qks;
}

Digraph gen_random_din2(int n, bool oriented, bool req_sc, mt19937& rng) {
    while (true) {
        Digraph D; D.n = n; D.out.assign(n, 0); D.in.assign(n, 0);
        bool ok = true;
        for (int v = 0; v < n; v++) {
            vector<int> cand;
            for (int u = 0; u < n; u++) {
                if (u == v) continue;
                if (oriented && ((D.out[v] >> u) & 1)) continue;
                cand.push_back(u);
            }
            int deg = (rng() % 4 == 0 ? 1 : 2);
            if ((int)cand.size() < deg) { ok = false; break; }
            shuffle(cand.begin(), cand.end(), rng);
            for (int k = 0; k < deg; k++) {
                int u = cand[k];
                D.in[v] |= (1u << u);
                D.out[u] |= (1u << v);
            }
        }
        if (ok && (!req_sc || is_sc(D))) return D;
    }
}

int main() {
    mt19937 rng(777);
    for (int req_sc : {1, 0}) {
        for (int n : {7, 9, 11}) {
            int trials = 300;
            int has_2qk = 0, every_qk_has_partner = 0, has_dag_2qk = 0, has_any_dag_qk = 0;
            int qk_tot = 0, qk_with_partner = 0, qk_dag_tot = 0, qk_dag_with_partner = 0;
            for (int t = 0; t < trials; t++) {
                Digraph D = gen_random_din2(n, true, req_sc, rng);
                auto qks = all_qks(D);
                uint32_t full = (1u << n) - 1;
                bool g_has_2qk = false, g_all_have = true, g_has_dag_2qk = false, g_has_dag = false;
                vector<bool> dag(qks.size());
                for (size_t i = 0; i < qks.size(); i++) {
                    dag[i] = is_dag_mask(D, full & ~qks[i].second);
                    if (dag[i]) g_has_dag = true;
                }
                for (size_t i = 0; i < qks.size(); i++) {
                    qk_tot++;
                    if (dag[i]) qk_dag_tot++;
                    bool partner = false;
                    for (size_t j = 0; j < qks.size(); j++) {
                        if (i == j) continue;
                        if ((qks[i].first & qks[j].first) == 0 && (qks[i].second | qks[j].second) == full) {
                            partner = true;
                            g_has_2qk = true;
                            if (dag[i] && dag[j]) g_has_dag_2qk = true;
                        }
                    }
                    if (partner) {
                        qk_with_partner++;
                        if (dag[i]) qk_dag_with_partner++;
                    } else {
                        g_all_have = false;
                    }
                }
                if (g_has_2qk) has_2qk++;
                if (g_all_have) every_qk_has_partner++;
                if (g_has_dag_2qk) has_dag_2qk++;
                if (g_has_dag) has_any_dag_qk++;
            }
            cout << "sc=" << req_sc << " n=" << n << " (" << trials << "): "
                 << "has_2qk=" << has_2qk
                 << " | dag_2qk=" << has_dag_2qk
                 << " | all_qk_partner=" << every_qk_has_partner
                 << " | qk_partner=" << qk_with_partner << "/" << qk_tot
                 << " | dag_qk_partner=" << qk_dag_with_partner << "/" << qk_dag_tot << "\n";
        }
    }
    return 0;
}
