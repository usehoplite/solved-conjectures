#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint16_t out[16];
    uint16_t in[16];
};

inline bool is_sc(const Digraph& D) {
    int n = D.n;
    uint16_t all = (1u << n) - 1;
    uint16_t vis = 1, q = 1;
    while (q) {
        int u = __builtin_ctz(q);
        q &= q - 1;
        uint16_t nxt = D.out[u] & ~vis;
        vis |= nxt;
        q |= nxt;
    }
    if (vis != all) return false;
    vis = 1; q = 1;
    while (q) {
        int u = __builtin_ctz(q);
        q &= q - 1;
        uint16_t nxt = D.in[u] & ~vis;
        vis |= nxt;
        q |= nxt;
    }
    return vis == all;
}

inline bool alpha_le_2(const Digraph& D) {
    int n = D.n;
    uint16_t adj[16];
    for (int i = 0; i < n; i++) adj[i] = D.out[i] | D.in[i] | (1u << i);
    uint16_t all = (1u << n) - 1;
    for (int i = 0; i < n; i++) {
        uint16_t non_i = all & ~adj[i];
        while (non_i) {
            int j = __builtin_ctz(non_i);
            non_i &= non_i - 1;
            if (j <= i) continue;
            if (non_i & ~adj[j]) return false;
        }
    }
    return true;
}

void get_qks(const Digraph& D, vector<pair<uint16_t, uint16_t>>& qks) {
    qks.clear();
    int n = D.n;
    uint16_t all = (1u << n) - 1;
    uint16_t adj[16];
    for (int i = 0; i < n; i++) adj[i] = D.out[i] | D.in[i] | (1u << i);
    auto dfs = [&](auto&& self, uint16_t mask, uint16_t cand, uint16_t n1) -> void {
        if (mask) {
            uint16_t r1 = mask | n1;
            uint16_t r2 = r1;
            uint16_t tmp = n1;
            while (tmp) {
                int u = __builtin_ctz(tmp);
                tmp &= tmp - 1;
                r2 |= D.out[u];
            }
            if (r2 == all) qks.push_back({mask, r1});
        }
        uint16_t c = cand;
        while (c) {
            int v = __builtin_ctz(c);
            c &= c - 1;
            self(self, mask | (1u << v), c & ~adj[v], n1 | D.out[v]);
        }
    };
    dfs(dfs, 0, all, 0);
}

int count_sp_pairs(int n, const vector<pair<uint16_t, uint16_t>>& qks) {
    uint16_t all = (1u << n) - 1;
    int m = (int)qks.size();
    int cnt = 0;
    for (int i = 0; i < m; i++) {
        for (int j = i + 1; j < m; j++) {
            if ((qks[i].first & qks[j].first) == 0 && (qks[i].second | qks[j].second) == all) {
                cnt++;
            }
        }
    }
    return cnt;
}

double solve_tau(int n, const vector<pair<uint16_t, uint16_t>>& qks) {
    int m = (int)qks.size();
    if (m == 0) return 0.0;
    uint16_t all = (1u << n) - 1;
    uint16_t union_r1 = 0, union_notq = 0;
    for (auto& q : qks) {
        union_r1 |= q.second;
        union_notq |= (all & ~q.first);
    }
    if (union_r1 != all || union_notq != all) return 0.0;

    int V = 2 * n;
    vector<int> active;
    vector<uint8_t> in_active(m, 0);
    for (int i = 0; i < min(m, 3 * n); i++) {
        active.push_back(i);
        in_active[i] = 1;
    }
    vector<double> z(V, 0.0);
    double obj = 0.0;
    for (int iter = 0; iter < 50; iter++) {
        int R = (int)active.size();
        vector<vector<double>> T(R + 1, vector<double>(V + 1, 0.0));
        vector<int> B(R), NB(V);
        for (int i = 0; i < R; i++) {
            B[i] = V + i;
            auto [qmask, r1] = qks[active[i]];
            uint16_t notq = all & ~qmask;
            for (int v = 0; v < n; v++) {
                T[i][v] = (r1 >> v) & 1;
                T[i][n + v] = (notq >> v) & 1;
            }
            T[i][V] = 1.0;
        }
        for (int j = 0; j < V; j++) { NB[j] = j; T[R][j] = -1.0; }
        for (int piv = 0; piv < 2000; piv++) {
            int col = -1;
            double best_c = -1e-9;
            for (int j = 0; j < V; j++) if (T[R][j] < best_c) { best_c = T[R][j]; col = j; }
            if (col == -1) break;
            int row = -1;
            double best_ratio = 1e100;
            for (int i = 0; i < R; i++) {
                if (T[i][col] > 1e-9) {
                    double ratio = T[i][V] / T[i][col];
                    if (ratio < best_ratio - 1e-12 || (fabs(ratio - best_ratio) <= 1e-12 && B[i] < B[row])) {
                        best_ratio = ratio; row = i;
                    }
                }
            }
            if (row == -1) { obj = 1e9; break; }
            double inv = 1.0 / T[row][col];
            for (int j = 0; j <= V; j++) if (j != col) T[row][j] *= inv;
            T[row][col] = inv;
            for (int i = 0; i <= R; i++) {
                if (i == row) continue;
                double f = T[i][col];
                if (fabs(f) < 1e-14) continue;
                T[i][col] = -f * inv;
                for (int j = 0; j <= V; j++) if (j != col) T[i][j] -= f * T[row][j];
            }
            swap(B[row], NB[col]);
        }
        obj = T[R][V];
        fill(z.begin(), z.end(), 0.0);
        for (int i = 0; i < R; i++) if (B[i] < V) z[B[i]] = max(0.0, T[i][V]);
        int worst_q = -1;
        double worst_val = 1.0 + 1e-7;
        for (int q = 0; q < m; q++) {
            if (in_active[q]) continue;
            auto [qmask, r1] = qks[q];
            uint16_t notq = all & ~qmask;
            double val = 0.0;
            for (int v = 0; v < n; v++) {
                if ((r1 >> v) & 1) val += z[v];
                if ((notq >> v) & 1) val += z[n + v];
            }
            if (val > worst_val) { worst_val = val; worst_q = q; }
        }
        if (worst_q == -1) break;
        active.push_back(worst_q);
        in_active[worst_q] = 1;
    }
    return (obj > 1e-9) ? (1.0 / obj) : 0.0;
}

mt19937_64 rng(998244353ULL);

Digraph random_tournament(int n) {
    Digraph D;
    D.n = n;
    memset(D.out, 0, sizeof(D.out));
    memset(D.in, 0, sizeof(D.in));
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            if (rng() & 1) { D.out[i] |= (1u << j); D.in[j] |= (1u << i); }
            else { D.out[j] |= (1u << i); D.in[i] |= (1u << j); }
        }
    }
    return D;
}

void search_non_sp(string name, int n, bool allow_digons, bool need_alpha2, double sec_budget) {
    auto t0 = chrono::steady_clock::now();
    vector<pair<uint16_t, uint16_t>> qks;
    long long evals = 0, non_sp = 0, ce = 0;
    double best_non_sp_tau = 1.0;
    Digraph best_D;
    bool have_best = false;

    while (chrono::duration<double>(chrono::steady_clock::now() - t0).count() < sec_budget) {
        Digraph D = random_tournament(n);
        if (!is_sc(D)) continue;
        get_qks(D, qks);
        int cur_sp = count_sp_pairs(n, qks);
        double cur_tau = (cur_sp == 0) ? solve_tau(n, qks) : 0.6;
        double cur_cost = cur_sp * 0.05 + cur_tau;
        evals++;
        if (cur_sp == 0) {
            non_sp++;
            if (cur_tau < best_non_sp_tau) { best_non_sp_tau = cur_tau; best_D = D; have_best = true; }
            if (cur_tau < 0.5 - 1e-6) ce++;
        }

        for (int step = 0; step < 250; step++) {
            Digraph D2 = D;
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            if (!allow_digons) {
                int a = rng() % 3;
                if (a == 0) {
                    D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
                    D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
                } else if (a == 1) {
                    D2.out[u] |= (1u << v); D2.in[v] |= (1u << u);
                    D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
                } else {
                    D2.out[v] |= (1u << u); D2.in[u] |= (1u << v);
                    D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
                }
            } else {
                D2.out[u] ^= (1u << v);
                D2.in[v] ^= (1u << u);
            }
            if (!is_sc(D2)) continue;
            if (need_alpha2 && !alpha_le_2(D2)) continue;
            get_qks(D2, qks);
            if (qks.empty() || qks.size() > 600) continue;
            int nxt_sp = count_sp_pairs(n, qks);
            double nxt_tau = (nxt_sp == 0) ? solve_tau(n, qks) : 0.6;
            double nxt_cost = nxt_sp * 0.05 + nxt_tau;
            evals++;
            if (nxt_sp == 0) {
                non_sp++;
                if (nxt_tau < best_non_sp_tau) { best_non_sp_tau = nxt_tau; best_D = D2; have_best = true; }
                if (nxt_tau < 0.5 - 1e-6) ce++;
            }
            double temp = 0.05 * (1.0 - step / 250.0) + 0.005;
            if (nxt_cost <= cur_cost + 1e-9 || uniform_real_distribution<double>(0, 1)(rng) < exp((cur_cost - nxt_cost) / temp)) {
                D = D2; cur_cost = nxt_cost;
            }
        }
    }
    cout << fixed << setprecision(6)
         << "[" << name << "] n=" << n
         << " evals=" << evals
         << " non_SP=" << non_sp
         << " best_nonSP_tau=" << (have_best ? best_non_sp_tau : -1.0)
         << " CE(<0.5)=" << ce << "\n";
    if (have_best) {
        cout << "  best_nonSP adj: ";
        for (int i = 0; i < n; i++) cout << best_D.out[i] << (i + 1 == n ? "\n" : ",");
    }
}

int main() {
    search_non_sp("nonSP-n6-dig",    6, true,  false, 2.0);
    search_non_sp("nonSP-n7-ori",    7, false, false, 2.0);
    search_non_sp("nonSP-n8-ori",    8, false, false, 2.5);
    search_non_sp("nonSP-n9-ori",    9, false, false, 2.5);
    search_non_sp("nonSP-a2-n8",     8, false, true,  2.5);
    search_non_sp("nonSP-a2-n9",     9, false, true,  2.5);
    search_non_sp("nonSP-a2-n10",   10, false, true,  2.5);
    search_non_sp("nonSP-a2-dig-n9", 9, true,  true,  2.0);
    return 0;
}
