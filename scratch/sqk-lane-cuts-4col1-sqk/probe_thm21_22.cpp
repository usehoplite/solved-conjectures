#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in, adj;
    Digraph(int n=0) : n(n), out(n,0), in(n,0), adj(n,0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
        adj[u] |= (1u << v);
        adj[v] |= (1u << u);
    }
    bool is_source_free_sub(uint32_t sub) const {
        uint32_t m = sub;
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            if ((in[v] & sub) == 0) return false;
        }
        return true;
    }
    uint32_t nplus_closed(uint32_t S) const {
        uint32_t res = S;
        uint32_t m = S;
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            res |= out[v];
        }
        return res;
    }
};

int main() {
    mt19937 rng(2026);

    cout << "=== BENCHMARK 1: Theorem 2.1 (2-KP + 1v: D - N^+[r] source-free) ===\n";
    for (double p : {0.25, 0.40, 0.55, 0.70}) {
        int sf = 0, y_sf = 0;
        for (int trial = 0; trial < 2000; trial++) {
            int n = 15;
            vector<int> col(n, -1);
            for (int i = 1; i < n; i++) col[i] = (i - 1) % 4;
            Digraph D(n);
            for (int i = 0; i < n; i++)
                for (int j = 0; j < n; j++) {
                    if (i == j) continue;
                    if (i > 0 && j > 0 && col[i] == col[j]) continue;
                    if ((rng() % 1000) < p * 1000) D.add_arc(i, j);
                }
            uint32_t full = (1u << n) - 1u;
            if (!D.is_source_free_sub(full)) continue;
            sf++;
            uint32_t Yp = full & ~D.nplus_closed(1u);
            if (D.is_source_free_sub(Yp)) y_sf++;
        }
        cout << "  p=" << p << " (n=15, 4-col+1v): sf=" << sf << ", D-N^+[r] sf=" << y_sf
             << " (" << (100.0 * y_sf / max(1, sf)) << "%)\n";
    }

    cout << "\n=== BENCHMARK 2: Theorem 2.2 (5-col: D - N^+[C_i] source-free) ===\n";
    for (double p : {0.30, 0.45, 0.60, 0.75}) {
        int sf = 0, all5_sf = 0, any_exp_sf = 0;
        for (int trial = 0; trial < 2000; trial++) {
            int n = 15;
            vector<int> col(n);
            for (int i = 0; i < n; i++) col[i] = i % 5;
            Digraph D(n);
            for (int i = 0; i < n; i++)
                for (int j = 0; j < n; j++)
                    if (col[i] != col[j] && (rng() % 1000) < p * 1000) D.add_arc(i, j);
            uint32_t full = (1u << n) - 1u;
            if (!D.is_source_free_sub(full)) continue;
            sf++;
            uint32_t C[5] = {0,0,0,0,0};
            for (int i = 0; i < n; i++) C[col[i]] |= (1u << i);
            bool all_ok = true, exp_ok = false;
            for (int c = 0; c < 5; c++) {
                uint32_t npl = D.nplus_closed(C[c]);
                uint32_t Yp = full & ~npl;
                bool ysf = D.is_source_free_sub(Yp);
                if (!ysf) all_ok = false;
                if (ysf && __builtin_popcount(npl ^ C[c]) >= __builtin_popcount(C[c])) exp_ok = true;
            }
            if (all_ok) all5_sf++;
            if (exp_ok) any_exp_sf++;
        }
        cout << "  p=" << p << " (n=15, 5-col): sf=" << sf
             << ", ALL 5 sf (Full FSQK<=1/2)=" << all5_sf << " (" << (100.0 * all5_sf / max(1, sf)) << "%)"
             << ", SOME exp sf (Int SQK)=" << any_exp_sf << " (" << (100.0 * any_exp_sf / max(1, sf)) << "%)\n";
    }

    cout << "\n=== BENCHMARK 3: Complete 5-partite (K_{3,3,3,3,3}, ori & digons) ===\n";
    {
        int sf = 0, all5_sf = 0, any_exp_sf = 0;
        for (int trial = 0; trial < 2000; trial++) {
            int n = 15;
            vector<int> col(n);
            for (int i = 0; i < n; i++) col[i] = i % 5;
            Digraph D(n);
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++)
                    if (col[i] != col[j]) {
                        if (rng() & 1) D.add_arc(i, j);
                        else D.add_arc(j, i);
                    }
            uint32_t full = (1u << n) - 1u;
            if (!D.is_source_free_sub(full)) continue;
            sf++;
            uint32_t C[5] = {0,0,0,0,0};
            for (int i = 0; i < n; i++) C[col[i]] |= (1u << i);
            bool all_ok = true, exp_ok = false;
            for (int c = 0; c < 5; c++) {
                uint32_t npl = D.nplus_closed(C[c]);
                uint32_t Yp = full & ~npl;
                bool ysf = D.is_source_free_sub(Yp);
                if (!ysf) all_ok = false;
                if (ysf && __builtin_popcount(npl ^ C[c]) >= __builtin_popcount(C[c])) exp_ok = true;
            }
            if (all_ok) all5_sf++;
            if (exp_ok) any_exp_sf++;
        }
        cout << "  K_{3^5} oriented: sf=" << sf
             << ", ALL 5 sf=" << all5_sf << " (" << (100.0 * all5_sf / max(1, sf)) << "%)"
             << ", SOME exp sf=" << any_exp_sf << " (" << (100.0 * any_exp_sf / max(1, sf)) << "%)\n";
    }
    return 0;
}
