#include <bits/stdc++.h>
using namespace std;

using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    bool is_sf() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    bool is_sink_free() const {
        for (int i = 0; i < n; i++) if (out[i] == 0) return false;
        return true;
    }
    bool is_sc() const {
        if (n == 0) return true;
        u64 vis = 1;
        queue<int> q; q.push(0);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            u64 nxt = out[u] & ~vis;
            while (nxt) {
                int v = __builtin_ctzll(nxt);
                nxt &= nxt - 1;
                vis |= (1ULL << v);
                q.push(v);
            }
        }
        if (__builtin_popcountll(vis) != n) return false;
        vis = 1;
        q.push(0);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            u64 nxt = in[u] & ~vis;
            while (nxt) {
                int v = __builtin_ctzll(nxt);
                nxt &= nxt - 1;
                vis |= (1ULL << v);
                q.push(v);
            }
        }
        return __builtin_popcountll(vis) == n;
    }
};

vector<u64> all_qks(const Digraph& D) {
    int n = D.n;
    u64 all = (1ULL << n) - 1;
    vector<u64> qks;
    function<void(int, u64, u64)> dfs = [&](int idx, u64 cur, u64 blocked) {
        if (idx == n) {
            u64 n1 = cur;
            u64 tmp = cur;
            while (tmp) {
                int v = __builtin_ctzll(tmp);
                tmp &= tmp - 1;
                n1 |= D.out[v];
            }
            u64 n2 = n1;
            tmp = n1 & ~cur;
            while (tmp) {
                int v = __builtin_ctzll(tmp);
                tmp &= tmp - 1;
                n2 |= D.out[v];
            }
            if (n2 == all) qks.push_back(cur);
            return;
        }
        dfs(idx + 1, cur, blocked);
        if (!((blocked >> idx) & 1)) {
            dfs(idx + 1, cur | (1ULL << idx), blocked | D.out[idx] | D.in[idx] | (1ULL << idx));
        }
    };
    dfs(0, 0, 0);
    return qks;
}

bool has_d2(const vector<u64>& qks) {
    int m = qks.size();
    for (int i = 0; i < m; i++)
        for (int j = i + 1; j < m; j++)
            if ((qks[i] & qks[j]) == 0) return true;
    return false;
}

bool has_d2_fast(const Digraph& D) {
    auto qks = all_qks(D);
    return has_d2(qks);
}

bool has_out_kernel(const Digraph& D, u64 mask) {
    if (mask == 0) return true;
    vector<int> vs;
    for (u64 m = mask; m; m &= m - 1) vs.push_back(__builtin_ctzll(m));
    int k = vs.size();
    function<bool(int, u64, u64, u64)> dfs = [&](int idx, u64 cur, u64 blocked, u64 cov) -> bool {
        if (cov == mask) return true;
        if (idx == k) return false;
        int v = vs[idx];
        if (!((blocked >> v) & 1)) {
            if (dfs(idx + 1, cur | (1ULL << v), blocked | D.out[v] | D.in[v] | (1ULL << v), cov | (1ULL << v) | (D.out[v] & mask)))
                return true;
        }
        return dfs(idx + 1, cur, blocked, cov);
    };
    return dfs(0, 0, 0, 0);
}

bool is_okp(const Digraph& D, u64 mask) {
    for (u64 sub = mask; sub; sub = (sub - 1) & mask) {
        if (__builtin_popcountll(sub) < 3) continue;
        bool sf = true;
        for (u64 m = sub; m; m &= m - 1) {
            int v = __builtin_ctzll(m);
            if ((D.in[v] & sub) == 0) { sf = false; break; }
        }
        if (!sf) continue;
        if (!has_out_kernel(D, sub)) return false;
    }
    return true;
}

bool is_two_kp(const Digraph& D, u64 mask) {
    int k = __builtin_popcountll(mask);
    if (k <= 6) return true;
    vector<int> vs;
    for (u64 m = mask; m; m &= m - 1) vs.push_back(__builtin_ctzll(m));
    int half = 1 << (k - 1);
    for (int s = 0; s < half; s++) {
        u64 U = 0;
        for (int i = 0; i < k - 1; i++) if ((s >> i) & 1) U |= (1ULL << vs[i]);
        u64 T = mask ^ U;
        if (is_okp(D, U) && is_okp(D, T)) return true;
    }
    return false;
}

bool covered_by_thm2A(const Digraph& D) {
    int n = D.n;
    u64 all = (1ULL << n) - 1;
    for (u64 I = 0; I < (1ULL << n); I++) {
        u64 H = all ^ I;
        if (H == 0) continue;
        bool ok = true;
        for (int v = 0; v < n; v++) {
            if ((D.in[v] & H) == 0) { ok = false; break; }
        }
        if (!ok) continue;
        if (!is_okp(D, I)) continue;
        if (is_two_kp(D, H)) return true;
    }
    return false;
}

Digraph make_C3_blowup_C3() {
    Digraph D(9);
    for (int b = 0; b < 3; b++) {
        D.add_arc(3*b + 0, 3*b + 1);
        D.add_arc(3*b + 1, 3*b + 2);
        D.add_arc(3*b + 2, 3*b + 0);
        int nb = (b + 1) % 3;
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++)
                D.add_arc(3*b + i, 3*nb + j);
    }
    return D;
}

int main() {
    mt19937_64 rng(20261205);

    // 1. Check C3[C3, C3, C3]
    {
        auto D = make_C3_blowup_C3();
        bool t2kp = is_two_kp(D, (1ULL << 9) - 1);
        bool t2a = covered_by_thm2A(D);
        bool d2 = has_d2_fast(D);
        cout << "C3[C3,C3,C3]: Two-KP=" << t2kp << " Thm2A=" << t2a << " D2=" << d2 << "\n";
    }

    // 2. Check n=7,8,9 tournaments for Two-KP and Thm 2.A
    for (int n : {7, 8, 9}) {
        int trials = (n == 9 ? 200 : 1000);
        int not_2kp = 0, not_2a = 0;
        for (int t = 0; t < trials; t++) {
            Digraph D(n);
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++) {
                    if (rng() & 1) D.add_arc(i, j);
                    else D.add_arc(j, i);
                }
            if (!D.is_sf()) continue;
            if (!is_two_kp(D, (1ULL << n) - 1)) {
                not_2kp++;
                if (!covered_by_thm2A(D)) not_2a++;
            }
        }
        cout << "Random SF tournaments n=" << n << ": not_2kp=" << not_2kp << "/" << trials << " not_Thm2A=" << not_2a << "\n";
    }

    // 3. Check D14_sink and sink-free modifications of D14_sink
    {
        Digraph D(14);
        for (int i = 0; i < 7; i++)
            for (int d : {1, 2, 4})
                D.add_arc(i, (i + d) % 7);
        for (int i = 0; i < 7; i++) D.add_arc(i, i + 7);
        auto qks = all_qks(D);
        cout << "D14_sink: qks=" << qks.size() << " D2=" << has_d2(qks) << "\n";

        int sf_d2_fail = 0, sc_d2_fail = 0;
        for (int t = 0; t < 2000; t++) {
            Digraph E = D;
            int targets7[] = {0, 4, 5, 6};
            E.add_arc(7, targets7[rng() % 4]);
            for (int i = 1; i < 7; i++) {
                int deg = 1 + (rng() % 3);
                for (int k = 0; k < deg; k++) {
                    int to = rng() % 8;
                    if (to != i) E.add_arc(i + 7, to);
                }
            }
            if (E.is_sink_free()) {
                if (!has_d2_fast(E)) {
                    sf_d2_fail++;
                    if (E.is_sc()) sc_d2_fail++;
                }
            }
        }
        cout << "Sink-free (1,2)-dicol mods of D14_sink (2000 trials): D2_fail=" << sf_d2_fail << " SC_D2_fail=" << sc_d2_fail << "\n";
    }

    // 4. Random sink-free (1,2)-dicolorable n=7..14
    {
        int total_sf = 0, d2_fails = 0, sc_fails = 0;
        for (int n = 7; n <= 14; n++) {
            int trials = (n <= 11 ? 1500 : 400);
            for (int t = 0; t < trials; t++) {
                Digraph D(n);
                int a = 1 + (rng() % max(1, n / 2));
                int b = a + (rng() % max(1, n - a));
                int p_pct = 25 + (rng() % 55);
                for (int u = 0; u < n; u++) {
                    for (int v = 0; v < n; v++) {
                        if (u == v) continue;
                        if (u < a && v < a) continue;
                        if (u >= a && u < b && v >= a && v < b && u > v) continue;
                        if (u >= b && v >= b && u > v) continue;
                        if ((int)(rng() % 100) < p_pct) D.add_arc(u, v);
                    }
                }
                if (!D.is_sf() || !D.is_sink_free()) continue;
                total_sf++;
                if (!has_d2_fast(D)) {
                    d2_fails++;
                    if (D.is_sc()) sc_fails++;
                    cout << "FOUND SINK-FREE (1,2)-DICOL D2 FAIL! n=" << n << " sc=" << D.is_sc() << "\n";
                }
            }
        }
        cout << "Random sink-free (1,2)-dicol n=7..14: tested=" << total_sf << " D2_fail=" << d2_fails << " SC_fail=" << sc_fails << "\n";
    }

    // 5. P7 2-blowups
    {
        int tested = 0, fails = 0;
        for (int mask = 0; mask < (1 << 7); mask++) {
            Digraph D(14);
            for (int i = 0; i < 7; i++) {
                if ((mask >> i) & 1) {
                    D.add_arc(2*i, 2*i+1);
                    D.add_arc(2*i+1, 2*i);
                }
                for (int d : {1, 2, 4}) {
                    int j = (i + d) % 7;
                    D.add_arc(2*i, 2*j);
                    D.add_arc(2*i, 2*j+1);
                    D.add_arc(2*i+1, 2*j);
                    D.add_arc(2*i+1, 2*j+1);
                }
            }
            tested++;
            if (!has_d2_fast(D)) fails++;
        }
        cout << "P7 2-blowups (128): fails=" << fails << "\n";
    }

    return 0;
}
