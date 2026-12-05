#include <bits/stdc++.h>
using namespace std;

bool is_acyclic(const int adj[6], int sub) {
    int rem = sub;
    while (rem) {
        int f = 0;
        for (int m = rem; m; m &= m - 1) {
            int u = __builtin_ctz(m);
            if ((adj[u] & rem) == 0) { f = 1 << u; break; }
        }
        if (!f) return false;
        rem ^= f;
    }
    return true;
}

bool lp_has_strict_survivor(const vector<array<double, 7>>& rows) {
    int m = (int)rows.size() + 1;
    int n = 6;
    vector<vector<double>> T(m + 2, vector<double>(n + 2, 0.0));
    for (int j = 0; j < 5; j++) T[0][j] = 1.0;
    T[0][n + 1] = 1.0;
    for (int i = 0; i < (int)rows.size(); i++) {
        double a5 = rows[i][5];
        for (int j = 0; j < 5; j++) T[i + 1][j] = rows[i][j] - a5;
        T[i + 1][5] = 1.0;
        T[i + 1][n + 1] = rows[i][6] - a5;
    }
    vector<int> B(m), N(n + 1);
    for (int i = 0; i < m; i++) B[i] = n + i;
    for (int j = 0; j < n; j++) N[j] = j;
    N[n] = -1;

    vector<vector<double>> D(m + 2, vector<double>(n + 2, 0.0));
    for (int i = 0; i < m; i++) {
        for (int j = 0; j < n; j++) D[i][j] = T[i][j];
        D[i][n] = -1.0;
        D[i][n + 1] = T[i][n + 1];
    }
    D[m][5] = -1.0;
    D[m + 1][n] = 1.0;

    auto pivot = [&](int r, int s) {
        double inv = 1.0 / D[r][s];
        for (int i = 0; i < m + 2; i++) if (i != r && fabs(D[i][s]) > 1e-13) {
            double f = D[i][s] * inv;
            for (int j = 0; j < n + 2; j++) if (j != s) D[i][j] -= f * D[r][j];
            D[i][s] = -f;
        }
        for (int j = 0; j < n + 2; j++) if (j != s) D[r][j] *= inv;
        D[r][s] = inv;
        swap(B[r], N[s]);
    };

    auto simplex = [&](int phase) -> bool {
        int x = (phase == 1) ? (m + 1) : m;
        for (int iter = 0; iter < 5000; iter++) {
            int s = -1;
            for (int j = 0; j <= n; j++) {
                if (phase == 2 && N[j] == -1) continue;
                if (D[x][j] < -1e-11 && (s == -1 || N[j] < N[s])) s = j;
            }
            if (s == -1) return true;
            int r = -1;
            double best = 1e30;
            for (int i = 0; i < m; i++) {
                if (D[i][s] > 1e-11) {
                    double ratio = D[i][n + 1] / D[i][s];
                    if (ratio < best - 1e-12 || (fabs(ratio - best) <= 1e-12 && B[i] < B[r])) {
                        best = ratio; r = i;
                    }
                }
            }
            if (r == -1) return false;
            pivot(r, s);
        }
        return false;
    };

    int r = 0;
    for (int i = 1; i < m; i++) if (D[i][n + 1] < D[r][n + 1]) r = i;
    if (D[r][n + 1] < -1e-11) {
        pivot(r, n);
        if (!simplex(1) || D[m + 1][n + 1] < -1e-9) return false;
        for (int i = 0; i < m; i++) if (B[i] == -1) {
            int s = 0;
            for (int j = 1; j <= n; j++) if (fabs(D[i][j]) > fabs(D[i][s])) s = j;
            pivot(i, s);
            break;
        }
    }
    if (!simplex(2)) return true;
    return D[m][n + 1] > 1e-7;
}

int main() {
    vector<pair<int,int>> pairs;
    for (int i = 0; i < 6; i++)
        for (int j = i + 1; j < 6; j++)
            pairs.push_back({i, j});

    int tourn_1step_surv = 0;
    int tourn_2step_surv = 0;
    for (int mask = 0; mask < (1 << 15); mask++) {
        int adj[6] = {0};
        for (int idx = 0; idx < 15; idx++) {
            auto [u, v] = pairs[idx];
            if ((mask >> idx) & 1) adj[u] |= (1 << v);
            else adj[v] |= (1 << u);
        }
        bool has_sink = false;
        for (int i = 0; i < 6; i++) if (adj[i] == 0) has_sink = true;
        if (has_sink) continue;

        vector<array<double, 7>> rows1, rows2;
        int full = 63;
        for (int x = 0; x < 6; x++) {
            array<double, 7> r{};
            r[x] = 1.0;
            for (int u = 0; u < 6; u++) if ((adj[x] >> u) & 1) r[u] = -1.0;
            r[6] = 0.0;
            rows1.push_back(r);
            rows2.push_back(r);

            int rem = full & ~(adj[x] | (1 << x));
            if (is_acyclic(adj, rem)) {
                array<double, 7> r1{};
                for (int u = 0; u < 6; u++) if ((adj[x] >> u) & 1) r1[u] = -1.0;
                r1[6] = -0.5;
                rows1.push_back(r1);
                rows2.push_back(r1);
            } else {
                for (int y = 0; y < 6; y++) if ((rem >> y) & 1) {
                    int ny = adj[y] & rem;
                    int rem2 = rem & ~(ny | (1 << y));
                    if (is_acyclic(adj, rem2)) {
                        array<double, 7> r2{};
                        int bad = adj[x] | ny;
                        for (int u = 0; u < 6; u++) if ((bad >> u) & 1) r2[u] = -1.0;
                        r2[6] = -0.5;
                        rows2.push_back(r2);
                    }
                }
            }
        }
        if (lp_has_strict_survivor(rows1)) {
            tourn_1step_surv++;
            if (lp_has_strict_survivor(rows2)) {
                tourn_2step_surv++;
                if (tourn_2step_surv <= 3) {
                    cout << "2-STEP TOURNAMENT SURVIVOR: adj=[";
                    for (int i = 0; i < 6; i++) cout << adj[i] << (i<5?", ":"");
                    cout << "]\n";
                }
            }
        }
    }
    cout << "ALL 32,768 6-vertex tournaments: 1-step survivors = " << tourn_1step_surv
         << ", 2-step survivors = " << tourn_2step_surv << "\n";

    mt19937_64 rng(20261205ULL);
    int rand_tested = 0, rand_1step_surv = 0, rand_2step_surv = 0;
    for (int p_idx = 0; p_idx < 6; p_idx++) {
        double p = 0.4 + 0.1 * p_idx;
        for (int t = 0; t < 5000; t++) {
            int adj[6] = {0};
            for (int i = 0; i < 6; i++)
                for (int j = i + 1; j < 6; j++) {
                    if ((double)(rng() % 10000) / 10000.0 < p) {
                        if (rng() & 1) adj[i] |= (1 << j);
                        else adj[j] |= (1 << i);
                    }
                }
            bool has_sink = false;
            for (int i = 0; i < 6; i++) if (adj[i] == 0) has_sink = true;
            if (has_sink) continue;
            rand_tested++;

            vector<int> iss;
            for (int S = 1; S < 64; S++) {
                bool indep = true;
                for (int i = 0; i < 6 && indep; i++) if ((S >> i) & 1) {
                    if (adj[i] & S) indep = false;
                }
                if (indep) iss.push_back(S);
            }
            vector<array<double, 7>> rows1, rows2;
            int full = 63;
            for (int S : iss) {
                int NS = 0;
                for (int i = 0; i < 6; i++) if ((S >> i) & 1) NS |= adj[i];
                NS &= ~S;
                array<double, 7> r{};
                for (int i = 0; i < 6; i++) {
                    if ((S >> i) & 1) r[i] = 1.0;
                    if ((NS >> i) & 1) r[i] = -1.0;
                }
                r[6] = 0.0;
                rows1.push_back(r);
                rows2.push_back(r);
                int rem = full & ~(S | NS);
                if (is_acyclic(adj, rem)) {
                    array<double, 7> r1{};
                    for (int i = 0; i < 6; i++) if ((NS >> i) & 1) r1[i] = -1.0;
                    r1[6] = -0.5;
                    rows1.push_back(r1);
                    rows2.push_back(r1);
                } else {
                    for (int S2 : iss) if ((S2 & ~rem) == 0) {
                        int NS2 = 0;
                        for (int i = 0; i < 6; i++) if ((S2 >> i) & 1) NS2 |= (adj[i] & rem);
                        NS2 &= ~S2;
                        int rem2 = rem & ~(S2 | NS2);
                        if (is_acyclic(adj, rem2)) {
                            array<double, 7> r2{};
                            int bad = NS | NS2;
                            for (int i = 0; i < 6; i++) if ((bad >> i) & 1) r2[i] = -1.0;
                            r2[6] = -0.5;
                            rows2.push_back(r2);
                        }
                    }
                }
            }
            if (lp_has_strict_survivor(rows1)) {
                rand_1step_surv++;
                if (lp_has_strict_survivor(rows2)) {
                    rand_2step_surv++;
                    if (rand_2step_surv <= 3) {
                        cout << "2-STEP ORIENTED SURVIVOR: adj=[";
                        for (int i = 0; i < 6; i++) cout << adj[i] << (i<5?", ":"");
                        cout << "]\n";
                    }
                }
            }
        }
    }
    cout << "Random 6-vertex oriented digraphs (tested=" << rand_tested
         << "): 1-step survivors = " << rand_1step_surv
         << ", 2-step survivors = " << rand_2step_surv << "\n";
    return 0;
}
