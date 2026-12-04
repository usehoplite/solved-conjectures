#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<vector<int>> out, in;
    Digraph(int n=0) : n(n), out(n), in(n) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        for (int x : out[u]) if (x == v) return;
        out[u].push_back(v);
        in[v].push_back(u);
    }
    bool has_arc(int u, int v) const {
        for (int x : out[u]) if (x == v) return true;
        return false;
    }
    bool is_source_free() const {
        for (int i = 0; i < n; i++) if (in[i].empty()) return false;
        return true;
    }
    bool is_sink_free() const {
        for (int i = 0; i < n; i++) if (out[i].empty()) return false;
        return true;
    }
    bool is_oriented() const {
        for (int u = 0; u < n; u++)
            for (int v : out[u])
                if (has_arc(v, u)) return false;
        return true;
    }
    bool is_sc() const {
        auto bfs = [&](const vector<vector<int>>& adj) {
            vector<int> vis(n, 0);
            queue<int> q; vis[0] = 1; q.push(0); int c = 1;
            while (!q.empty()) {
                int u = q.front(); q.pop();
                for (int v : adj[u]) if (!vis[v]) { vis[v] = 1; q.push(v); c++; }
            }
            return c == n;
        };
        return bfs(out) && bfs(in);
    }
};

struct EvalRes {
    int delta, delta_plus, nosafe;
    int szI, szNp, szS0, szSp, szT, szSafe;
};

EvalRes eval_safes0(const Digraph& D, const vector<int>& I_vec) {
    int n = D.n;
    vector<int> inI(n, 0), inNp(n, 0), inR(n, 0);
    for (int u : I_vec) inI[u] = 1;
    int szNp = 0;
    for (int u : I_vec)
        for (int v : D.out[u])
            if (!inI[v] && !inNp[v]) { inNp[v] = 1; szNp++; }
    for (int v = 0; v < n; v++) if (!inI[v] && !inNp[v]) inR[v] = 1;

    vector<int> S0, Sp, inS(n, 0), inSp(n, 0), inS0(n, 0);
    for (int v = 0; v < n; v++) {
        if (!inR[v]) continue;
        bool has_in = false;
        for (int u : D.in[v]) if (inR[u]) { has_in = true; break; }
        if (!has_in) {
            inS[v] = 1;
            bool has_out = false;
            for (int w : D.out[v]) if (inR[w]) { has_out = true; break; }
            if (has_out) { Sp.push_back(v); inSp[v] = 1; }
            else { S0.push_back(v); inS0[v] = 1; }
        }
    }
    vector<int> inT(n, 0);
    int szT = 0;
    for (int s : Sp)
        for (int w : D.out[s])
            if (inR[w] && !inS[w] && !inT[w]) { inT[w] = 1; szT++; }
    vector<int> inYp(n, 0);
    for (int v = 0; v < n; v++) if (inR[v] && !inS[v] && !inT[v]) inYp[v] = 1;

    auto run_fp = [&](bool incSp) {
        vector<int> inA(n, 0);
        for (int s : S0) inA[s] = 1;
        while (true) {
            vector<int> Isafe(n, 0);
            for (int u : I_vec) {
                bool ev = false;
                for (int w : D.in[u])
                    if (inYp[w] || inSp[w] || (inS0[w] && !inA[w])) { ev = true; break; }
                if (!ev) Isafe[u] = 1;
            }
            vector<int> dom1(n, 0);
            for (int u : I_vec) if (Isafe[u])
                for (int x : D.out[u]) dom1[x] = 1;
            if (incSp)
                for (int s : Sp)
                    for (int x : D.out[s]) dom1[x] = 1;
            bool ch = false;
            for (int s : S0) {
                if (!inA[s]) continue;
                bool ok = false;
                for (int x : D.in[s]) if (dom1[x]) { ok = true; break; }
                if (!ok) { inA[s] = 0; ch = true; }
            }
            if (!ch) break;
        }
        int cnt = 0;
        for (int s : S0) if (inA[s]) cnt++;
        return cnt;
    };
    int safe = run_fp(false), safe_p = run_fp(true);
    int szI = I_vec.size(), szS0 = S0.size(), szSp = Sp.size();
    int nosafe = szI - szNp + szS0 + szSp - szT;
    return {nosafe - 2 * safe, nosafe - 2 * safe_p, nosafe, szI, szNp, szS0, szSp, szT, safe};
}

// Build G(P_p, m): Paley tournament P_p (p = 7 or 11) + m leaves per hub, i -> z -> (i+shift)%p
Digraph make_G_paley(int p, int m, int shift) {
    int n = p * (1 + m);
    Digraph D(n);
    vector<int> qr(p, 0);
    for (int x = 1; x < p; x++) qr[(x * x) % p] = 1;
    for (int i = 0; i < p; i++)
        for (int j = 0; j < p; j++)
            if (i != j && qr[(j - i + p) % p]) D.add_arc(i, j);
    int cur = p;
    for (int i = 0; i < p; i++) {
        for (int k = 0; k < m; k++) {
            int z = cur++;
            D.add_arc(i, z);
            D.add_arc(z, (i + shift) % p);
        }
    }
    return D;
}

// Check exact max_surplus_IS, Hall-out, and NoSafeS0 on G(P_p, m)!
// Because all m leaves of hub i are twins (identical in/out), any IS I is determined by:
// - optional hub h in {-1, 0..p-1}
// - for each i in 0..p-1, count c_i in {0..m} of leaves of i in I.
// Even better: if h != -1, c_h = 0 and c_i = 0 for i with (i+shift)%p == h.
// And notice for max(|N+(I)| - |I|): adding a SECOND twin leaf of the same hub i NEVER increases N+(I), only increases |I| by 1!
// So max(|N+(I)| - |I|) ALWAYS has c_i in {0, 1}!
// And Hall-out IS ALSO has c_i in {0, 1} (two twins have 1 out-neighbor < 2)!
void analyze_G_paley(int p, int m, int shift) {
    Digraph D = make_G_paley(p, m, shift);
    int n = D.n, thr = (n % 2 == 0) ? 1 : 0;
    // Enumerate all ISs with c_i in {0, 1} (at most (1 + p) * 2^p <= 12 * 2048 = 24576)
    int best_surp = -1e9, min_d_at_best_surp = 1e9, max_d_at_best_surp = -1e9;
    int best_hall_cov = -1e9, min_d_at_hall = 1e9;
    int min_nosafe_c01 = 1e9, min_delta_c01 = 1e9;
    // Also test c_i in {0, 1, m} for a few patterns to check NoSafeS0
    for (int h = -1; h < p; h++) {
        for (int mask = 0; mask < (1 << p); mask++) {
            if (h != -1) {
                if ((mask >> h) & 1) continue;
                int bad_src = (h - shift + p) % p;
                if ((mask >> bad_src) & 1) continue;
            }
            if (h == -1 && mask == 0) continue;
            vector<int> I;
            if (h != -1) I.push_back(h);
            for (int i = 0; i < p; i++) if ((mask >> i) & 1) I.push_back(p + i * m);
            auto r = eval_safes0(D, I);
            int surp = r.szNp - r.szI;
            int cov = r.szNp + r.szI;
            if (surp > best_surp) { best_surp = surp; min_d_at_best_surp = max_d_at_best_surp = r.delta; }
            else if (surp == best_surp) {
                min_d_at_best_surp = min(min_d_at_best_surp, r.delta);
                max_d_at_best_surp = max(max_d_at_best_surp, r.delta);
            }
            // Check Hall-out: since c_i <= 1, every leaf has 1 distinct out-neighbor (i+shift)%p!
            // If h == -1, distinct leaves have distinct out-neighbors -> ALWAYS Hall-out!
            // If h != -1, leaves have distinct out-neighbors != h, and h has out-deg (p-1)/2 + m >= 1 -> ALWAYS Hall-out!
            if (cov > best_hall_cov) { best_hall_cov = cov; min_d_at_hall = r.delta; }
            else if (cov == best_hall_cov) min_d_at_hall = min(min_d_at_hall, r.delta);

            min_nosafe_c01 = min(min_nosafe_c01, r.nosafe);
            min_delta_c01 = min(min_delta_c01, r.delta);
        }
    }
    cout << "G(P_" << p << ", m=" << m << ", sh=" << shift << ") n=" << n << " thr=" << thr
         << " | Seed1(max_surp=" << best_surp << "): delta in [" << min_d_at_best_surp << "," << max_d_at_best_surp << "]"
         << (min_d_at_best_surp > thr ? " *** SEED1 REFUTED ***" : "")
         << " | Seed3(max_hall_cov=" << best_hall_cov << "): min_d=" << min_d_at_hall
         << " | min_nosafe(c<=1)=" << min_nosafe_c01
         << (min_nosafe_c01 > thr ? " *** NOSAFE REFUTED ***" : "")
         << " | min_delta=" << min_delta_c01 << "\n";
}

// Check ALL subsets I <= C_0 in Oriented C_5[C_4] + m leaves!
// C_0 has 4 hubs: u_{0,0}, u_{0,1}, v_{3,0}, v_{3,1},
// plus m twin leaves of v_{0,0}, m of v_{0,1}, m of u_{1,0}, m of u_{1,1}.
void check_oriented_c5c4_subsets(int m) {
    int nhubs = 20, n = nhubs + nhubs * m;
    Digraph D(n);
    vector<int> col(n);
    auto uid = [&](int i, int a) { return 4 * i + 2 * a; };
    auto vid = [&](int i, int a) { return 4 * i + 2 * a + 1; };
    for (int i = 0; i < 5; i++) {
        col[uid(i, 0)] = col[uid(i, 1)] = i;
        col[vid(i, 0)] = col[vid(i, 1)] = (i + 2) % 5;
        D.add_arc(uid(i, 0), vid(i, 0)); D.add_arc(vid(i, 0), uid(i, 1));
        D.add_arc(uid(i, 1), vid(i, 1)); D.add_arc(vid(i, 1), uid(i, 0));
        int ni = (i + 1) % 5;
        for (int a = 0; a < 4; a++)
            for (int b = 0; b < 4; b++)
                D.add_arc(4 * i + a, 4 * ni + b);
    }
    vector<vector<int>> c0_groups(4);
    int cur = nhubs;
    for (int i = 0; i < 5; i++) {
        for (int a = 0; a < 2; a++) {
            for (int k = 0; k < m; k++) {
                int z = cur++; col[z] = (i + 4) % 5;
                D.add_arc(uid(i, a), z); D.add_arc(z, vid(i, 0));
                if (col[z] == 0) c0_groups[2 + a].push_back(z);
            }
            for (int k = 0; k < m; k++) {
                int z = cur++; col[z] = i;
                D.add_arc(vid(i, a), z); D.add_arc(z, uid((i + 1) % 5, 0));
                if (col[z] == 0) c0_groups[a].push_back(z);
            }
        }
    }
    int hubs[4] = {uid(0,0), uid(0,1), vid(3,0), vid(3,1)};
    int best_d = 1e9, best_dp = 1e9;
    string best_desc;
    for (int hmask = 0; hmask < 16; hmask++) {
        for (int c0 = 0; c0 <= m; c0++)
        for (int c1 = 0; c1 <= m; c1++)
        for (int c2 = 0; c2 <= m; c2++)
        for (int c3 = 0; c3 <= m; c3++) {
            if (hmask == 0 && c0 == 0 && c1 == 0 && c2 == 0 && c3 == 0) continue;
            // Only need 0, 1, m? No, m<=6 so 7^4 * 16 is tiny for m<=4, let's do {0,1,m} for m>3
            if (m > 3 && ((c0 > 1 && c0 < m) || (c1 > 1 && c1 < m) || (c2 > 1 && c2 < m) || (c3 > 1 && c3 < m))) continue;
            vector<int> I;
            for (int b = 0; b < 4; b++) if ((hmask >> b) & 1) I.push_back(hubs[b]);
            int cs[4] = {c0, c1, c2, c3};
            for (int g = 0; g < 4; g++)
                for (int k = 0; k < cs[g]; k++) I.push_back(c0_groups[g][k]);
            auto r = eval_safes0(D, I);
            if (r.delta < best_d) {
                best_d = r.delta; best_dp = r.delta_plus;
                best_desc = "hmask=" + to_string(hmask) + " c=(" + to_string(c0)+","+to_string(c1)+","+to_string(c2)+","+to_string(c3)+")";
            }
        }
    }
    int thr = (n % 2 == 0) ? 1 : 0;
    cout << "Oriented C5[C4] m=" << m << " n=" << n << " thr=" << thr
         << " | BEST subset of C0: delta=" << best_d << " delta+=" << best_dp
         << " (" << best_desc << ")" << (best_dp > thr ? " *** ALL SUBSETS OF C0 REFUTED ***" : "") << "\n";
}

int main() {
    cout << "=== Target 2: G(P_p, m) analysis for Seed 1, Seed 3, NoSafeS0 ===\n";
    for (int m = 2; m <= 6; m++) analyze_G_paley(7, m, 2);
    for (int m = 2; m <= 6; m++) analyze_G_paley(11, m, 2);
    cout << "\n=== Target 1: ALL subsets of C_0 in Oriented C_5[C_4] + m leaves ===\n";
    for (int m = 1; m <= 6; m++) check_oriented_c5c4_subsets(m);
    return 0;
}
