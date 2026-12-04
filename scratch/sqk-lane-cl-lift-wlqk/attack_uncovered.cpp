#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

using namespace std;

static void enumerate_qks(int n, const vector<int>& adj, vector<int>& qks) {
    qks.clear();
    if (n == 0) { qks.push_back(0); return; }
    int full = (1 << n) - 1;
    int out1[20], out2[20], undir[20];
    for (int v = 0; v < n; ++v) out1[v] = adj[v] | (1 << v);
    for (int v = 0; v < n; ++v) {
        int m = out1[v], a = adj[v];
        while (a) { int u = __builtin_ctz(a); m |= out1[u]; a &= a - 1; }
        out2[v] = m; undir[v] = 0;
    }
    for (int u = 0; u < n; ++u)
        for (int v = 0; v < n; ++v)
            if (((adj[u] >> v) & 1) || ((adj[v] >> u) & 1)) undir[u] |= (1 << v);
    auto dfs = [&](auto& self, int v, int cur, int forb, int dom2) -> void {
        if (v == n) { if (dom2 == full) qks.push_back(cur); return; }
        int rem = (~forb) & (full ^ ((1 << v) - 1));
        int rc = dom2;
        while (rem) { int u = __builtin_ctz(rem); rc |= out2[u]; rem &= rem - 1; }
        if (rc != full) return;
        if (!((forb >> v) & 1))
            self(self, v + 1, cur | (1 << v), forb | undir[v] | (1 << v), dom2 | out2[v]);
        self(self, v + 1, cur, forb, dom2);
    };
    dfs(dfs, 0, 0, 0, 0);
}

static int closed_out(const vector<int>& adj, int qm) {
    int m = qm, t = qm;
    while (t) { int u = __builtin_ctz(t); m |= adj[u]; t &= t - 1; }
    return m;
}

static bool is_source_free(int n, const vector<int>& adj) {
    for (int v = 0; v < n; ++v) {
        bool has_in = false;
        for (int u = 0; u < n; ++u) if ((adj[u] >> v) & 1) { has_in = true; break; }
        if (!has_in) return false;
    }
    return true;
}

static bool is_indom_free(int n, const vector<int>& adj) {
    int in_m[20] = {0};
    for (int u = 0; u < n; ++u)
        for (int v = 0; v < n; ++v)
            if ((adj[u] >> v) & 1) in_m[v] |= (1 << u);
    for (int u = 0; u < n; ++u)
        for (int v = 0; v < n; ++v)
            if (u != v && ((adj[u] >> v) & 1) && ((in_m[u] & ~in_m[v]) == 0)) return false;
    return true;
}

// Smooth score: fraction of vertices covered by bad sub-QKs across all x,
// plus bonus for each x where ALL of H_x is covered by bad sub-QKs.
// Returns (num_fully_covered_x, smooth_score)
static pair<int, double> eval_bad_cover(int n, const vector<int>& adj, const vector<double>& w, bool& ok) {
    ok = true;
    int full = (1 << n) - 1;
    int in_m[20] = {0};
    for (int u = 0; u < n; ++u)
        for (int v = 0; v < n; ++v)
            if ((adj[u] >> v) & 1) in_m[v] |= (1 << u);

    int full_x = 0;
    double frac_sum = 0.0;
    vector<int> sub_qks;
    for (int x = 0; x < n; ++x) {
        int hx_mask = full & ~(adj[x] | (1 << x));
        vector<int> verts;
        int pos[20];
        for (int v = 0; v < n; ++v) {
            if ((hx_mask >> v) & 1) { pos[v] = (int)verts.size(); verts.push_back(v); }
            else pos[v] = -1;
        }
        int k = (int)verts.size();
        if (k == 0) continue;
        vector<int> sub_adj(k, 0);
        for (int i = 0; i < k; ++i) {
            int m = adj[verts[i]] & hx_mask;
            int sm = 0;
            while (m) { int v = __builtin_ctz(m); sm |= (1 << pos[v]); m &= m - 1; }
            sub_adj[i] = sm;
        }
        enumerate_qks(k, sub_adj, sub_qks);
        if (sub_qks.empty() || sub_qks.size() > 300) { ok = false; return {0, 0.0}; }
        int bad_union = 0;
        for (int sq : sub_qks) {
            int oq = 0;
            for (int i = 0; i < k; ++i) if ((sq >> i) & 1) oq |= (1 << verts[i]);
            bool hit = (oq & in_m[x]) != 0;
            int lifted = hit ? oq : (oq | (1 << x));
            int lcov = closed_out(adj, lifted);
            double lv = 0.0;
            for (int v = 0; v < n; ++v) if ((lcov >> v) & 1) lv += w[v];
            if (lv < 0.5 - 1e-9) {
                bad_union |= closed_out(sub_adj, sq);
            }
        }
        int cov_cnt = __builtin_popcount(bad_union);
        frac_sum += (double)cov_cnt / k;
        if (cov_cnt == k) full_x++;
    }
    return {full_x, frac_sum + 0.5 * full_x};
}

int main() {
    mt19937_64 rng(314159);
    uniform_real_distribution<double> U(0.0, 1.0);

    for (int cls = 0; cls < 2; ++cls) {
        const char* cname = (cls == 0) ? "Tournaments" : "General Digraphs";
        cout << "=== Smooth Attack on Uncovered-Vertex CL-Lift (" << cname << ") ===" << endl;
        vector<int> ns = (cls == 0) ? vector<int>{7, 9, 11, 13, 15} : vector<int>{6, 7, 8, 9, 10, 11};
        for (int n : ns) {
            int best_full = -1;
            vector<int> badj; vector<double> bw;
            int evals = 0, hits = 0;
            int restarts = (n <= 11) ? 30 : 15;
            int steps = (n <= 11) ? 500 : 250;
            for (int r = 0; r < restarts; ++r) {
                vector<int> adj(n, 0);
                for (int u = 0; u < n; ++u)
                    for (int v = u + 1; v < n; ++v) {
                        if (cls == 0) {
                            if (U(rng) < 0.5) adj[u] |= (1 << v); else adj[v] |= (1 << u);
                        } else if (U(rng) < 0.72) {
                            if (U(rng) < 0.5) adj[u] |= (1 << v); else adj[v] |= (1 << u);
                        }
                    }
                vector<double> w(n);
                double sw = 0;
                for (int i = 0; i < n; ++i) { w[i] = -log(max(1e-9, U(rng))); sw += w[i]; }
                for (double& x : w) x /= sw;
                bool ok;
                auto cur = eval_bad_cover(n, adj, w, ok);
                double csc = ok ? cur.second : -1.0;
                for (int st = 0; st < steps; ++st) {
                    auto nadj = adj; auto nw = w;
                    int mv = rng() % 3;
                    if (mv != 1) {
                        int u = rng() % n, v = rng() % n;
                        if (u != v) {
                            if (cls == 0) {
                                if ((nadj[u] >> v) & 1) { nadj[u] ^= (1 << v); nadj[v] |= (1 << u); }
                                else { nadj[v] ^= (1 << u); nadj[u] |= (1 << v); }
                            } else {
                                int s = (((nadj[u] >> v) & 1) ? 1 : 0) + (((nadj[v] >> u) & 1) ? 2 : 0);
                                int ns2 = (s + 1 + (rng() % 2)) % 3;
                                nadj[u] &= ~(1 << v); nadj[v] &= ~(1 << u);
                                if (ns2 == 1) nadj[u] |= (1 << v);
                                else if (ns2 == 2) nadj[v] |= (1 << u);
                            }
                        }
                    }
                    if (mv != 0) {
                        int i = rng() % n;
                        nw[i] = max(0.0, nw[i] + (U(rng) - 0.5) * 0.3);
                        double s = accumulate(nw.begin(), nw.end(), 0.0);
                        if (s < 1e-9) nw.assign(n, 1.0 / n); else for (double& x : nw) x /= s;
                    }
                    auto nev = eval_bad_cover(n, nadj, nw, ok);
                    if (!ok) continue;
                    evals++;
                    if (nev.first == n) hits++;
                    if (nev.first > best_full) { best_full = nev.first; badj = nadj; bw = nw; }
                    double temp = 0.25 * pow(0.05, (double)st / steps);
                    if (nev.second > csc || U(rng) < exp((nev.second - csc) / temp)) {
                        adj = move(nadj); w = move(nw); csc = nev.second;
                    }
                }
            }
            cout << "n=" << n << ": evals=" << evals << " all_x_covered_hits=" << hits
                 << " max_full_x=" << best_full << "/" << n << endl;
            if (best_full == n) {
                cout << "  FOUND ALL-COVERED: sf=" << is_source_free(n, badj)
                     << " indom=" << is_indom_free(n, badj) << " adj=[";
                for (int i = 0; i < n; ++i) cout << (i ? "," : "") << badj[i];
                cout << "] w=[";
                for (int i = 0; i < n; ++i) cout << (i ? "," : "") << setprecision(4) << bw[i];
                cout << "]" << endl;
            }
        }
    }
    return 0;
}
