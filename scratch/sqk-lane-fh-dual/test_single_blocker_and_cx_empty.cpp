#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[20];
    uint32_t in[20];
    Digraph(int n_=0) : n(n_) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
    }
    void set_arc(int u, int v, bool on) {
        if (u == v) return;
        if (on) { out[u] |= (1u << v); in[v] |= (1u << u); }
        else { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1; }
    uint32_t out_closed(int u) const { return out[u] | (1u << u); }
    uint32_t out2_closed(int u) const {
        uint32_t s = out_closed(u), m = out[u];
        while (m) { int v = __builtin_ctz(m); m &= m - 1; s |= out[v]; }
        return s;
    }
    uint32_t blockers(int u) const { return in[u] & ~out2_closed(u); }
    bool is_sf_indomfree() const {
        for (int u = 0; u < n; u++) {
            if (in[u] == 0) return false;
            uint32_t nu = in[u] | (1u << u);
            for (int v = 0; v < n; v++) {
                if (u == v) continue;
                uint32_t nv = in[v] | (1u << v);
                if ((nu & nv) == nu) return false;
            }
        }
        return true;
    }
};

void enum_qks_rec(const Digraph &D, int idx, uint32_t cur, uint32_t forbid, vector<uint32_t> &qks) {
    uint32_t full = (1u << D.n) - 1;
    if (idx == D.n) {
        if (cur == 0) return;
        uint32_t cov1 = cur, m = cur;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; cov1 |= D.out[u]; }
        uint32_t cov2 = cov1; m = cov1;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; cov2 |= D.out[u]; }
        if (cov2 == full) qks.push_back(cur);
        return;
    }
    enum_qks_rec(D, idx + 1, cur, forbid, qks);
    if (!(forbid & (1u << idx))) {
        uint32_t nf = forbid | (1u << idx) | D.out[idx] | D.in[idx];
        enum_qks_rec(D, idx + 1, cur | (1u << idx), nf, qks);
    }
}

uint32_t qk_cov1(const Digraph &D, uint32_t q) {
    uint32_t c = q, m = q;
    while (m) { int u = __builtin_ctz(m); m &= m - 1; c |= D.out[u]; }
    return c;
}

double self_suff_v(const Digraph &D, int x, const vector<uint32_t> &covs) {
    uint32_t full = (1u << D.n) - 1;
    uint32_t nx_out = D.out[x];
    uint32_t mx = full & ~(D.out[x] | D.in[x] | (1u << x));
    if (nx_out == 0 && mx == 0) return 1.0;
    vector<uint32_t> q1;
    for (uint32_t c : covs) if ((c >> x) & 1) q1.push_back(c);
    if (q1.empty()) return 0.0;
    sort(q1.begin(), q1.end());
    q1.erase(unique(q1.begin(), q1.end()), q1.end());
    vector<pair<int, double>> targets;
    for (int y = 0; y < D.n; y++) {
        if ((nx_out >> y) & 1) targets.push_back({y, 1.0});
        else if ((mx >> y) & 1) targets.push_back({y, 2.0});
    }
    int K = targets.size();
    vector<double> w(K, 1.0 / K);
    double best_dual = 1e9, eta = 0.3;
    for (int it = 0; it < 150; it++) {
        double sw = 0; for (double v : w) sw += v;
        for (double &v : w) v /= sw;
        double bs = -1; uint32_t bc = 0;
        for (uint32_t c : q1) {
            double s = 0;
            for (int k = 0; k < K; k++) if ((c >> targets[k].first) & 1) s += w[k] * targets[k].second;
            if (s > bs) { bs = s; bc = c; }
        }
        if (bs < best_dual) best_dual = bs;
        for (int k = 0; k < K; k++) {
            double val = ((bc >> targets[k].first) & 1) ? targets[k].second : 0.0;
            w[k] *= exp(-eta * val);
        }
        if (it % 50 == 49) eta *= 0.8;
    }
    return best_dual;
}

void print_digraph(const Digraph &D) {
    cout << "n=" << D.n << " arcs=[";
    bool first = true;
    for (int i = 0; i < D.n; i++)
        for (int j = 0; j < D.n; j++)
            if ((D.out[i] >> j) & 1) {
                if (!first) cout << ",";
                cout << "(" << i << "," << j << ")";
                first = false;
            }
    cout << "]\n";
}

int main() {
    mt19937 rng(31415);
    uniform_real_distribution<double> U(0.0, 1.0);

    // 1. Test single-blocker (|B(x)| == 1) self-sufficiency in sf in-dom-free co-bip(4,4) and (5,5)
    cout << "=== 1. Single-Blocker (|B(x)|=1) Self-Sufficiency in sf indom-free CoBip ===\n";
    for (int k : {4, 5}) {
        int n = 2 * k;
        int checked_v = 0, fail_v = 0;
        double min_t = 10.0;
        Digraph worst_D(n); int worst_x = -1;
        for (int t = 0; t < 4000; t++) {
            Digraph D(n);
            for (int side = 0; side < 2; side++) {
                int a = side * k, b = a + k;
                for (int i = a; i < b; i++)
                    for (int j = i + 1; j < b; j++)
                        if (U(rng) < 0.5) D.set_arc(i, j, true); else D.set_arc(j, i, true);
            }
            double pc = 0.25 + 0.55 * (t % 5) / 4.0;
            for (int i = 0; i < k; i++)
                for (int j = k; j < n; j++) {
                    double r = U(rng);
                    if (r < pc / 2) D.set_arc(i, j, true);
                    else if (r < pc) D.set_arc(j, i, true);
                }
            if (!D.is_sf_indomfree()) continue;
            vector<uint32_t> qks;
            enum_qks_rec(D, 0, 0, 0, qks);
            vector<uint32_t> covs(qks.size());
            for (size_t i = 0; i < qks.size(); i++) covs[i] = qk_cov1(D, qks[i]);
            for (int x = 0; x < n; x++) {
                if (__builtin_popcount(D.blockers(x)) == 1) {
                    checked_v++;
                    double tx = self_suff_v(D, x, covs);
                    if (tx < min_t) { min_t = tx; worst_D = D; worst_x = x; }
                    if (tx < 0.995) fail_v++;
                }
            }
        }
        cout << "CoBip(" << k << "," << k << "): checked |B(x)|=1 vertices=" << checked_v
             << " fail(t<1)=" << fail_v << " min_t=" << fixed << setprecision(4) << min_t << "\n";
        if (fail_v > 0) {
            cout << "  FAIL x=" << worst_x << ": "; print_digraph(worst_D);
        }
    }

    // 2. Targeted search for empty C_x on n=10..12 where vertex 0 has B(0)={1,2,3}, N+(0)={4,5}, N++(0)\N+(0)={6,7,8,9}
    cout << "\n=== 2. Targeted Search for Empty C_0 on Structured n=10..12 Digraphs ===\n";
    for (int n : {10, 12}) {
        int best_c0 = 1e9;
        Digraph best_D(n);
        for (int t = 0; t < 2500; t++) {
            Digraph D(n);
            // B(0) = {1, 2, 3} -> 0
            D.set_arc(1, 0, true); D.set_arc(2, 0, true); D.set_arc(3, 0, true);
            // N+(0) = {4, 5}
            D.set_arc(0, 4, true); D.set_arc(0, 5, true);
            // Z = {6..n-1} in N++(0)\N+(0): 4 or 5 -> z
            for (int z = 6; z < n; z++) {
                if (z % 2 == 0) D.set_arc(4, z, true);
                else D.set_arc(5, z, true);
            }
            // Random arcs among {1..n-1}, forbidding arcs from {4,5} to {1,2,3} so {1,2,3} stay in B(0)!
            double p = 0.35 + 0.45 * (t % 5) / 4.0;
            for (int u = 1; u < n; u++) {
                for (int v = u + 1; v < n; v++) {
                    if (D.has_arc(u, v) || D.has_arc(v, u)) continue;
                    bool forbid_uv = ((u == 4 || u == 5) && (v >= 1 && v <= 3));
                    bool forbid_vu = ((v == 4 || v == 5) && (u >= 1 && u <= 3));
                    if (U(rng) < p) {
                        if (!forbid_uv && (forbid_vu || U(rng) < 0.5)) D.set_arc(u, v, true);
                        else if (!forbid_vu) D.set_arc(v, u, true);
                    }
                }
            }
            // Bias Z -> B(0) so Z dominates B(0)
            for (int z = 6; z < n; z++)
                for (int b = 1; b <= 3; b++)
                    if (U(rng) < 0.65) { D.set_arc(z, b, true); D.set_arc(b, z, false); }

            vector<uint32_t> qks;
            enum_qks_rec(D, 0, 0, 0, qks);
            uint32_t b0 = D.blockers(0);
            int c0 = 0;
            for (uint32_t q : qks) if ((q & 1u) || (q & b0)) c0++;
            if (c0 < best_c0) { best_c0 = c0; best_D = D; }
            if (best_c0 == 0) break;
        }
        cout << "Structured n=" << n << " min |C_0| = " << best_c0 << "\n";
        if (best_c0 == 0) {
            cout << "  EMPTY C_0 WITNESS: "; print_digraph(best_D);
        }
    }
    return 0;
}
