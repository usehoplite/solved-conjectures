#include <bits/stdc++.h>
using namespace std;
using u32 = uint32_t;

struct Digraph {
    int n, k;
    u32 out[32], in[32];
    int col[32];
    u32 all_mask;
    void init(int n_, int k_ = 0) {
        n = n_; k = k_;
        all_mask = (n == 32) ? ~0u : ((1u << n) - 1u);
        for (int i = 0; i < n; ++i) { out[i] = in[i] = 0; col[i] = (k > 0 ? i % k : 0); }
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v); in[v] |= (1u << u);
    }
    void toggle_arc(int u, int v) {
        if (u == v) return;
        out[u] ^= (1u << v); in[v] ^= (1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    u32 sources() const {
        u32 s = 0;
        for (int i = 0; i < n; ++i) if (in[i] == 0) s |= (1u << i);
        return s;
    }
    u32 Nplus(u32 S) const {
        u32 res = 0;
        for (u32 m = S; m; m &= m - 1) res |= out[__builtin_ctz(m)];
        return res;
    }
    u32 Nplus_closed(u32 S) const { return S | Nplus(S); }
};

void enum_qks(const Digraph& D, vector<u32>& qks, bool all_not_just_min, int limit = 4096) {
    qks.clear();
    function<void(u32, u32)> ext = [&](u32 Q, u32 avail) {
        if ((int)qks.size() >= limit) return;
        qks.push_back(Q);
        if (!all_not_just_min) return;
        u32 cur = avail;
        while (cur) {
            int u = __builtin_ctz(cur);
            cur &= ~(1u << u);
            ext(Q | (1u << u), cur & ~((1u << u) | D.out[u] | D.in[u]));
        }
    };
    function<void(u32, u32, u32)> dfs = [&](u32 Q, u32 dom1, u32 avail) {
        if ((int)qks.size() >= limit) return;
        u32 dom2 = dom1 | D.Nplus(dom1);
        if (dom2 == D.all_mask) { ext(Q, avail); return; }
        u32 uncov = D.all_mask & ~dom2;
        u32 best_cands = 0; int best_cnt = 1e9;
        for (u32 m = uncov; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            u32 reach = (1u << v) | D.in[v];
            for (u32 w = D.in[v]; w; w &= w - 1) reach |= D.in[__builtin_ctz(w)];
            u32 cands = reach & avail;
            int cnt = __builtin_popcount(cands);
            if (cnt == 0) return;
            if (cnt < best_cnt) { best_cnt = cnt; best_cands = cands; if (cnt == 1) break; }
        }
        u32 cur_avail = avail;
        for (u32 c = best_cands; c; c &= c - 1) {
            int u = __builtin_ctz(c);
            dfs(Q | (1u << u), dom1 | (1u << u) | D.out[u],
                cur_avail & ~((1u << u) | D.out[u] | D.in[u]));
            cur_avail &= ~(1u << u);
        }
    };
    dfs(0, 0, D.all_mask);
}

// Compute max_{f in Delta(V')} min_{Q in Q(D)} f(Q \ S) where V' = V \ N^+[S]
double solve_weighted_kls(const Digraph& D, const vector<u32>& qks, int iters = 400) {
    u32 S = D.sources();
    u32 Vp = D.all_mask & ~D.Nplus_closed(S);
    if (Vp == 0) return 0.0;
    vector<int> verts;
    for (int i = 0; i < D.n; ++i) if ((Vp >> i) & 1u) verts.push_back(i);
    int R = (int)verts.size(), m = (int)qks.size();
    vector<double> w(R, 1.0 / R);
    double best_lb = 0.0, eta = sqrt(2.0 * log(max(2, R)) / iters);
    for (int t = 0; t < iters; ++t) {
        int best_j = 0; double best_c = 1e18;
        for (int j = 0; j < m; ++j) {
            double c = 0.0;
            for (int r = 0; r < R; ++r) if ((qks[j] >> verts[r]) & 1u) c += w[r];
            if (c < best_c) { best_c = c; best_j = j; }
        }
        best_lb = max(best_lb, best_c);
        double sw = 0.0;
        for (int r = 0; r < R; ++r) {
            if ((qks[best_j] >> verts[r]) & 1u) w[r] *= exp(eta);
            sw += w[r];
        }
        for (int r = 0; r < R; ++r) w[r] /= sw;
    }
    return best_lb;
}

int count_disjoint(const Digraph& D, const vector<u32>& qks, bool for_H_plus) {
    int m = (int)qks.size(), cnt = 0;
    vector<u32> dom(m);
    if (for_H_plus) for (int i = 0; i < m; ++i) dom[i] = D.Nplus_closed(qks[i]);
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j)
            if ((qks[i] & qks[j]) == 0 && (!for_H_plus || (dom[i] | dom[j]) == D.all_mask))
                cnt++;
    return cnt;
}

int main() {
    mt19937 rng(424242);
    cout << "=== 1. Weighted KLS WITH sources on 3-col and 4-col digraphs ===\n";
    for (int k : {3, 4}) {
        double max_lb = 0.0;
        int viols = 0, tested = 0;
        for (int t = 0; t < 1000; ++t) {
            int n = 8 + (t % 5);
            Digraph D; D.init(n, k);
            uniform_real_distribution<double> U(0.0, 1.0);
            double p = 0.25 + 0.4 * (t % 3) / 2.0;
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j) {
                    if (D.col[i] == D.col[j]) continue;
                    if (U(rng) < p) D.add_arc(i, j);
                    if (t % 2 == 0 && U(rng) < p) D.add_arc(j, i);
                }
            vector<u32> qks;
            enum_qks(D, qks, false);
            if ((int)qks.size() >= 4096) continue;
            double lb = solve_weighted_kls(D, qks, 300);
            tested++;
            if (lb > max_lb) max_lb = lb;
            if (lb > 0.505) {
                viols++;
                if (viols == 1) {
                    cout << "  !!! WEIGHTED KLS VIOLATION k=" << k << " n=" << n << " lb=" << lb << "\n";
                    for (int i = 0; i < n; ++i) {
                        cout << "    " << i << "(c" << D.col[i] << "):";
                        for (int j = 0; j < n; ++j) if (D.has_arc(i, j)) cout << " " << j;
                        cout << "\n";
                    }
                }
            }
        }
        cout << "  " << k << "-col with sources (" << tested << " tested): max_lb=" << fixed << setprecision(4)
             << max_lb << " viols(>0.505)=" << viols << "\n";
    }

    cout << "\n=== 2. Chromatic number threshold for NO-DISJOINT-QKs (H+ on n=7..9) ===\n";
    for (int k : {3, 4, 5, 6, 7}) {
        int n = max(7, k);
        int found = 0, best_cnt = 1e9;
        for (int r = 0; r < 50; ++r) {
            Digraph D; D.init(n, k);
            uniform_real_distribution<double> U(0.0, 1.0);
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j) {
                    if (D.col[i] == D.col[j]) continue;
                    if (U(rng) < 0.7) { if (U(rng) < 0.5) D.add_arc(i, j); else D.add_arc(j, i); }
                }
            while (!D.is_source_free()) {
                for (int v = 0; v < n; ++v) if (D.in[v] == 0) {
                    int u = rng() % n;
                    while (D.col[u] == D.col[v]) u = rng() % n;
                    if (D.has_arc(v, u)) D.toggle_arc(v, u);
                    D.add_arc(u, v);
                }
            }
            vector<u32> qks;
            enum_qks(D, qks, true);
            int cur = count_disjoint(D, qks, true);
            for (int s = 0; s < 2000 && cur > 0; ++s) {
                int u = rng() % n, v = rng() % n;
                if (u == v || D.col[u] == D.col[v]) continue;
                bool rev_was = false;
                if (D.has_arc(u, v)) {
                    D.toggle_arc(u, v);
                    if (!D.is_source_free()) { D.toggle_arc(u, v); continue; }
                } else if (D.has_arc(v, u)) {
                    D.toggle_arc(v, u); D.add_arc(u, v); rev_was = true;
                    if (!D.is_source_free()) { D.toggle_arc(u, v); D.add_arc(v, u); continue; }
                } else D.add_arc(u, v);
                enum_qks(D, qks, true);
                int nxt = count_disjoint(D, qks, true);
                double temp = 1.5 * (1.0 - (double)s / 2000) + 0.05;
                if (nxt <= cur || U(rng) < exp((cur - nxt) / temp)) {
                    cur = nxt;
                } else {
                    if (rev_was) { D.toggle_arc(u, v); D.add_arc(v, u); }
                    else D.toggle_arc(u, v);
                }
            }
            best_cnt = min(best_cnt, cur);
            if (cur == 0) found++;
        }
        cout << "  " << k << "-col H+ (n=" << n << "): found_no_disj=" << found << "/50 best_cnt=" << best_cnt << "\n";
    }
    return 0;
}
