#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[32], in[32], all_mask;
    void init(int N) {
        n = N;
        all_mask = (N == 32) ? ~0u : ((1u << N) - 1u);
        for (int i = 0; i < N; ++i) out[i] = in[i] = 0;
    }
    inline void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    inline void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    inline bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
};

inline uint32_t npp_vertex(const Digraph &D, int u) {
    uint32_t r = (1u << u) | D.out[u], o = D.out[u];
    while (o) { int v = __builtin_ctz(o); o &= o - 1; r |= D.out[v]; }
    return r;
}

inline uint32_t nmm_vertex(const Digraph &D, int b) {
    uint32_t r = (1u << b) | D.in[b], i = D.in[b];
    while (i) { int v = __builtin_ctz(i); i &= i - 1; r |= D.in[v]; }
    return r;
}

inline bool is_qk_induced(const Digraph &D, uint32_t sub, uint32_t S) {
    uint32_t cov = S, x = S;
    while (x) {
        int v = __builtin_ctz(x); x &= x - 1;
        uint32_t o1 = D.out[v] & sub;
        cov |= o1;
        uint32_t y = o1;
        while (y) { int w = __builtin_ctz(y); y &= y - 1; cov |= (D.out[w] & sub); }
    }
    return (cov & sub) == sub;
}

struct QKList { uint32_t qks[1024]; int cnt; bool capped; };

void enum_qks_rec(const Digraph &D, uint32_t sub, uint32_t cur, uint32_t avail, QKList &res) {
    if (res.cnt >= 1024) { res.capped = true; return; }
    if (avail == 0) { if (is_qk_induced(D, sub, cur)) res.qks[res.cnt++] = cur; return; }
    int v = __builtin_ctz(avail);
    uint32_t rest = avail & ~(1u << v);
    enum_qks_rec(D, sub, cur, rest, res);
    if (res.capped) return;
    uint32_t adj_v = (D.out[v] | D.in[v]) & sub;
    enum_qks_rec(D, sub, cur | (1u << v), rest & ~adj_v, res);
}

void enum_qks_fast(const Digraph &D, uint32_t sub, QKList &res) {
    res.cnt = 0; res.capped = false;
    if (sub == 0) { res.qks[res.cnt++] = 0; return; }
    bool semi = true;
    uint32_t tmp = sub;
    while (tmp) {
        int v = __builtin_ctz(tmp); tmp &= tmp - 1;
        if (((D.out[v] | D.in[v] | (1u << v)) & sub) != sub) { semi = false; break; }
    }
    if (semi) {
        uint32_t t = sub;
        while (t) {
            int v = __builtin_ctz(t); t &= t - 1;
            if (is_qk_induced(D, sub, 1u << v)) res.qks[res.cnt++] = (1u << v);
        }
        return;
    }
    enum_qks_rec(D, sub, 0, sub, res);
}

// Compute all M-Completion QKs of D (deduplicated)
vector<uint32_t> get_mcomp_qks(const Digraph &D, bool &any_cap) {
    uint32_t nmm[32];
    for (int b = 0; b < D.n; ++b) nmm[b] = nmm_vertex(D, b);
    vector<uint32_t> qks;
    QKList qlist;
    any_cap = false;
    for (int u = 0; u < D.n; ++u) {
        uint32_t npp_u = npp_vertex(D, u);
        uint32_t B = D.in[u] & ~npp_u;
        uint32_t M = D.all_mask & ~((1u << u) | D.out[u] | D.in[u]);
        if (B != 0) {
            if (M == 0) continue;
            bool killed = false;
            uint32_t bt = B;
            while (bt) {
                int b = __builtin_ctz(bt); bt &= bt - 1;
                if ((nmm[b] & M) == 0) { killed = true; break; }
            }
            if (killed) continue;
        }
        enum_qks_fast(D, M, qlist);
        if (qlist.capped) any_cap = true;
        for (int i = 0; i < qlist.cnt; ++i) {
            uint32_t q = qlist.qks[i];
            bool ok = true;
            uint32_t btmp = B;
            while (btmp) {
                int b = __builtin_ctz(btmp); btmp &= btmp - 1;
                if ((q & nmm[b]) == 0) { ok = false; break; }
            }
            if (ok) qks.push_back(q | (1u << u));
        }
    }
    sort(qks.begin(), qks.end());
    qks.erase(unique(qks.begin(), qks.end()), qks.end());
    return qks;
}

// MWU-LP for WLQK: min_{w >= 0, sum w = 1} max_{Q in qks} w(N+[Q])
double mwu_wlqk(const Digraph &D, const vector<uint32_t> &qks, int iters = 80) {
    if (qks.empty()) return 0.0;
    int m = (int)qks.size();
    vector<uint32_t> np(m);
    for (int i = 0; i < m; ++i) {
        uint32_t cov = qks[i], x = qks[i];
        while (x) { int v = __builtin_ctz(x); x &= x - 1; cov |= D.out[v]; }
        np[i] = cov;
    }
    double w[32];
    for (int v = 0; v < D.n; ++v) w[v] = 1.0 / D.n;
    double best = 1.0;
    for (int it = 0; it < iters; ++it) {
        int best_q = 0;
        double max_val = -1.0;
        for (int i = 0; i < m; ++i) {
            double val = 0.0;
            uint32_t c = np[i];
            while (c) { int v = __builtin_ctz(c); c &= c - 1; val += w[v]; }
            if (val > max_val) { max_val = val; best_q = i; }
        }
        if (max_val < best) best = max_val;
        double eta = 0.35 / sqrt(1.0 + it * 0.25);
        double sum = 0.0;
        for (int v = 0; v < D.n; ++v) {
            if ((np[best_q] >> v) & 1u) w[v] *= exp(-eta);
            sum += w[v];
        }
        for (int v = 0; v < D.n; ++v) w[v] /= sum;
    }
    return best;
}

// All-V minimal D-pruned M-Completion FSQK:
// For each Q in M-Completion(D), find ALL inclusion-minimal Q' <= Q that are still QKs of D.
// FSQK = max_{w >= 0, sum w = 1} min_{Q' in pruned} w(Q')?
// Wait: FSQK is min_{Q' in pruned} w(Q') <= 1/2 for all w >= 0, sum w = 1!
// So adversarial LP is: max_{w >= 0, sum w = 1} min_{Q' in pruned} w(Q')!
// We want to know if max_w min_{Q'} w(Q') > 1/2!
vector<uint32_t> minimal_dpruned(const Digraph &D, const vector<uint32_t> &qks) {
    // Wait: for each Q in qks, recursively drop vertices that keep Q a QK of D
    // To be fast and exact, collect all minimal Q' <= Q
    vector<uint32_t> mins;
    for (uint32_t Q : qks) {
        // BFS/DFS subsets of Q (|Q| is usually <= 5)
        vector<uint32_t> stack = {Q};
        unordered_set<uint32_t> vis;
        vis.insert(Q);
        while (!stack.empty()) {
            uint32_t cur = stack.back(); stack.pop_back();
            bool has_smaller = false;
            uint32_t x = cur;
            while (x) {
                int v = __builtin_ctz(x); x &= x - 1;
                uint32_t sub = cur & ~(1u << v);
                if (sub != 0 && is_qk_induced(D, D.all_mask, sub)) {
                    has_smaller = true;
                    if (vis.insert(sub).second) stack.push_back(sub);
                }
            }
            if (!has_smaller) mins.push_back(cur);
        }
    }
    sort(mins.begin(), mins.end());
    mins.erase(unique(mins.begin(), mins.end()), mins.end());
    return mins;
}

double mwu_fsqk(const Digraph &D, const vector<uint32_t> &qks, int iters = 80) {
    if (qks.empty()) return 1.0;
    double w[32];
    for (int v = 0; v < D.n; ++v) w[v] = 1.0 / D.n;
    double best = 0.0;
    for (int it = 0; it < iters; ++it) {
        int worst_q = 0;
        double min_val = 2.0;
        for (size_t i = 0; i < qks.size(); ++i) {
            double val = 0.0;
            uint32_t c = qks[i];
            while (c) { int v = __builtin_ctz(c); c &= c - 1; val += w[v]; }
            if (val < min_val) { min_val = val; worst_q = (int)i; }
        }
        if (min_val > best) best = min_val;
        double eta = 0.35 / sqrt(1.0 + it * 0.25);
        double sum = 0.0;
        for (int v = 0; v < D.n; ++v) {
            if ((qks[worst_q] >> v) & 1u) w[v] *= exp(eta);
            sum += w[v];
        }
        for (int v = 0; v < D.n; ++v) w[v] /= sum;
    }
    return best;
}

bool is_source_free(const Digraph &D) {
    for (int v = 0; v < D.n; ++v) if (D.in[v] == 0) return false;
    return true;
}

int main() {
    mt19937_64 rng(202612041ULL);
    auto rand_real = [&]() { return uniform_real_distribution<double>(0.0, 1.0)(rng); };

    cout << "=== M-Completion WLQK (>=1/2) SA Attack (n = 13..16, ori & dig) ===\n";
    for (int dig = 0; dig <= 1; ++dig) {
        for (int n : {13, 14, 15, 16}) {
            double min_val = 1.0;
            int evals = 0, empty_cnt = 0;
            Digraph bestD; bestD.init(n);
            int restarts = (n <= 14) ? 16 : 8;
            int steps = (n <= 14) ? 1200 : 600;
            for (int r = 0; r < restarts; ++r) {
                Digraph D; D.init(n);
                double p = 0.35 + 0.35 * (r % 4) / 3.0;
                for (int i = 0; i < n; ++i)
                    for (int j = i + 1; j < n; ++j)
                        if (rand_real() < p) {
                            if (dig && rand_real() < 0.2) { D.add_arc(i, j); D.add_arc(j, i); }
                            else if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                        }
                bool cap = false;
                auto qks = get_mcomp_qks(D, cap);
                if (!cap && qks.empty()) empty_cnt++;
                double cur = mwu_wlqk(D, qks, 60);
                evals++;
                if (!cap && cur < min_val) { min_val = cur; bestD = D; }
                for (int s = 0; s < steps; ++s) {
                    double T = 0.08 * pow(0.01, (double)s / steps);
                    int u = rng() % n, v = rng() % (n - 1); if (v >= u) v++;
                    bool uv = D.has_arc(u, v), vu = D.has_arc(v, u);
                    int mode = dig ? (rng() % 4) : (rng() % 3);
                    D.del_arc(u, v); D.del_arc(v, u);
                    if (mode == 1) D.add_arc(u, v);
                    else if (mode == 2) D.add_arc(v, u);
                    else if (mode == 3) { D.add_arc(u, v); D.add_arc(v, u); }
                    bool c2 = false;
                    auto q2 = get_mcomp_qks(D, c2);
                    if (!c2 && q2.empty()) empty_cnt++;
                    double nxt = mwu_wlqk(D, q2, 60);
                    evals++;
                    if (nxt <= cur || rand_real() < exp(-(nxt - cur) / T)) {
                        cur = nxt;
                        if (!c2 && cur < min_val) { min_val = cur; bestD = D; }
                    } else {
                        D.del_arc(u, v); D.del_arc(v, u);
                        if (uv) D.add_arc(u, v); if (vu) D.add_arc(v, u);
                    }
                }
            }
            cout << (dig ? "[dig] " : "[ori] ") << "WLQK n=" << n << " evals=" << evals
                 << " empty=" << empty_cnt << " min_WLQK=" << fixed << setprecision(4) << min_val << "\n";
        }
    }

    cout << "\n=== All-V Minimal D-Pruned M-Completion FSQK (<=1/2, source-free, n = 13..16) ===\n";
    for (int dig = 0; dig <= 1; ++dig) {
        for (int n : {13, 14, 15, 16}) {
            double max_val = 0.0;
            int evals = 0;
            int restarts = (n <= 14) ? 16 : 8;
            int steps = (n <= 14) ? 1200 : 600;
            for (int r = 0; r < restarts; ++r) {
                Digraph D; D.init(n);
                // Start with a directed cycle so it's source-free
                for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
                double p = 0.3 + 0.4 * (r % 4) / 3.0;
                for (int i = 0; i < n; ++i)
                    for (int j = i + 1; j < n; ++j)
                        if (!D.has_arc(i, j) && !D.has_arc(j, i) && rand_real() < p) {
                            if (dig && rand_real() < 0.2) { D.add_arc(i, j); D.add_arc(j, i); }
                            else if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                        }
                bool cap = false;
                auto qks = get_mcomp_qks(D, cap);
                auto mins = minimal_dpruned(D, qks);
                double cur = mwu_fsqk(D, mins, 60);
                evals++;
                if (!cap && cur > max_val) max_val = cur;
                for (int s = 0; s < steps; ++s) {
                    double T = 0.08 * pow(0.01, (double)s / steps);
                    int u = rng() % n, v = rng() % (n - 1); if (v >= u) v++;
                    bool uv = D.has_arc(u, v), vu = D.has_arc(v, u);
                    int mode = dig ? (rng() % 4) : (rng() % 3);
                    D.del_arc(u, v); D.del_arc(v, u);
                    if (mode == 1) D.add_arc(u, v);
                    else if (mode == 2) D.add_arc(v, u);
                    else if (mode == 3) { D.add_arc(u, v); D.add_arc(v, u); }
                    if (!is_source_free(D)) {
                        D.del_arc(u, v); D.del_arc(v, u);
                        if (uv) D.add_arc(u, v); if (vu) D.add_arc(v, u);
                        continue;
                    }
                    bool c2 = false;
                    auto q2 = get_mcomp_qks(D, c2);
                    auto m2 = minimal_dpruned(D, q2);
                    double nxt = mwu_fsqk(D, m2, 60);
                    evals++;
                    if (nxt >= cur || rand_real() < exp((nxt - cur) / T)) {
                        cur = nxt;
                        if (!c2 && cur > max_val) max_val = cur;
                    } else {
                        D.del_arc(u, v); D.del_arc(v, u);
                        if (uv) D.add_arc(u, v); if (vu) D.add_arc(v, u);
                    }
                }
            }
            cout << (dig ? "[dig] " : "[ori] ") << "FSQK n=" << n << " evals=" << evals
                 << " max_FSQK=" << fixed << setprecision(4) << max_val << "\n";
        }
    }
    return 0;
}
